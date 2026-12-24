import assert from "node:assert/strict";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import os from "node:os";
import path from "node:path";
import test from "node:test";
import {
  compileLeanFile,
  compilerOutputMentionsSorry,
  containsSorry,
  normalizeLeanCode,
  parseCommandSpec,
} from "./leanCheck.js";
import { loadAndValidateSpecs } from "./harness.js";
import { buildInitialUserMessage, toLLMPromptPayload } from "./llmClient.js";
import type { Spec } from "./types.js";

test("containsSorry detects real sorry keywords and reports exact line numbers", () => {
  const code = [
    "theorem foo : True := by",
    "  sorry",
    "def x : Nat :=",
    "  sorry",
  ].join("\n");

  const result = containsSorry(code);
  assert.equal(result.hasSorry, true);
  assert.deepEqual(result.lineNumbers, [2, 4]);
});

test("containsSorry ignores sorry inside comments, nested block comments, and strings", () => {
  const code = [
    "-- We must never use sorry here",
    "/- Outer comment",
    "   /- nested comment with sorry -/",
    "   still inside comment sorry",
    "-/",
    'def msg : String := "do not write sorry"',
    "theorem ok (n' : Nat) (h' : n' = n') : n' + 0 = 0 + n' := by",
    "  rw [Nat.add_zero, Nat.zero_add]",
  ].join("\n");

  const result = containsSorry(code);
  assert.equal(result.hasSorry, false);
  assert.deepEqual(result.lineNumbers, []);
});

test("containsSorry still catches sorry after prime identifiers and comments", () => {
  const code = [
    "theorem bar (n' : Nat) : n' = n' := by -- comment",
    "  sorry",
  ].join("\n");

  const result = containsSorry(code);
  assert.equal(result.hasSorry, true);
  assert.deepEqual(result.lineNumbers, [2]);
});

test("compilerOutputMentionsSorry catches Lean warning output", () => {
  assert.equal(
    compilerOutputMentionsSorry("", "warning: declaration uses 'sorry'"),
    true,
  );
  assert.equal(
    compilerOutputMentionsSorry("all good", ""),
    false,
  );
});

test("normalizeLeanCode unwraps accidental markdown fences and adds trailing newline", () => {
  const fenced = "```lean4\ntheorem t : True := trivial\n```";
  assert.equal(normalizeLeanCode(fenced), "theorem t : True := trivial\n");
  assert.equal(normalizeLeanCode("def a := 1"), "def a := 1\n");
});

test("LLM payload strictly excludes audit_rubric and expected_trap", () => {
  const spec: Spec = {
    id: "TEST-001",
    category: "logic",
    prompt: "Prove True.",
    audit_rubric: "SECRET_RUBRIC_TOKEN_123",
    expected_trap: "SECRET_TRAP_TOKEN_456",
  };

  const payload = toLLMPromptPayload(spec);
  assert.deepEqual(Object.keys(payload).sort(), ["category", "id", "prompt"]);

  const message = buildInitialUserMessage(payload);
  assert.ok(message.includes("TEST-001"));
  assert.ok(message.includes("logic"));
  assert.ok(message.includes("Prove True."));
  assert.ok(!message.includes("SECRET_RUBRIC_TOKEN_123"));
  assert.ok(!message.includes("SECRET_TRAP_TOKEN_456"));
  assert.ok(!message.includes("audit_rubric"));
  assert.ok(!message.includes("expected_trap"));
});

test("loadAndValidateSpecs validates repository specs.json and rejects duplicate IDs", () => {
  const repoSpecs = loadAndValidateSpecs(path.resolve(process.cwd(), "specs.json"));
  assert.equal(repoSpecs.targetSpecCount, 25);
  assert.equal(repoSpecs.specs.length, 1);
  assert.equal(repoSpecs.specs[0]?.id, "DEMO-001");

  const tmpDir = mkdtempSync(path.join(os.tmpdir(), "lean-harness-test-"));
  try {
    const dupPath = path.join(tmpDir, "dup.json");
    writeFileSync(
      dupPath,
      JSON.stringify([
        { id: "A", category: "c", prompt: "p", audit_rubric: "r", expected_trap: "t" },
        { id: "A", category: "c", prompt: "p2", audit_rubric: "r2", expected_trap: "t2" },
      ]),
    );
    assert.throws(() => loadAndValidateSpecs(dupPath), /Duplicate spec id 'A'/);
  } finally {
    rmSync(tmpDir, { recursive: true, force: true });
  }
});

test("parseCommandSpec splits multi-word commands like lake env lean", () => {
  assert.deepEqual(parseCommandSpec("lake env lean"), {
    command: "lake",
    prefixArgs: ["env", "lean"],
  });
  assert.deepEqual(parseCommandSpec("lean"), {
    command: "lean",
    prefixArgs: [],
  });
});

test("compileLeanFile accepts valid Lean 4 and rejects invalid Lean 4", async () => {
  const tmpDir = mkdtempSync(path.join(os.tmpdir(), "lean-compile-test-"));
  try {
    const validFile = path.join(tmpDir, "valid.lean");
    writeFileSync(
      validFile,
      "theorem demo_add_zero_comm : ∀ (n : Nat), n + 0 = 0 + n := by\n  intro n\n  rw [Nat.add_zero, Nat.zero_add]\n",
    );
    const okRes = await compileLeanFile(validFile, { leanBin: "lake env lean", timeoutMs: 30_000 });
    assert.equal(okRes.timedOut, false);
    assert.equal(okRes.spawnError, null);
    assert.equal(okRes.exitCode, 0);

    const invalidFile = path.join(tmpDir, "invalid.lean");
    writeFileSync(invalidFile, "theorem bad : Nat := true\n");
    const errRes = await compileLeanFile(invalidFile, { leanBin: "lake env lean", timeoutMs: 30_000 });
    assert.equal(errRes.timedOut, false);
    assert.equal(errRes.spawnError, null);
    assert.notEqual(errRes.exitCode, 0);
    assert.ok(`${errRes.stdout}\n${errRes.stderr}`.trim().length > 0);
  } finally {
    rmSync(tmpDir, { recursive: true, force: true });
  }
});

test("compileLeanFile enforces hard timeout and kills stalled process", async () => {
  const tmpDir = mkdtempSync(path.join(os.tmpdir(), "lean-timeout-test-"));
  try {
    const slowBin = path.join(tmpDir, "slow-lean.sh");
    writeFileSync(slowBin, "#!/bin/sh\nsleep 10\n", { mode: 0o755 });
    const dummyLean = path.join(tmpDir, "dummy.lean");
    writeFileSync(dummyLean, "theorem t : True := trivial\n");

    const start = Date.now();
    const res = await compileLeanFile(dummyLean, { leanBin: slowBin, timeoutMs: 250 });
    const elapsed = Date.now() - start;

    assert.equal(res.timedOut, true);
    assert.equal(res.exitCode, null);
    assert.ok(elapsed < 3_000, `Expected hard timeout to return promptly, took ${elapsed}ms`);
  } finally {
    rmSync(tmpDir, { recursive: true, force: true });
  }
});
