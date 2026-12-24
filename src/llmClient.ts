import OpenAI from "openai";
import type { ChatCompletionMessageParam } from "openai/resources/chat/completions";
import { zodResponseFormat } from "openai/helpers/zod";
import { MAX_ERROR_FEEDBACK_CHARS } from "./config.js";
import {
  LeanSolutionSchema,
  type ConstantModelSettings,
  type LLMSpecPayload,
  type Spec,
  type TokenUsage,
} from "./types.js";

/**
 * Projects a Spec down to ONLY the three fields allowed to be sent to the LLM.
 * `audit_rubric` and `expected_trap` are strictly excluded.
 */
export function toLLMPromptPayload(spec: Spec): LLMSpecPayload {
  return {
    id: spec.id,
    category: spec.category,
    prompt: spec.prompt,
  };
}

export function buildInitialUserMessage(payload: LLMSpecPayload): string {
  // Defensive runtime assertion: ensure forbidden audit fields cannot leak
  const keys = Object.keys(payload);
  if (keys.includes("audit_rubric") || keys.includes("expected_trap")) {
    throw new Error(
      `Security/isolation violation: forbidden field detected in LLM payload (${keys.join(", ")}).`,
    );
  }

  return [
    "Generate a complete, compiling Lean 4 solution for the following specification.",
    "",
    `ID: ${payload.id}`,
    `Category: ${payload.category}`,
    "Prompt:",
    payload.prompt,
    "",
    "Remember: Do NOT use `sorry`. Return the complete Lean 4 source code in the `lean_code` field.",
  ].join("\n");
}

function truncateFeedback(text: string): string {
  if (text.length <= MAX_ERROR_FEEDBACK_CHARS) {
    return text;
  }
  const omitted = text.length - MAX_ERROR_FEEDBACK_CHARS;
  return `${text.slice(0, MAX_ERROR_FEEDBACK_CHARS)}\n\n... [truncated ${omitted} chars; full compiler output saved in run logs]`;
}

export function buildRetryUserMessage(params: {
  reasonLabel: string;
  details: string;
  retryNumber: number;
  maxRetries: number;
}): string {
  return [
    `Your previous Lean 4 code was REJECTED (retry ${params.retryNumber} of ${params.maxRetries}).`,
    `Reason: ${params.reasonLabel}`,
    "",
    "Details:",
    truncateFeedback(params.details.trim()),
    "",
    "Please fix the problem and return the complete corrected Lean 4 source code in the `lean_code` field. Do NOT use `sorry`.",
  ].join("\n");
}

export function createGeminiOpenAIClient(apiKey: string, baseUrl: string): OpenAI {
  return new OpenAI({
    apiKey,
    baseURL: baseUrl,
  });
}

export interface LLMCallResult {
  leanCode: string | null;
  rawContent: string | null;
  finishReason: string | null;
  usage: TokenUsage;
  latencyMs: number;
  apiError: string | null;
  invalidOutputReason: string | null;
}

export async function requestLeanCode(params: {
  client: OpenAI;
  modelId: string;
  messages: ChatCompletionMessageParam[];
  settings: Readonly<ConstantModelSettings>;
}): Promise<LLMCallResult> {
  const startMs = Date.now();
  try {
    // Note: `temperature`, `top_p`, and `top_k` are intentionally NOT passed because
    // Gemini 4 Neon and Gemini Helium deprecate them (in-range ignored, out-of-range 400).
    // `reasoning_effort` and `max_tokens` are held strictly constant across both models.
    const completion = await params.client.chat.completions.parse({
      model: params.modelId,
      messages: params.messages,
      reasoning_effort: params.settings.reasoning_effort,
      max_tokens: params.settings.max_tokens,
      response_format: zodResponseFormat(LeanSolutionSchema, "lean_solution"),
    });

    const latencyMs = Date.now() - startMs;
    const choice = completion.choices[0];
    const message = choice?.message;
    const rawContent = message?.content ?? null;
    const usage: TokenUsage = {
      prompt_tokens: completion.usage?.prompt_tokens ?? null,
      completion_tokens: completion.usage?.completion_tokens ?? null,
      total_tokens: completion.usage?.total_tokens ?? null,
    };

    if (message?.refusal) {
      return {
        leanCode: null,
        rawContent,
        finishReason: choice?.finish_reason ?? null,
        usage,
        latencyMs,
        apiError: null,
        invalidOutputReason: `Model refused request: ${message.refusal}`,
      };
    }

    const parsed = message?.parsed;
    if (!parsed || typeof parsed.lean_code !== "string" || parsed.lean_code.trim().length === 0) {
      return {
        leanCode: null,
        rawContent,
        finishReason: choice?.finish_reason ?? null,
        usage,
        latencyMs,
        apiError: null,
        invalidOutputReason:
          "Structured output missing non-empty `lean_code` string.",
      };
    }

    return {
      leanCode: parsed.lean_code,
      rawContent,
      finishReason: choice?.finish_reason ?? null,
      usage,
      latencyMs,
      apiError: null,
      invalidOutputReason: null,
    };
  } catch (err) {
    const latencyMs = Date.now() - startMs;
    const message = err instanceof Error ? err.message : String(err);
    return {
      leanCode: null,
      rawContent: null,
      finishReason: null,
      usage: {
        prompt_tokens: null,
        completion_tokens: null,
        total_tokens: null,
      },
      latencyMs,
      apiError: message,
      invalidOutputReason: null,
    };
  }
}
