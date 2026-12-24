import "dotenv/config";
import { loadConfig } from "./config.js";
import { runHarness } from "./harness.js";

async function main(): Promise<void> {
  const config = loadConfig();
  await runHarness(config);
}

main().catch((err) => {
  const message = err instanceof Error ? err.stack ?? err.message : String(err);
  console.error(`[FATAL] ${message}`);
  process.exit(1);
});
