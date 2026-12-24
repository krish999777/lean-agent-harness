import { appendFileSync, mkdirSync } from "node:fs";
import path from "node:path";

export type LogLevel = "INFO" | "WARN" | "ERROR";

export class RunLogger {
  private readonly logFilePath: string;
  private readonly eventsFilePath: string;

  constructor(logsDir: string) {
    mkdirSync(logsDir, { recursive: true });
    this.logFilePath = path.join(logsDir, "run.log");
    this.eventsFilePath = path.join(logsDir, "events.jsonl");
  }

  info(message: string): void {
    this.writeLine("INFO", message);
  }

  warn(message: string): void {
    this.writeLine("WARN", message);
  }

  error(message: string): void {
    this.writeLine("ERROR", message);
  }

  event(type: string, data: Record<string, unknown>): void {
    const entry = {
      timestamp: new Date().toISOString(),
      type,
      ...data,
    };
    appendFileSync(this.eventsFilePath, `${JSON.stringify(entry)}\n`, "utf8");
  }

  private writeLine(level: LogLevel, message: string): void {
    const line = `[${new Date().toISOString()}] [${level}] ${message}`;
    if (level === "ERROR") {
      console.error(line);
    } else if (level === "WARN") {
      console.warn(line);
    } else {
      console.log(line);
    }
    appendFileSync(this.logFilePath, `${line}\n`, "utf8");
  }
}
