import Lean.Elab.Import
import Lean.Data.Json

open Lean

/-- Source-header parsing only. No target project module is imported or elaborated. -/
def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then
      break
    let path := line.trimAscii.toString
    let source ← IO.FS.readFile path
    let (imports, _, messages) ← Lean.Elab.parseImports source (some path)
    let records := imports.map fun i =>
      Json.arr #[toJson i.module.toString, toJson i.isExported,
        toJson i.isMeta, toJson i.importAll]
    let result := Json.mkObj [
      ("ok", toJson (!messages.hasErrors)),
      ("imports", Json.arr records)]
    output.putStrLn result.compress
    output.flush
