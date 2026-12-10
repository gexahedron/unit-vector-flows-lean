# Audit streaming source diagnosis

## Scope and exact inputs

This is a source-only review. No Lean invocation, active-source edit, checker change, or acceptance decision was performed by this reviewer.

- Failed proof/Audit source commit: `5459fa8e54c8c6fd5a7afd08249850107ad46ba2`.
- Failed Audit SHA256: `98410f21cfc45d395e4e03bd3e77f3f1539b25a08db25fa6b90610ef97952f75`.
- Proposed stdout emitter Audit SHA256: `c6e21a0d380044269b871710d7afb086e52bd8b992369f7cacf5ab2bac79b004` (root identifies immutable source commit `5465c9d9bf66c6971b18b52c10d0ed2bc4363c41`).
- Pinned Lean tag `v4.36.0` resolves to commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.

The authenticated run `48477042724`, job `148915057531`, passes all six implementation modules. Its Audit log contains only the memory-exception line (196 bytes), with exit -6 and no inventory or type rows. This establishes an interpreter memory failure under the unchanged -M6000 invocation. It does not identify the internal phase: one run_cmd may have accumulated messages before the abort.

## Mechanical and syntax review

Removing the new emitter definition and four phase-marker sites, then reverting exactly the three evidence-emission calls, recovers the failed Audit source byte-for-byte. The full raw Expr representation, indentation eraser, actual-origin fold, public visibility/kind checks, exhaustive private/generated inventory, recursive axiom checks, six-origin guard and twenty-head guard are unchanged.

The proposed helper is supported by the pinned APIs: CommandElabM has liftIO and MonadLiftT IO; IO.getStdout returns BaseIO FS.Stream; Stream.putStrLn and Stream.flush are available. The old evidence prefixes and JSON objects remain identical, apart from removing the outer informational-message wrapper and adding distinct PHASE records. This is source-level API confirmation, not fresh elaboration.

## Critical runtime obstruction in the stdout proposal

The stdout-only proposal does not produce immediate physical output in this pinned compiler.

1. Lean/Shell.lean calls Elab.runFrontend.
2. Elab/Frontend.lean selects Language.Lean.process.
3. Language/Lean.lean, doElab, wraps the entire command in IO.FS.withIsolatedStreams. It retrieves the accumulated output after the command and adds that string to the MessageLog.
4. Init/System/IO.lean implements withIsolatedStreams by installing Stream.ofBuffer as stdout. That stream's flush implementation is pure ().

Therefore IO.getStdout/putStrLn/flush moves retained text into the isolated output buffer. It cannot be presented as the fix for cumulative buffering, and its PHASE records may still disappear if the process aborts before the command returns.

Pinned CoreM.lean registers stderrAsMessages with default true. Switching only to IO.getStderr would have the same issue unless capture is explicitly disabled. No override occurs in the inspected pinned Shell.lean or current Lake/CI/controller sources.

## Narrow proposed correction

Use a separate top-level option command before run_cmd:

```lean
set_option stderrAsMessages false
```

Then obtain IO.getStderr in the existing emitter, keeping putStrLn and flush unchanged. Do not express the option as `set_option ... in run_cmd`: doElab chooses stream isolation from the incoming command scope before it elaborates that command. A standalone preceding option sets the next command's scope correctly.

This changes only diagnostic output capture. It does not suppress kernel/elaborator error messages, alter proof declarations, change any Audit guard, replace complete required types, weaken the common checker, or raise the memory threshold. The common checker already merges stderr into the preserved module log. Phase records remain diagnostic only; acceptance still requires exit 0, complete final inventory/counts/type evidence, and the existing checks.

If a fresh corrected run stops after an inventory, axioms, or kernel_type phase marker, that will narrow the next investigation. It will not by itself distinguish every allocation within raw repr/Format/JSON compression. A single required type may still exceed the memory budget; this proposal does not claim otherwise. Alternative inventory traversal or lossless DAG serialization is not justified as the current first edit and was not performed.

## Reproduction files

- `audit-streaming-pinned-source-excerpts.json`: exact pinned-source excerpts with Git blob hashes, immutable URLs and line coordinates. SHA256 `87471a8de07d161bfcd6288a7b318727cc08b88dc9e29457f83bf48dcf076e2f`.
- `audit-streaming-source-review-c6e.json`: exact inverse-diff check and bounded conclusions. SHA256 `c00840a0d23decee55570f17ed951accbc003c7be2611cca96a52b964f38ae4d`.

The six implementation passes do not grant Audit acceptance, seventh-origin activation, or blueprint promotion.
