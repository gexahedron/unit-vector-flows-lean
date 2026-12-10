# Independent source review: Audit streaming and phase diagnostics

**Decision: approved for publication and fresh strict validation at the exact source below. This is not compiler, resource-success or mathematical acceptance.**

Candidate commit: `2a3ecafd3c73dd4b3efdef99e11ce910d74ae5be`.
Tree: `885e0442e8c0bf45af8b1844e8bcd88202e154b5`.
Its sole parent is `5459fa8e54c8c6fd5a7afd08249850107ad46ba2`.

Reviewed Audit SHA256: `9746a546954c4337877f5d029c5c2ad803b147cde1fecf239d8d55f186663a31`.
Previous, failed Audit SHA256: `98410f21cfc45d395e4e03bd3e77f3f1539b25a08db25fa6b90610ef97952f75`.

I independently read the complete source diff, rehashed both sources, and verified the candidate's immutable commit/tree/parent and source bytes directly through Git. The earlier stdout-only commit `5465c9d9bf66c6971b18b52c10d0ed2bc4363c41` is not a parent of this candidate and receives no publication recommendation here.

## What changes, and why the channel matters

One private helper writes a complete tagged JSON record through lifted IO to `IO.getStderr`, then flushes it. A separate, preceding top-level `set_option stderrAsMessages false` changes the incoming option used when the runner wraps the subsequent `run_cmd`. This placement is material; changing only an inner command's options would not establish the same capture behavior.

I independently read the pinned Lean 4.36 sources. [Language/Lean.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/Language/Lean.lean), Git blob `85743c0766d90a69b2c25310648091dd600c997f`, wraps top-level elaboration with isolated streams using `Core.stderrAsMessages` from the incoming scope. [IO.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/System/IO.lean), blob `0ba291b145184c80beb3e20d1a5548dc134d175f`, always buffers isolated stdout; its buffer stream's flush does not release that buffer. [CoreM.lean](https://github.com/leanprover/lean4/blob/v4.36.0/src/Lean/CoreM.lean), blob `bd521cb0b878d111a0a7c5c29d0a01fdc3772aea`, defaults stderr capture to true. These sources explain why the rejected stdout-only approach did not establish the intended release of command output.

I also read the unchanged common checker's capture loop. It merges process stderr into stdout, writes each line to the strict log and flushes that file. Its SHA256 remains `8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be`. Thus the selected channel remains part of the authenticated compiler log; this proposal does not move evidence outside the existing receipt path.

Small, distinctly tagged PHASE rows mark inventory start/completion and each declaration's axiom/type work. They provide diagnostics only.

## Exact preservation

I mechanically reversed only the new helper, preceding capture-option command, PHASE rows and three output-call substitutions. The result is byte-for-byte the complete failed Audit at SHA256 `98410f21…`. This independently establishes that all other Audit code is unchanged, including:

- all six implementation origins and twenty required public heads;
- direct public/import-all requirements, actual-origin inventory, all private/generated declarations, visibility and declaration-kind checks;
- the three existing JSON payload definitions and exact complete raw kernel-type formatting;
- recursive axiom collection and the unchanged three-axiom whitelist;
- duplicate, missing-origin and required-count failures, and final summary checks.

All six implementation files also remain byte-identical to 5459. The Audit-only diff passes `git diff --check`. The source change does not lower the memory limit, relax warnings-as-errors, alter compiler/controller logic or change any theorem statement or proof.

## Remaining gate

The authenticated 5459 packet contains six implementation passes and an Audit memory exception. That evidence still does not satisfy acceptance. The corrected output channel addresses one concrete retention mechanism and improves failure localization; it does not establish that cumulative buffering caused the failure or that one complete type can be serialized within the existing memory limit.

Streamed rows may survive a later failure. Neither PHASE rows nor partial ordinary rows constitute success: require a fresh successful Audit receipt, its complete final summary and exhaustive declaration/type evidence, with stable original provider/source/compiler/dependency/output bindings. The full independent contract and kernel-type/axiom review remains mandatory. The inactive seven-origin candidate must receive the corresponding reviewed output change before its own separate acceptance run, retaining all 24 heads and both supplemental payloads.
