# Resource recovery and three-module compiler progress delta

This checkpoint preserves **109 strict diagnostic passes, including nine owned modules**, after the failed import-only attempt in checkpoint 5. It grants no fresh-root or mathematical acceptance: all 39 implementation roots and the current exhaustive Audit still require the final common fresh gate and independent review. Six old blocked receipts are historical scheduling diagnostics, not current compiler failures.

## New source-bound progress

The delta adds exactly three completed modules: `FiniteHAnalyticLoop`, `NativeRelativeContinuationSectionFamily`, and `NativeRelativeContinuationSectionMovingTube`. Their successful strict runs took 262.40, 240.40, and 559.31 seconds respectively. It contains their exact Lean sources, successful stable receipts, logs, and six outputs per module, totaling 18 compiler artifacts and 6,467,360 raw output bytes. Each receipt binds its compiler, command, source, direct imported artifacts, outputs, log and resource observations.

`delta/fresh-progress-delta-1.bin` is a gzip-compressed tar archive. Its SHA-256 is `b0b6d945dc3716c6951f010a8518a4fe05d4ea3d74d67ce7ad7dc4253622a684`; its size is 2,014,683 bytes, with 29 verified archive members. The adjacent manifest and summary identify every member and digest. The packer checked source/output/import identities before packing, independently reread every archived member, and repeated source/output/import checks afterward.

This delta does **not** duplicate the 106-module payload in checkpoint 5. Reuse requires checkpoint 5's archive `33460c985391bbb38618510bc58891c8f2fe87c8259ea6fa5c9de89809547b95`, the same independently qualified source/runtime/external baseline, the pinned compiler/configuration, and exact current imported bytes. Verify both archives and every member before admitting any output. Admit fresh producers before dependent modules, verify each current source and every relocated import against its receipt, and never overwrite different existing bytes. The checkpoint-5 replay program handles its original base payload; this delta is a separately specified extension and is not silently accepted by that program. Neither payload replaces fresh owned-root checking.

## Resource recovery

The original proof-free five-import probe returned `-9` without reaching its marker. After a source-identical filtered checkout replaced the large Git metadata store, the same five imports completed successfully in 154.38 seconds. Its flushed marker and profiler output confirm import completion; global OOM-kill observations remained unchanged during that probe. The subsequent strict loop and two maintained predecessors passed. These observations establish the recorded successful executions, without attributing earlier external signals to a particular system-wide process.

`resource-recovery/` preserves the successful probe, exact source and driver, the source-identical checkout replacement binding, and the loop receipt. `tooling/qualified_build-producing-driver.py` is the exact driver used for the three new passes. No Lean implementation source was changed to create this checkpoint. An independent Audit-inventory correction after this delta's freeze can be published separately; Audit has no accepted receipt here.

## Shared compiler admission

The old worker paused cleanly after MovingTube and before GaugeLocal, returning code 3 on the explicit boundary request. The independently reviewed new driver holds the private namespace lock for its invocation and the shared slot only while one proof-elaborating compiler runs. It releases that slot before hashing receipts or starting the next module. Lean inherits both lock descriptors, so a killed Python parent cannot release admission while its compiler survives. Dependency/version probes remain outside shared admission, matching the existing common gate. Review and installation identities are in `admission-and-progress/`.

## Hosted fallback identity

Draft auxiliary PR [179](https://github.com/gexahedron/unit-vector-flows-lean/pull/179) exists only to obtain CI evidence for primary PR 168; it is not intended for merge. Its frozen source head is `374dc1c7da8e70f4b0ab04733fbc00bb7e6ec88c`, its creation base is `14389c1bebb71335e2ad8bbecb51409c475c9fc8`, and its synthetic merge SHA is `5bddc6ca2b6914b631ceeda920d27a14a98f80ea`. These identities remain distinct. The owned source subtree and pinned configuration/tooling were verified identical between frozen head and merge.

[Run 48401916732](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48401916732), job 148653655916, is recorded in progress at the incremental-build/fresh-check step after successful toolchain, infrastructure, cache and package restoration. No hosted compiler result or acceptance is claimed. The raw creation, source-binding, run and job observations are under `hosted-validation/`.
