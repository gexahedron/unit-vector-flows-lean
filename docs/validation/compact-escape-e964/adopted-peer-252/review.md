# Independent review of the adopted compact-escape result (PR #252)

## Decision and scope

The original action `generic-topology--escape-from-unique-limits` is proved by the reviewed PR #252 source. The complete authenticated hosted job transcript supplies successful fresh compilation and the exhaustive actual-origin axiom audit for that exact source.

This review covers only the generic compact-escape implication. Native applications must still establish exclusion of subsequential limits for the same curve, the same parameter sequence, and the actual interior topology. It does not certify any separate analytic or geometric construction.

The original 2.55 GB checkpoint was **not downloaded, extracted, or independently byte-verified** in this review. Artifact metadata and the producer's recorded digests are retained as provenance references. The acceptance basis is the complete authenticated job transcript, exact source-to-plan SHA256 binding, fresh strict commands, actual exhaustive audit output, and the unchanged standard controller.

## Reviewed identities

| Item | Exact identity |
| --- | --- |
| Pull request | [#252](https://github.com/gexahedron/unit-vector-flows-lean/pull/252) |
| Reviewed PR source head | `81d9697f6d02c234f5907fb48046206e0801633a` |
| Base source | `61607d9d81dc6be81a988d753e797a2e6d5eaa59` |
| Actual Actions checkout / plan source | `693c0d56ffee1eaa3f82c4e4523f1a838dcfa97b` |
| Workflow run / attempt | [48523338154](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48523338154), attempt 1 |
| Job | [149071509561](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48523338154/job/149071509561) |
| Overall job conclusion | Success |
| Compiler / artifact ABI | Lean 4.36.0; `46bc52e7df9951794fac271d46a5013a` |
| Manifest | `ci/lean/contributions/generic-compact-escape-23c584.json` |
| Private fresh output directory | `.lean-ci/runs/1796898028614670363/strict` |

The checkout log identifies the actual tested merge as the reviewed PR head merged into the stated base. The plan includes exactly the implementation and audit roots and marks `whole_project: false`.

## Independent exact-source binding

Both source files were fetched from the immutable reviewed PR head. Their complete UTF-8 contents were independently SHA256-hashed and compared with the source digests printed in the hosted plan. Both comparisons matched exactly.

| Source | SHA256 |
| --- | --- |
| `JainFirst/Unconditional/Gluing/CompactEscape.lean` | `03a5c47331dfb03da7dc4849bba69f8b780dda04674853682ce4f7ebea39414f` |
| `JainFirst/Unconditional/Gluing/CompactEscapeAudit.lean` | `252d12bb7da4bd6125634fced8f701cf32be9506ba4ece5ddfd757c4670bb13a` |
| Complete decoded hosted job log, preserved alongside this review | `af5758d24b5c468ef5e2ccfbb2482721ef6b80bb1c02f55c637d9560ad75b7f9` |

The source blobs at that head are respectively `0517daed2e774baf8b6f9f265f1c778604620747` and `248f1086fb3b5f47d21df476bf249d1a8e57d5e1`.

The preserved raw transcript is [job-149071509561.log](job-149071509561.log). It contains the plan, incremental output, both subsequent fresh commands, full expanded audit type, audit inventory, and final artifact publication.

## Original-contract comparison

The original blueprint action at the base asks: for a first-countable target and an arbitrary curve on the nonnegative real ray, if every sequence of times tending to infinity has no strictly increasing image subsequence converging anywhere in the target's given topology, then the curve eventually leaves every compact subset.

The required theorem is:

`JainFirst.Unconditional.CompactEscape.eventually_not_mem_of_no_convergent_subsequence`

Its fully elaborated hosted type has precisely these binders and conclusion:

- An arbitrary type `X`, its given `TopologicalSpace X`, and `FirstCountableTopology X`.
- An arbitrary map `c : NNReal -> X`.
- Exclusion for **every** `t : Nat -> NNReal` tending to `atTop), every strictly increasing `phi : Nat -> Nat`, and every `x : X`, of convergence of `n |-> c (t (phi n))` to `nhds x`.
- For **every** compact `K : Set X`, eventual avoidance `c t notin K` along the original nonnegative-real `atTop` filter.

There is no continuity, Hausdorffness, curve injectivity, monotonicity of the selected time sequence, replacement curve, or replacement topology among the theorem's assumptions. The ordinary filter conclusion is the original eventual-escape statement; an explicit threshold follows immediately from mathlib's `eventually_atTop` equivalence.

The proof is the direct compactness argument. Failure of eventual avoidance selects original times `t n >= n` whose images lie in one fixed compact set. Archimedean bounds prove that this selected time sequence tends to infinity. The pinned mathlib theorem `IsCompact.tendsto_subseq` returns the strictly increasing subsequence and a limit in that compact set. The proof applies the supplied exclusion hypothesis to exactly those same witnesses.

The pinned import `Mathlib.Basic.NNReal.Defs` was independently read at mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; it supplies the nonnegative-real order and Archimedean instances used here. No paper amendment is indicated by this generic lemma.

## Fresh execution and exhaustive audit

The successful job contains a separate `ci.py _strict` invocation after the incremental build. Within it, both owned roots are re-elaborated into the private fresh directory with:

```text
-DwarningAsError=true -j1 -M10000
```

The implementation's fresh command appears at 10:20:34.081 UTC and the audit's fresh command at 10:20:34.804 UTC. The complete fresh audit output follows at 10:20:35.947 UTC. The job reports success for the incremental-and-fresh step and for the overall job.

The audit source was independently read. It selects declarations by **actual implementation module origin**, imports private declarations using `import all`, requires the exported public head to be a kernel theorem at that origin, checks that elaborated types are closed, prints the complete type, and recursively rejects every axiom outside the explicit three-axiom allowlist.

The fresh transcript reports:

| Audit fact | Observed value |
| --- | --- |
| Implementation origin | `JainFirst.Unconditional.Gluing.CompactEscape` |
| Actual-origin declarations | 1 |
| Exported declarations | 1 |
| Private declarations | 0 |
| Required exported theorem heads | 1 |
| Kernel kind | `theorem` |
| Required type fingerprint | `3447407416` |
| Recursive axiom set | Exactly `Quot.sound`, `Classical.choice`, and `propext` |

This is the complete actual-origin inventory of the theorem-only implementation, not a selected list that omits helpers. The complete fully explicit theorem type was reviewed directly in both the incremental and fresh transcript; the two emitted audit records agree.

The standard controller at the actual tested commit was read directly. It excludes all owned outputs from borrowed fresh dependencies, recompiles roots in dependency order, checks source hashes before and after compilation, checks imported-artifact stability, and returns success only when every requested fresh root passed. PR #252 changes only the implementation, audit, contribution manifest, and two scope documents; it does not change this controller, the workflow, or dependency pins.

## Checkpoint provenance and limits of inspection

The successful producer published:

| Item | Recorded value |
| --- | --- |
| Artifact | [lean-checkpoint-1 / 16393787805](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48523338154/artifacts/16393787805) |
| Artifact ZIP bytes | 2,553,599,908 |
| GitHub artifact ZIP SHA256 | `c8d7123850147b9a7d71499febe33d501ee8d8e00bd3ea661cf300bf70d353a8` |
| Producer's checkpoint tar.gz SHA256 | `785292d79b1bc6e9d0f78b784448b5f5c8f1c42302452f4f19d86c3fd43e7476` |
| Producer's checkpoint tar.gz bytes | 2,553,599,550 |

These are metadata and producer-recorded digests. This review does not assert independent inspection of the checkpoint contents or individual binary outputs. The internal `strict-results.json` was not extracted. The execution assessment instead relies on the complete successful authenticated transcript and the inspected unchanged controller that enforces those strict checks.

## Consolidation recommendation

For this exact blueprint action, PR #252 supplies the complete theorem and acceptable source-bound fresh execution evidence. Our parallel PR #251 contains an additional general cofinal-order helper and a threshold wrapper, but these do not discharge another blueprint obligation. Consolidating on the accepted peer result avoids adding duplicate implementations of the same action. Credit for the accepted implementation belongs to its contributing session; this session contributes independent original-contract and execution review.
