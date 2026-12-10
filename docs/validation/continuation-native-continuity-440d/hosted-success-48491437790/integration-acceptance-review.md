# Independent integration acceptance assessment: unchanged native proof inputs

## Conclusion

The queued second nine-root run is an additional integration check, not an unmet mathematical acceptance requirement for the exact source overlay reviewed here. This conclusion depends on the completed and independently accepted fresh 110-root producer, its exhaustive original audit/evidence review, and the exact source/configuration preservation verified below. It is not an acceptance based on a cache hit, an unqualified seed, or source hashes alone.

No success is asserted for queued run 48531300053. No repository rule or server-side requirement is waived. A normal authorized pull-request merge must honor GitHub's enforced requirements; this review does not authorize an override.

I independently fetched, checked and agree with the reduced source-equivalence record:
Git blob 994fe16b2287f5e92b5730563a7ec724d6c07821,
6109 bytes, SHA-256 497b1ffa81a3b31b6f0563b7b7d125525c2f9c4f7ec7ddf36ad6104fdaba9040.

## What the pinned repository rules require

At current main d9f78364c73ef0cad30deb0d00dab165621400d4, AGENTS.md is unchanged Git blob e3eea0585ed8d7980872d63438d6e1a58bc98fac. Its Lean handoff rule retains the existing fresh owned-root checks, exhaustive axiom audits and independent original-contract/evidence review. It states that cache hits and compiler receipts alone do not grant mathematical acceptance. It does not require a new CI run identifier after every branch or metadata rebase.

The manifest instructions, ci/lean/README.md at blob 0ca2bfe35212d4e304a6d1e9c82843fc6f1e9afc, require one action with explicit implementation and exhaustive-audit roots. They state that a manifest declares scope rather than certifying exhaustiveness or the complete mathematical action. The planner must include changed Lean sources; configuration, umbrella or deletion changes demand whole-project treatment. None of those source/configuration changes occurs for the accepted native input set in this comparison.

docs/build-cache.md, blob 062e929ef638f7601ca8d41121fd274e5a747a66, is material to the interpretation:

- Existing branch-specific validation recipes remain valid.
- Unqualified seeds require current Lake recipes and fresh owned-root/audit checks; copying binaries or matching their hashes is insufficient.
- Lake recipes track module inputs and transitive imports. Changed sources or configuration must not be hidden with stale artifacts.
- Fresh mode re-elaborates every requested root into a private directory and records source/import/output/log hashes; independent audit and contract review remains required.
- Metadata-only changes do not trigger a whole Lean build.

The seed warning is preserved. Here, the evidence is the already completed accepted fresh producer and its accepted original artifacts/audits, not the later seed or queued run. The current main also adds peer modules, so the conclusion does not rely merely on calling the update metadata-only. It relies on the full source preservation below.

Stable rule links:

- https://github.com/gexahedron/unit-vector-flows-lean/blob/d9f78364c73ef0cad30deb0d00dab165621400d4/AGENTS.md
- https://github.com/gexahedron/unit-vector-flows-lean/blob/d9f78364c73ef0cad30deb0d00dab165621400d4/ci/lean/README.md
- https://github.com/gexahedron/unit-vector-flows-lean/blob/d9f78364c73ef0cad30deb0d00dab165621400d4/docs/build-cache.md

## Independent complete source comparison

I separately retrieved all three recursive JainFirst Git trees. Each response was untruncated and contained unique paths. I compared exact full paths, Git blob identities and file modes, without basename matching or a capped commit diff.

| Source state | Commit | JainFirst tree | Tree entries | Lean files |
|---|---|---|---:|---:|
| Accepted actual producer checkout | c41f1b3bddb5087bc5145c50afadb8eab9560af4 | f77ef789db7e222510fed4d5d4c69f62446a671e | 11074 | 10854 |
| Final source PR head | 4b2fe8fe65e5cad20038e82ef4895d3c1f0d9952 | 85e9495debf7c9c1d9b281a3d1c1ce384691fd4f | 11131 | 10905 |
| Current main | d9f78364c73ef0cad30deb0d00dab165621400d4 | a282878d20c1cc31a307c6b7f6ee58a4ad3b3212 | 11147 | 10921 |

Results:

1. Every one of the 10,854 accepted Lean source paths is present with the same blob and mode in the final PR head.
2. Current main contains 10,845 of those paths, all with the same blob and mode. The only nine missing paths are exactly the owned ContinuationNativeContinuity modules.
3. The final head supplies those same nine original blobs. Its only Lean paths absent from current main are those nine.
4. Every Lean path common to final head and current main has the same blob and mode.
5. Current main has 76 additional peer Lean modules relative to the accepted producer. None replaces an original source. The prospective union contains 10,930 Lean files and preserves every original accepted source.

This is stronger than checking only nine roots or an approximate import graph. All original project modules and their import declarations are retained. With the unchanged source resolver/build configuration and external lock, adding distinct, unimported module paths does not alter the original modules' import closure. The exact promoted Equation, Coherent and PhysicalPhase prerequisite bodies are included in this full comparison.

## Compiler, dependency and controller identities

The following files are identical at the accepted producer, final source head and current main:

| File | Git blob |
|---|---|
| JainFirst.lean | d9698a334082fdb1a8f05445b4f116aae9bb6c95 |
| lean-toolchain | 00f848359b1cdaf7c12cd6b7acc5b4364752e154 |
| lakefile.toml | 8ca984471b85e5b56644f7aa12d55f988beb7f58 |
| lake-manifest.json | 91cb985e775b02a98ea5f72c4c696893702c6e03 |
| AGENTS.md | e3eea0585ed8d7980872d63438d6e1a58bc98fac |
| tools/lean/ci.py | e54aab6a61d786c96d0ea94301f92240e4296ae5 |
| tools/lean/lean_gate.py | 6ca3bf0ddf9629f721a4c1c494534d33da641d4b |

I read the locked configuration: Lean 4.36.0, the unchanged JainFirst library declaration and exact dependency revisions, including mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and TauCeti aa3cfad1274c06cff25f2b58848498b3c3f68d0f. I independently checked both current tool trees and fetched the final-head driver and gate. Additional evidence scripts in tools do not change these controllers. The separate reviewed workflow scheduling/base-selection changes are not interpreted as a completed execution.

This establishes source-level applicability of the already accepted proof/audit evidence to the proposed integration. It does not fabricate new binary receipts, transfer the old run identity to a new checkout, or admit an unqualified cache as proof.

## Server rules and remaining boundary

The readable active default-branch ruleset 29166462 contains deletion and non-fast-forward restrictions. Its retrieved rule list contains no required-status entry. However, the classic branch-protection endpoint returned 403, so I cannot conclude that no other required status checks exist. The ordinary GitHub merge operation must enforce whatever server-side policy applies; no bypass is supported by this review.

The mathematical status remains Conditional for the same supplied family and common N on the whole compactified square. The original complete coherent-family and equation-certificate constructions remain Open; infinite-neck convergence remains a separate action. Existing original acceptance b7a45d733682a28eb60cac797d97cdfc93c32b55 and the independent contract reviews remain the evidence basis.

If the eventual merge changes an original Lean source, its import resolution, the umbrella, compiler declaration, dependency lock or strict compiler controls, this exact equivalence no longer establishes applicability and that concrete difference needs validation. No such difference is present in the reviewed source overlay. Any later CI result may be recorded honestly as supplementary integration evidence; the currently queued run must remain described as queued/unobserved until it executes.

This is a reduced public review of repository rules and immutable source identities. No rejected raw provider/runtime packet is reproduced, and no source, metadata, workflow or branch reference was changed by this reviewer.
