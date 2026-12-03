# Parallel formalization coordination

Use this file to keep Codex and Quadradot from duplicating proof work. Pull before selecting a node and before publishing. Preserve other workers' additive sources and evidence; coordinate shared aggregate, paper and blueprint changes before replacing them.

## Current work claims

| Worker | Started (UTC) | Work | Files and publication scope | State |
| --- | --- | --- | --- | --- |
| Codex | 2026-12-03 08:49 | Integrate the cumulative revision 41 delivery, preserving all newer main results | The 56 additive delivered Lean files, `JainFirst/Pairwise.lean`, paper, remaining plan and blueprint/archive metadata | Active; all 3,307 package hashes pass. Revision 41 supersedes the unpublished revision 39 paper/blueprint candidate; the existing strict checks and caches are retained |
| Codex upper-disc lane | 2026-12-03 09:09 | Actual upper-boundary first-disc class and weight splitting, preserving literal end chains and orientation | Six additive sources, with evidence under `capped-weights` | Complete: all six sources passed strict Lean 4.36 and an exhaustive standard-axiom audit of 108 declarations, including 35 private declarations. Independent referee hashes match. The broader node stays partial |
| Codex complement lane | 2026-12-03 10:07 | Retain arbitrary-small metric control on the same seamed/excised complement used in the proved class split | `NativeStripBoundaryScaleControlledComplement` and its audit | Complete: both sources passed strict Lean and the exhaustive standard-axiom audit of all 10 declarations. Identifying that complement with the actual retained main component still requires genuine neck/node/tail convergence |
| Quadradot | 2026-12-03 08:45 | `round-minimal-disc-charts` (standalone actual marked round trine and its constant-equator product/transport only) and `mixed-index` (proper-stage relative class/Maslov and actual zero-H fixed-boundary energy, decay, and Fredholm comparison) | Additive `JainFirst/Floer/RoundTrineDisc*` and `JainFirst/Floer/RoundDiscProduct*` sources; additive `JainFirst/Pairwise/MixedStage*` and `JainFirst/Pairwise/CobordismFixedBoundary*` sources. No coherent disc-chart assembly, capped weights, cylindrical continuation, or manuscript migration. Keep the shared aggregate, paper, and blueprint/archive metadata with the revision integration while it is active. | Active in cloud; local Mac checkout not edited by Quadradot |

The revision chat was checked at 2026-12-03 10:24 UTC, including its completed assistant deliveries. Revision 41 is delivered and downloaded; revision 42 is active. Check for completed deliveries every 30 minutes during active work, as the user requests. The next check is due by 10:54 UTC. Revision 41 supplies actual first-height absolute parity, complete symmetry/product counts, native energy-degree normalization and topological quotient charts at every nonstationary orbit. Codex will avoid duplicating these delivered results. The active revision 42 work also mentions complement convergence, so the local follow-on complement sources are frozen for comparison rather than developed independently further.

At 2026-12-03 09:51 UTC Codex pulled main through `8d26f69`, retaining all local additive revision and upper-disc work. The three incoming commits add 34 sources for constant-equator native product analysis, the trine-equator marked quotient, actual mixed-strip relative topology and derived exponential end jets. Independent source reviews and local strict verification are in progress. Their stronger conclusions will replace stale remaining-work statements after the checks pass; the shared paper and blueprint migration remain with Codex.

The verified upper-disc work is published in `8139a49`, merged with the next 13 additive Quadradot sources through `64febc1`; the same-complement metric-control theorem is published in `514d52a`. The running strict queue is retained as reusable source/dependency verification. Its final target rescan will incorporate the independently reviewed revision 41 additions. No obsolete revision 39 paper or blueprint will be published.

## Verification and integration

The unconditional graph theorem remains open. Green means the full stated node has passed source-aware Lean checks, its axiom audit and independent mathematical scope review. A narrower lemma adds evidence without closing a broader node.

For this shared local checkout, keep at most two Lean compiler processes in total. Record process/session handles when allocating a slot; a stale timestamp alone is not proof that a job stopped. Codex's revision integration owns the canonical cache in one sequential compiler slot. The completed upper-disc lane released its second slot after verification in a private copied dependency cache. Quadradot works in the cloud. Use `-j1` and a bounded memory budget.

Commit and push verified work to `main`, as the user requested. Pull again and merge genuinely concurrent changes rather than overwriting them. Preserve reusable formalizations even when a new manuscript removes their nodes from the active proof graph.

## Checked round-trine endpoint handoff

The standalone theorem [`JainFirst.NativeInterface.V2.roundTrineDiscEndpointAcceptance`](../JainFirst/Floer/RoundTrineDiscEndpointAcceptance.lean#L136) proves the actual native endpoint predicate at every round-trine point for finite exponents (q>2). It uses the original conformal quotient, the physical CR derivative with full/sliced Fredholm indices 5/3, and the actual lifted evaluation on the same sliced kernel.

The [same-witness proof](../JainFirst/Floer/RoundTrineDiscEndpointAcceptance.lean#L178-L198) uses one off-shell chart `D` throughout. It takes the marked weak quotient at exactly `D.e`, uses that same `D.e` for the nonlinear residual and lifted evaluation, then attaches the ambient sliced quotient on the common restricted neighborhood. The standalone proof already checks the bridge; coherent assembly can use the theorem directly where the model matches or follow this pattern without having to equate independently chosen charts. The physical marked-return chart imports the small [`RoundDiscMarkedLocalGerm`](../JainFirst/Floer/RoundDiscMarkedLocalGerm.lean) helper.

This does not establish other hemisphere or equator endpoints, the entire constant-factor analytic chart, Hamiltonian transports, or global coherent assembly. The constant-equator marked quotient is [already checked separately](../JainFirst/Floer/RoundDiscProductConstantEquator.lean).
