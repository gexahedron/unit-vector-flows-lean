# Final integrated disc/weight review

**Accept after the concrete patch in `final_candidate_review.json`.** The patch was checked against the current 565-node integrated candidate: applying its eight updates, eight removals and nine consumer rewrites gives 557 nodes with no missing dependencies or cycles. No canonical files were edited and no Lean build was run by this reviewer.

## Required pruning

The selected route now proves index loss and negative-remainder exclusion for **both** fixed K moduli of state index at most one and selected H_tau moduli of total state-plus-actual-parameter index at most one. `evidence_audit` and `proof_scope` confirmed that the exclusion uses actual index/regularity inputs, with no compactification prerequisite. After their referee correction is integrated, no continuation disc-bubble faces survive in the needed dimensions.

Therefore archive the continuation disc-profile, body, node, neck and first-disc class-conservation actions. They were accurate decompositions of hypothetical first-disc controls, but they are not prerequisites of the chosen proof once those faces are excluded. Preserve every prior proposal, source check and Lean file.

Also archive the aggregate `capped-weights`. Its mixed ordinary/continuation conclusion duplicates the now-explicit boundary-weight applications and needlessly makes ordinary squares depend on continuation geometry. The patch routes:

- Ordinary broken weights to the actual local-S profile product, trine correction product and P class-addition inputs.
- Ordinary disc weights to actual critical-S weight conservation, same-witness P first-disc conservation and the common labelled evaluation.
- The curved identity directly through its separate actual broken/disc boundary-weight actions.
- Continuation counts through actual coefficient evaluations and carrier finiteness; constructing a count operator does not require boundary conservation.
- The fixed-K chain-map and H_tau weighted-boundary statements through the actual continuation collar class-addition action. Literal sewing weights alone do not identify recovered collar maps with the concatenation.

`capped-weights--continuation-broken-class` remains necessary and is rewritten around the exact selected K/H_tau **actual recovery collars**. It proves class attachment on the collars supplied by the respective gluing consumers. It does not construct collars, and its own dependencies do not introduce a compactification cycle. `HamiltonianImageContinuationWeights` only proves the equality on a literal concatenation with fixed labels; moving-track transport and equality for the actual recovered map remain openly required.

## Remove coefficient detours

After the torus referee correction, the scalar q,z formula has only two consumers. Neither needs it. `NativeCylindricalTraceCharacters.cylindricalTraceWeight_incoming` and `.cylindricalTraceWeight_hemisphere` directly compute the incoming lambda character. The native hemisphere calibration uses actual hemisphere degree readouts and the integral relative basis, not a separately normalized q,z formula.

Archive `hemisphere-weights`, remove it from `trace-character`, and replace its calibration edge with `torus-hemisphere-basis`.

Archive `edge-disc-character` as well. Its sphere restriction is already the antidiagonal case of `stageDegrees_absolute`. The trace formula does not consume it, and `antidiagonal_discPotential_eq_zero` holds for **any** lift. Same-family potential cancellation already receives that zero-potential statement directly. No edge-character restriction is necessary there.

The native hemisphere calibration remains Open and necessary. The source checks now explicitly name the exact local/stage degree readouts, the actual hemisphere basis and `polygonWeight_disc` with its negative exponent convention.

## Keep normalized P witnesses identical

An arbitrary representative of a converging native translation orbit can have its disc centre drift to infinity. The first-disc profile action must therefore choose normalized native representatives once, not require finite-centre convergence of arbitrary representatives.

The patch retains one subsequence and one set of longitudinal translations, producing maps ũ_n representing the original u_sigma(n) orbits. The same ũ_n, translations, disc, centre/scales and side pass through body, node, neck and class conservation. `Strip.polygonClass_eq_of_translation` then recovers the original class. This is part of the one profile selection, not an extra normalization task. Both lower and upper source files are now attached to the node/neck statements.

## Correct the local finite-profile evidence

The selected trine finite-profile weight node had local three-factor S scope but cited `NativeGraphFiniteSelectedBreakWeights`, whose actual carriers are graph stages on `Dart E`. Its statement is now explicitly the **native trine weight**, with exact local evidence:

- `prescribedHeight_selected_finite_endpoints_energy_class` gives the original local class sum.
- `globalTrine_eq_nativeLabels`, `globalEquators_eq_nativeLabels` and `nativeLabelStrip` retain the exact map under the native labels.
- `nativePolygonWeight_add`, iterated over that same finite list, turns the same class sum into the product.

This changes neither the chosen subsequence nor any profile. It does not upgrade the graph-stage generic theorem to an S theorem or select new P data.

## Torus transport and source-check coverage

Integrate `ordinary_a/referee_discs.json` as already agreed: the complete Fin3 Clifford classification/finiteness is proved, and only its exact marked-quotient/evaluation transport to the original nested S carrier remains Open. This review does not reopen classification.

Every surviving new disc/weight action has mechanically inspectable source checks in the retained audit/referee artifacts:

- Proper-stage profile/body: exact lower/upper hConv and hAway contracts, plus translation invariance in this review.
- Continuation collar class addition: exact continuation-core and literal-sewing contracts, with the remaining actual-recovery scope stated openly.
- Native hemisphere calibration: exact local/stage projected degree identities, relative basis and original inverse-exponent evaluation.
- Native-height torus fibre transport: twelve exact source records in `ordinary_a/referee_discs.json`, including proved Fin3 fibres and class/Maslov comparisons.
- Remaining-product full index, marked index and sliced surjectivity: the exact `DiscEndpointChart` conjuncts and product/slice declarations in `discs/referee_ordinary.json`.

Pruned continuation-disc actions retain their original source checks in the historical proposal/referee records. None is presented as newly proved.
