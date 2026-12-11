# Independent endpoint referee, 11 December 2026

Verdict: ESTABLISHED WITH SCOPE CONDITIONS. The already accepted retracted endpoint genuinely eliminates strictification of the auxiliary triangle onto the ordinary stage spaces. It does not construct any of the compact continuation maps or homotopies.

## Independently inspected sources

Current `JainFirst/Pairwise/EdgeReplacement.lean`, `RawStripExactness.lean`, `RetractedEdgeComparison.lean`, `RetractedFiniteStageCountEndpoint.lean`, `HamiltonianImageNativeCounts.lean`, and `V2ProofReductionAudit.lean`; current manuscript endpoint argument (around lines 2954–3035); current active graph; branch `origin/codex/substantive-simplification-20261211-3f702` reports. Source review only: no Lean execution or binary-import replay.

All nine current root/audit SHA256s in `docs/validation/v2-proof-reduction-hosted-48352296043/source-binding.json` equal its actual checked merge hashes. The historical accepted execution is run 48352296043, job 148481773777, merge 93b58d22d318874db2b5f31f0f68dcb401e8adef; its declared limits (no independent binary checkpoint download/rehash) remain binding.

## Exact four orientations

Let s be the ordinary sphere operator, t the ordinary torus operator; let dU,dW,dO be the actual incoming sphere, incoming torus and outgoing sphere operators. The actual triangle is D=triangular dU a dW (or its sphere-lower variant), with the original cross identity. `RetractedEdgeComparison` requires exactly:

1. `ChainRetract dU s`: compact incoming-sphere counts R_U:U→S, I_U:S→U; based identity id_U=I_U R_U+dU k_U+k_U dU.
2. `ChainRetract dO s`: outgoing-sphere comparison, including the exact Hamiltonian transport; based identity on O.
3. `ChainRetract D dO`: moving counts F:D-space→O, G:O→D-space; identity id=GF+DH+HD on the total space.
4. `ChainRetract t dW`: compact incoming-torus counts I_W:T→W, R_W:W→T; based identity id_T=R_W I_W+t h_T+h_T t.

Each retract retains both intertwining equations. `ChainRetract.acyclic` transfers ker(d')⊆range(d') to ker(d)⊆range(d): for dx=0, choose d'y=ix and use x=d(py+hx). No operator-square input occurs. `RetractedEdgeComparison.torus_acyclic` applies this four times with the accepted triangular cross-identity argument. Contraposition propagates the actual ordinary-stage nonacyclicity.

`RetractedFiniteCountWitness` changes only the edge certificate relative to the raw witness. The same StageCounts, original native generators/matrix/coefficients, base nonemptiness/zero matrix and terminal Hamiltonian fields survive. Its `stage_nonacyclic`, `intersection`, and `jainFirstConjecture_of_retractedGenericFiniteCountWitnesses` already provide the full conditional graph implication.

## What can be removed

The strict `joint--edge-comparison` requirement is unused once the accepted retracted endpoint is chosen and should be archived, not marked proved. The three unused compact based identities are the ordinary-side identities for incoming/outgoing spheres and the end-side identity for the incoming torus. This removes one mathematical strictification obligation and three homotopy directions; do not claim three deleted graph actions unless previously separate.

## Necessary scope conditions

- Both compact map directions for all three endpoint comparisons remain required.
- The three compact based round-trip identities above must remain explicit, with their actual finite counts, classes/weights and analytic hypotheses.
- The moving total-space identity supplies only row 3; it does not supply the compact identities.
- Current moving-only universal-onto, ordered-level passage/matching, composition inverse, and end-breaking inverse records do not cover the compact relative families by renaming.
- `HamiltonianImageNativeCounts.chordFinalFrameCountMatrix_eq` conjugates counts after moving the lower brane by the same datum's Hamiltonian. It does not by itself identify independently selected ordinary sphere and outgoing Hamiltonian-image data. If J:S→C0 is the separately required exact transport and I0,R0 the compact counts, row 2 is i=J⁻¹R0,p=I0J,h=k0. The native chord/class/weight/index attachment proving that J is the required transport remains Open.
- The six compact intertwining equations may be one universally quantified identity over the retained indexed directed family; the three based identities may likewise be one universal identity over the retained required round trips. Do not bundle unrelated estimates or constructions into these identity nodes.

## Proposed canonical graph/manuscript change

Rebind `final-route` from RawGenericFiniteCountWitnessConstruction to RetractedGenericFiniteCountWitnessConstruction and its exact accepted theorem. Rebind `stage-induction` to RetractedFiniteCountWitness.stage_nonacyclic. Update target evidence to the coherent retracted witness. Preserve original strict action/records outside the active graph, remove it from target inputs, and route the actual endpoint attachment plus exposed compact/moving suppliers into the retracted construction. Existing triangular-algebra statement remains valid unchanged.

Replace manuscript claim of both inverse identities for each compact pair with the three needed based identities, show the four transfer directions, and retain exact outgoing Hamiltonian attachment. Remove any strict ordinary-stage matrix equality requirement, not merely its name. The compact analytic obligations must be exposed or derived before declaring inventory reconciled.

This review establishes the algebraic simplification, not a proof of the outstanding geometric hypotheses or a completed 685-node publication.

## Follow-up exact-edit draft

`endpoint_edits.json` contains three exact-match draft replacements against the recorded SHA256 of the current TeX source: (1) make the chosen implication and unresolved inputs explicit in the cobordism proposition; (2) replace the endpoint block by all six compact chain maps, precisely three selected compact based identities and the moving total identity; (3) retain the exact outgoing Hamiltonian isomorphism as an unresolved selected-data geometric attachment in the edge specialization. `endpoint_replacement.tex` provides the main replacement for inspection. No canonical source is edited and no TeX build or visual inspection is claimed.

The symmetric original proposition needs a distinguished known incoming index j, with k the other index: use compact bases E0,E_j,C_k. The graph route fixes j to the sphere. Stating both implications as one simultaneous demand would restore homotopy directions the chosen proof does not use.

Graph recommendation: prune/archive the strict `joint--edge-comparison` constructor goal. Do not rename it to a retracted record-construction node: after actual endpoint attachments and the four count/retract identities are supplied, the accepted certificate is record assembly. Rebind the proved final-route/stage-induction statements to their exact accepted retracted theorems; wire target to the actual same-selected endpoint attachment and all required compact/moving suppliers, directly or transitively. Every independently unfinished supplier must remain an explicit ancestor. This eliminates the one strictification obligation while exposing the old work separately.
