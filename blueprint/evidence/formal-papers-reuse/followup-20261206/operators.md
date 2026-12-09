# Schur follow-up: concrete native consumer savings

Status: source-only drafts handed to root on 6 December 2026. No build, recursive
axiom audit, Git action, canonical source edit, or blueprint status change was
performed by this agent. The finite-parameter and matching-norm drafts are frozen
for root integration. An independent referee and root own acceptance.

The upstream source is
`/private/tmp/formal-papers-reuse-20261205/PaperLib/Analysis/Fredholm/SchurReduction.lean`,
at the task-supplied revision `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`.
The source is useful substantial operator theory; the disposition below does not
reject it merely because it fails to close a whole geometric action.

## The three delivered drafts

1. `ContinuationStateFamilyFredholm.lean`: the actual definition
   `continuationStateFamilyLinearization L columns` equals the coproduct of the
   **same** state map `L` and the literal finite Hamiltonian columns at zero.
   Existing TauCeti `IsFredholm.coprod_of_finiteDimensional` and `index_coprod`
   yield Fredholmness and index `L.index + n`. The two `fderiv` corollaries use
   the existing simultaneous `hasFDerivAt_continuationStateFamily` theorem to
   attach these facts to the nonlinear map at `(0,0)`.
2. `NodalMatchingRightInverseNorm.lean`: for supplied component inverses `Q,Q'`
   and a supplied `K : P →L[ℝ] D.ker` right-inverting the same disc evaluation
   `ev.domRestrict D.ker`, constructs an inverse `R` with codomain exactly
   `(nodeDifference ev ev').ker` for
   `(D.prodMap D').domRestrict (nodeDifference ev ev').ker`. It proves
   `‖R‖ ≤ (1 + ‖K‖ * (‖ev‖ + ‖ev'‖)) * max ‖Q‖ ‖Q'‖`.
3. `MatchedSpliceUniformInverse.lean`: obtains one such `R` before the neck
   parameter and applies
   `StripGluing.eventually_exists_uniform_rightInverse_of_splice` with that
   **same** `R` and that exact matching kernel as the broken source. Under the
   explicit patch/cutoff norm, exact target partition, and commutator-decay
   hypotheses, the glued inverses have eventual bound
   `2 * (A * ((1 + ‖K‖ * (‖ev‖ + ‖ev'‖)) * max ‖Q‖ ‖Q'‖) * B)`.
   Nonnegativity of both `A` and `B` is explicit.

No proof text was copied from SchurReduction. The first reuses already pinned
TauCeti results; the matching construction is a small new specialization of
triangular correction to the native constraint. Its substantive addition is the
exact matching/right-inverse proof and its reusable quantitative bound, with an
actual consumer in the existing splice theorem.

## Five perspectives

| Perspective | Exact source findings and disposition |
| --- | --- |
| Block factorization to actual index | PaperLib `schur_block_factorization` lines 247–277 uses source and target topological complements plus `e : X' ≃L Y'` and the literal equation `P_Y' (D x') = e x'`. `index_eq_index_schurComplement` lines 454–461 and the Fredholm equivalence lines 463–470 then remove the invertible block. This is worth reusing if an actual coupled operator is supplied with those blocks. In the presently chosen native index route, `PolygonFredholmExcision.fredholm_index_of_compact_comparison` lines 36–54 already transfers Fredholmness/index along actual bounded domain/target equivalences with a compact error, and `fredholm_index_cancel_cap` lines 56–75 already cancels a capping operator. Schur does not replace the required identification of the original continuation state operator with its collared/capped class. No second general index transport theory is needed for those existing comparison contracts. |
| Finite-parameter stabilization versus invertible-block elimination | `WeightedParameter.lean` lines 143–174 defines and differentiates the literal finite Hamiltonian family. No Fredholm/index head for this definition was found repo-wide; only `TrineParameterSection.lean` additionally consumes it. TauCeti `Stabilization.lean:56` and `Parametric.lean:593` already solve the correct finite-domain problem without an invertible parameter block. The first draft supplies this missing exact attachment. `PolygonFredholmExcision.fredholm_index_with_parameters:81` and `Floer/ParametricStripIndex.ordinary_parameter_index:31` are existing generic/one-dimensional counterparts, not facts about this nonlinear map. |
| Actual diagonal kernel/exterior splitting | `Diagonal/Planes/Conjugation.reassoc_blockReduction:155` proves reduction after exact plane and symbol identities, using native fibre transport and direct-product operators. `Planes/Reduction.sameFibre_planes_blockReduction:110` applies it to the retained actual section and compact section, with the same `δ`, frames and centre symbols. `Planes/SameFibreSplit.sameFibreSplit:40` and `splitDiagonalTransfer:48` assemble the result. The off-diagonal blocks are already zero at this consumer; a Schur shear would be the identity. `Diagonal/Main.memberDiagonalTransfer_of_jointFredholm:108` already consumes the needed member hypothesis. What remains is the joint `(p,b)` Fredholm window and retained-family/baseline attachment, not elimination of another coupled block. |
| Matching constraint and uniform inverse constants | `GluingNodalMatching.nodalPair_regular:140` already proves Fredholmness, the exact matching index, and existence of a bounded inverse on the exact native matching kernel. It does not bound that inverse in the supplied component inverses and same-disc evaluation lift. The second draft adds precisely that estimate; the third consumes it in the chosen splice theorem. This removes quantitative matching bookkeeping that would otherwise be needed when proving the actual minimal-disc inverse action. It neither claims uniform lift bounds from pointwise surjectivity nor supplies geometric neck estimates. |
| Minimal-disc smoothing index | `DiscFaceIndex/ClassIndexTwo.selectedSection_index_eq_two_of_lowerClass:100` and the upper version at 118 already prove index two of the **retained selected section** from the original smoothing class identity. `DiscFaceIndex/Main.discFaceIndexFor_of_lowerSmoothingClass:64` and upper at 74 apply it to a supplied genuine family. These use the actual stationary index zero and native relative index, so a separate Schur comparison would impose extra block-equivalence data without removing the missing smoothing-class proof. The quantified smoothing family and its original class addition remain open; the algebraic implication is already available. |

## Exact open-action scope

- `continuation-analysis--parameter-fredholm` and `--parameter-index`: the
  first draft proves the finite **Hamiltonian perturbation parameter** instance
  at its reference point. It does not assert that this parameter is the actual
  moving-boundary homotopy parameter `τ`, nor attach any arbitrary `H_τ,c` to
  that family. The actual parameter section, exact state block, moving-boundary
  tangent contribution, and original completion/weight are still required.
- `cylindrical-test-curves--diagonal-split-transfer`: no replacement draft;
  exact existing direct-sum transport is the cheaper reusable component.
- `uniform-right-inverse`: the new drafts supply fixed-configuration matching
  and a conditional eventual neck bound. Uniformity over actual discs and
  marked points, exact evaluation-coordinate identification, cut/patch maps and
  their frozen-norm bounds, and the actual neck commutator estimate remain.
- `local-index-gluing--disc-face-index`: no new algebraic index theory is
  needed once the retained smoothing-class identity is supplied. The cited
  ClassIndexTwo route concerns the retained proper stages `P(s), s ≠ ∅`;
  it does not independently settle the separately chosen `Q = S` weight.
- `cylindrical-comparison--actual-index-attachment`: the Euclidean moving-boundary
  theorem `exists_index_stripEuclidean_of_movingBoundary:35` is for the explicit
  `stripConstantPrincipal (stripEuclideanPrincipal ...) δ P 4` and assumes its
  Fredholmness, actual projector decay and end invertibility. It does not identify
  the full state derivative of an arbitrary retained continuation family.
  The missing original-operator and Maslov-class attachment is not a Schur
  kernel/cokernel calculation already supplied with blocks.

## Native same-disc instantiation of the new inverse

`RoundDiscEndpointChart.lean:76–94` gives, for its one selected chart:

- disc source `E = slice.ker`;
- disc equation `D = (fderiv ℝ f 0).comp slice.ker.subtypeL`;
- marked evaluation `ev = fderiv ℝ eval 0` with target `P = brane.modelSpace`;
- surjectivity of `D` and of `ev.domRestrict D.ker`.

For finite-dimensional `P`, the existing
`ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional`
supplies a bounded lift into that **same** `D.ker`. Its norm is not uniform merely
because that existence theorem applies pointwise. The stationary main is the
second component: its inverse is `Q'`, and no evaluation-surjectivity assumption
is made on its zero kernel. The formula corrects the disc component by
`K (ev (Q y.1) - ev' (Q' y.2))`, leaving the second component unchanged.
The raw two-automorphism disc source is not substituted for `slice.ker`.

## Dependencies and verification boundary

The parameter draft directly imports the native WeightedParameter module and
already pinned TauCeti Fredholm Stabilization/Parametric modules. The norm draft
directly imports `JainFirst.Native.GluingNodalMatching` and Mathlib operator
products; GluingNodalMatching already imports `StripGluingInverse`. The splice
draft imports root's chosen destination `JainFirst.Native.GluingNodalMatchingNorm`
and can instead be appended to it. This adds no PaperLib Schur import, no
Lyapunov–Schmidt or sphere-orientation dependency, and no new axiom.

“No new axiom” describes the written source: no axiom/sorry declaration is
introduced. It is not a recursive standard-three-axiom certification. Strict
compilation and exhaustive origin/closure auditing are exclusively root's
next steps. File digests and declaration sources are recorded in `provenance.json`.
