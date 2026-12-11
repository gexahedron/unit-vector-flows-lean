# Local reduction review, session 980c

Baseline: main `bb4df67c3a8c4d4aa726b09c281c45eec1db7e19`, read-only graph audit before integration. The active blueprint has 678 nodes: 606 proved, 71 open, one conditional. Thus unfinished actions = 72. Root owns all shared graph, manuscript and publication changes.

## Rejected shortcuts that must not be credited again

The audit read `blueprint/evidence/proof-reduction-920f/additional-search.md`, `proof-reduction-920f/homotopy-weight-review.md`, and the ordinary-compactification rejection in `proof-reduction-abd9/additional-disc-uniqueness-review.md`.

1. **Three finite-count corollaries are not yet closed by the existing PSS code.** `PSSClassCounts.classCount_twoStage`, `classCount_sum`, `classCount_product` and `classCount_eq_of_boundaryEven` provide finite algebra. They do not attach the actual selected moving i, p, H-count h, common character, two distinct full generator carriers and actual triangular differential under one direction convention. `NativeContinuationCountColumns.nativeContinuationCount` has one generator carrier. `VertexSelectedContinuationCount.IncreasingContinuationTrajectory` explicitly interchanges native positive input and negative output to read a trajectory in increasing longitudinal order. `PSS.comparison` additionally assumes HomologicalComplex/square-zero, forbidden in the raw-operator argument. No retirement is currently credited solely for citing these declarations.

2. **Ordinary compactification is not a direct generic topology application until its arbitrary-source concentrating subsequence is supplied.** `FaceCollars.exists_compactification` has exactly the needed topology output, and its topology prerequisites are available: `NativeInterface.V2.stripModuli_subtype_lindelof`, the original class/index-stratum homeomorphism in `NativeInteriorCharts/RetainedTrineStratum.lean`, native interior convergence identity, designated limit uniqueness, finite tagged faces, and the actual collars. The remaining audited gap in the previous review is hseq: the original extracted sequence in the concentrating branch must FullConverge to the assigned marked-node face. `SelectedDiscAlternative` by itself gives a physical bubble, not that assertion. `disc-native-convergence` runs from FullConverges to physical convergence and cannot be reversed. Do not invoke the stronger and invalid arbitrary-building exhaustion interface.

   A new accepted declaration deserves further inspection: `DiscRawFullConvergence/Assembly.lean` defines `PhysicalFaceSequence` for *arbitrary* original configurations u, not just corrected/glued maps. Its `fullConverges` theorem consumes root all-order jets off the node, physical rescaled disc jets, all component equation convergence, eventual exact energy, eventual original class, positive scale and scale tending to zero. This can repair the previous hseq gap only if the selected critical physical source witnesses supply these exact fields with the same maps, gauges, node and representative. That investigation has been passed to agent proof_reduction; it is not credited here.

3. **Fixed-index energy is not simply the cylindrical inequality.** The previous rejected reduction leaves a compact-Q/full-chord class-to-area adapter; cylindrical data does not instantiate every compact constructor. Root is auditing this separately. Preserve all original choices, the exact index normalization and complete chord data.

4. **Chain index identities are not merely coefficient-class addition.** Collared Maslov APIs compare classes with the same ordered outer ends. A breaking involves levels with different ends and requires coherent endpoint caps/determinant/angle normalization. The coefficient lower label C×P is larger than the original collared graph label gamma0×P; no automatic injective lift can be assumed. Root is auditing this separately.

5. **H native continuity is not continuity of the residual equation alone.** The existing fixed-K continuation theorem requires physical native readout continuity and its original same-frame gauge certificate. Do not silently hide that attachment under equation continuity. This remains unrelated to the finite-count module below.

## Concrete repair being implemented for finite counts

The three exact contracts are:

| Original open action | Required conclusion | Retained geometric producer |
| --- | --- | --- |
| `cylindrical-comparison--comparison-chain-maps` | For each original selected moving K, Phi_K D_in = D_out Phi_K on the two original full finite carriers | Its existing fixed-K full tagged index-one boundary, same-collar sewing and autonomous weight readback |
| `transverse-test-image--independent-weighted-map` | Same equation for the original independent ordinary datum and original common-image datum | Same fixed-K boundary mechanism, original canonical endpoint counts |
| `continuation-homotopies` | Id = p i + d h + h d on the actual triangular total operator, without assuming d squared zero | `continuation-homotopies--weighted-boundary` for the same selected H and K maps |

A new minimal-import Lean module will define finite rectangular count matrices directly from *dependent original fibre types*, with columns = source and rows = target. Its maps are those matrices' mulVecLin maps by definition. It will prove composition is the sum over the complete intermediate carrier and actual ordered fibre pairs, then prove two-tag chain-map and four-tag homotopy identities from original boundary sums. A weight-preserving equivalence theorem will attach an arbitrary original tagged face carrier without changing labels or multiplicities. An explicit transpose lemma will handle native positive-input/negative-output versus increasing-longitudinal order. No HomologicalComplex, new square-zero premise, finite restricted surrogate carrier, reselected K/H, new character, new chord path or new boundary classification is permitted.

Compilation and independent original-contract review are still required. A generic theorem by itself will not be reported as a native application; the exact assignments, fibre direction, identity contribution, existing finite-count producer and same-character substitutions must be documented at integration.


## Exact new finite-count theorem interface

Source: `JainFirst/Pairwise/FiniteWeightedBoundary.lean`, namespace `JainFirst.Pairwise.FiniteWeightedBoundary`. Any ring `[CommRing K] [CharP K 2]` suffices; the application supplies the original chosen field. Every carrier is the whole original carrier. Fintype instances are obtained from the already retained whole-fibre finiteness deduction and reused.

For arbitrary finite generator types I,O,M, finite dependent fibres A : I → M → Type* and B : M → O → Type*, and weights wA,wB:

```
countMatrix F w : Matrix O I K := fun o i => ∑ u : F i o, w i o u
countLinearMap F w : (I → K) →ₗ[K] (O → K) := (countMatrix F w).mulVecLin
PairFibre A B i o := Σ m : M, A i m × B m o
pairWeight wA wB u := wB u.1 o u.2.2 * wA i u.1 u.2.1
pair_sum : (∑ u : PairFibre A B i o, pairWeight wA wB u)
  = (countMatrix B wB * countMatrix A wA) o i
```

M is the complete full-chord carrier. There is no class or energy truncation.

The chain-map theorem takes RIn : I → I → Type*, C : I → O → Type*, ROut : O → O → Type*, their original weights and finiteness of every fibre. Its sole additional hypothesis is

```
∀ i o, ∑ u : (PairFibre RIn C i o ⊕ PairFibre C ROut i o),
  Sum.elim (pairWeight wIn wC) (pairWeight wC wOut) u = 0.
```

It concludes the literal matrix equality `countMatrix C wC * countMatrix RIn wIn = countMatrix ROut wOut * countMatrix C wC`. `chainMap_of_boundary_sum` gives the corresponding countLinearMap equality. `chainMap_of_boundary_equiv` instead takes the original full finite Boundary i o, its original weight, an equivalence with this two-tag carrier, exact weight equality along that equivalence, and its zero sum. It performs the finite reindexing itself.

The homotopy theorem takes IdF,D,H : I → I → Type*, Inc : I → O → Type*, Proj : O → I → Type*, all whole fibres finite with their original weights. Its full boundary is

```
IdF i j ⊕ (PairFibre Inc Proj i j ⊕
  (PairFibre H D i j ⊕ PairFibre D H i j)).
```

The weights are wId, pairWeight wInc wProj, pairWeight wH wD, pairWeight wD wH in that tag order. The only other hypotheses are `countMatrix IdF wId = 1` and vanishing of the sum over this exact boundary. `homotopy_of_boundary_sum` concludes

```
LinearMap.id = countLinearMap Proj wProj ∘ₗ countLinearMap Inc wInc
  + (countLinearMap D wD ∘ₗ countLinearMap H wH
     + countLinearMap H wH ∘ₗ countLinearMap D wD).
```

No separately supplied target i,p,h appears: they are the counts by definition. `homotopy_of_boundary_equiv` reindexes from the original full boundary. `countMatrix_eq_one_of_identity_fibres` supplies the identity hypothesis from empty off-diagonal fibres and a unique diagonal element of weight one. Its hypotheses are the accepted native identity-face statements, not a new identity-matrix assumption.

## Exact copied baseline canonical operator binding

The following record is copied without modification from main bb4df67. It already fixes the selected K map literally as its finite weighted count. The new algebra does not invent or replace that definition.

```json
{
  "id": "canonical-continuation-operator",
  "kind": "derived-definition",
  "retiredProducer": "continuation-maps",
  "inputs": [
    "continuation-regularity",
    "continuation-analysis--native-local-zeros",
    "continuation-analysis--endpoint-compactness",
    "continuation-maps--fixed-index-energy",
    "cylindrical-comparison--actual-index-attachment",
    "continuation-homotopies--bubble-negative-index",
    "continuation-analysis--parameter-fredholm",
    "continuation-analysis--parameter-universal-onto",
    "continuation-analysis--identity-face-regularity",
    "cylindrical-window",
    "mixed-regularity--base-stage",
    "continuation-maps--ordered-levels",
    "continuation-maps--index-zero-single-level",
    "continuation-maps--unbroken-limit-convergence",
    "continuation-maps--bubble-extraction",
    "ordinary-stage-data--chord-finiteness",
    "transverse-test-image--continuation-weight",
    "trace-character",
    "lower-cylinder-weight",
    "cylindrical-test-curves--member-chords-finite"
  ],
  "originalInputs": [
    "continuation-maps--finite-counts",
    "ordinary-stage-data--chord-finiteness",
    "transverse-test-image--continuation-weight",
    "trace-character",
    "lower-cylinder-weight",
    "cylindrical-test-curves--member-chords-finite"
  ],
  "originalSelectedWitnesses": {
    "continuationData": "continuation-data",
    "continuationWeight": "continuation-analysis--common-weight",
    "continuationSection": "continuation-analysis--sections",
    "continuationMember": "continuation-regularity",
    "homotopyData": "continuation-analysis--parameter-data",
    "homotopySection": "continuation-analysis--parameter-sections"
  },
  "consumers": [
    "continuation-homotopies--composition-closeness",
    "continuation-homotopies--composition-collar",
    "continuation-homotopies--end-breaking-collar",
    "continuation-homotopies--end-breaking-slice-closeness",
    "continuation-homotopies--parameter-weight-constancy",
    "cylindrical-comparison--comparison-chain-maps",
    "cylindrical-comparison--identify-triangular-complex",
    "transverse-test-image--independent-weighted-map"
  ],
  "inputCarrier": "I_K: the original full native input chord carrier at s -> +infinity",
  "outputCarrier": "O_K: the original full native output chord carrier at s -> -infinity",
  "zeroDimensionalCarrier": "Z_K(x,y): the ENTIRE original native index-zero fibre for x in I_K and y in O_K",
  "matrix": "M_K(y,x) = sum (u in Z_K(x,y)), originalWeight_K(u)",
  "construction": "Use Fintype.ofFinite on the already finite entire carriers. Set Phi_K : (I_K -> field) ->_linear[field] (O_K -> field) := M_K.mulVecLin. Output rows and input columns may have different carrier types. The map is defined once for each original selected K and supplied unchanged to all eight consumers. Preserve the original full paths, endpoint labels, parameter, character and installed compact/moving native weights.",
  "pinnedDefinition": "Mathlib/LinearAlgebra/Matrix/ToLin.lean: Matrix.mulVecLin",
  "mathlibRevision": "fc4f59e577feb1a4956671bc04ac18aaaf8cd842",
  "matrixConventionTemplate": "JainFirst/Pairwise/FiniteStageCountEndpoint.lean: StageCounts.matrixOver/differentialOver",
  "newHypothesis": false,
  "newGeometricChoice": false,
  "chainMapLawClaimed": false,
  "review": "blueprint/evidence/proof-reduction-abd9/reconciled-mathematical-review.md"
}
```

## Exact native application table

### `cylindrical-comparison--comparison-chain-maps`

Apply `chainMap_of_boundary_equiv` separately to each of the two original selected moving members K.

| Generic argument | Exact original assignment | Existing readback / remaining producer |
| --- | --- | --- |
| I | I_K: all full native chords at positive infinity for K | Canonical-continuation-operator binding above |
| O | O_K: all full native chords at negative infinity for K | Same binding; a distinct type from I is allowed |
| C x y | Entire native `ContinuationStrip K lowerTrack upperTrack x.val y.val` subtype whose **same retained fixed-state derivative at the retained weight** has index zero | Existing canonical Z_K(x,y), with unchanged finite-count prerequisites |
| wC x y u | Original selected installedContinuationWeight of the SAME moving-strip coefficient view, coerced from the selected units into K | `ContinuationMovingCoefficientLabels/Paper.lean` retainedK_coefficientClass; `CylindricalAutonomousContinuationWeights/Evaluation.lean` installedContinuationWeight/installedClassWeight |
| RIn x m; ROut m y | Entire original IsolatedStrip x m, respectively IsolatedStrip m y, on K's actual positive/negative endpoint data | `CylindricalEndBlocks/IsolatedBridge.lean` retainedData_outgoing_isolated_iff_indexOne, retainedData_incoming_isolated_iff_indexOne, selectedStageIsolatedFinite_all; no self-loop omission |
| wIn, wOut | Original retainedMovingWeight on each isolated orbit's full polygonClass, evaluated at the same f | `AutonomousContinuationWeights/Matrix.lean` nativeContinuationModuliWeight_eq_retainedMovingWeight, retained_outgoing_weight_eq, retained_incoming_weight_eq |
| Boundary | Original full tagged fixed-K one-dimensional boundary | Existing fixed-K compactification/coverage deduction and same-C class-addition producer; neither is discharged by this algebra |
| e | Positive-end autonomous breaking → (autonomous,K) in PairFibre RIn C; negative-end autonomous breaking → (K,autonomous) in PairFibre C ROut | Same complete matched chord retained. If the stored tuple lists central K first, explicitly swap appropriate product factors. This is a finite product equivalence, not a change of trajectory or collar |
| hw | Original same-collar class-addition, specialized at the SAME installed character, followed by exact autonomous native-weight readback | Open coherent-class-addition and existing sewing/autonomous-weight prerequisites remain |
| hzero | Zero weighted boundary sum over the actual compact one-manifold | Prior accepted compactification + locally constant full class + even boundary deduction remains; the new theorem does not assume a chain-map identity |

`CylindricalEndBlocks.Main.weightedMatrix Rigid w` is literally `countMatrix Rigid (fun i o u => w u)`. Its weightedDifferential is literally the same countLinearMap. For a boundary written with index-one quotient subtypes, `IsolatedBridge.weightedDifferential_subtype_eq_of_iff` explicitly proves equality with the complete isolated-strip count under the already accepted pointwise equivalence; its weight is unchanged. This is the exact endpoint identification needed before the matrix theorem is applied.

The full type of that already accepted reindexing lemma is:

```
weightedDifferential_subtype_eq_of_iff
  {K α : Type*} [CommRing K] [Fintype α] [DecidableEq α]
  {M : α → α → Type*}
  (P Q : ∀ {x y : α}, M x y → Prop)
  (hPQ : ∀ {x y : α} (q : M x y), P q ↔ Q q)
  [∀ x y, Fintype {q : M x y // P q}]
  [∀ x y, Fintype {q : M x y // Q q}]
  (w : ∀ {x y : α}, M x y → K) :
  weightedDifferential (fun x y => {q : M x y // P q}) (fun q => w q.val)
  = weightedDifferential (fun x y => {q : M x y // Q q}) (fun q => w q.val)
```

Its proof uses Equiv.subtypeEquivRight over the same base orbit, not an independently chosen or reconstructed strip.

### `transverse-test-image--independent-weighted-map`

Use the same `chainMap_of_boundary_equiv`. The two full generator carriers are the original independently selected P(s) and the original compact common-image datum Q. Define C with the **actual selected K whose native positive end is the requested source and native negative end the requested target**. Do not infer this order from the written order of P and Q.

`GraphCoefficients.StageContinuation P Q x y` in HamiltonianImageContinuationWeights.lean is `ContinuationStrip (cylindricalContinuationBetween P Q) ... x.val y.val`, where x is a Q chord at the positive end and y a P chord at the negative end. Consequently this notation counts native Q→P. The native P→Q map uses the original selected opposite comparison (notation StageContinuation Q P when that canonical interpolation is the selected datum). In the paper's increasing-longitudinal notation the arrows reverse, as below. No previously selected member is swapped or replaced; both ordered comparison problems were already retained.

Take RIn/ROut to be all original isolated-strip fibres, and weights to be `(stripWeight f (stageIsolatedExponent ... u) : K)`. `NativeGraphModuli.canonicalStageCounts` sets its exponent **definitionally** to that stageIsolatedExponent for the supplied unchanged datum. `FiniteStageCountEndpoint.StageCounts.matrixOver` and differentialOver are exactly countMatrix and countLinearMap with these arguments. `HamiltonianImageContinuationWeights.stageContinuationWeight_toContinuation` identifies each autonomous component's original coefficient; `stageContinuationWeight_sew` gives the original product for the full matched chord. The original chosen field and units f appear unchanged in all three weights.

The complete sewn-weight theorem is:

```
stageContinuationWeight_sew (f : E → Kˣ)
  (u : ContinuationStrip D  (fun _ => G.vertexConstraint) (fun _ => edgeStage s) middle output)
  (v : ContinuationStrip D' (fun _ => G.vertexConstraint) (fun _ => edgeStage s) input middle) :
  stripWeight f (stageExponent G φ s (u.sewClass v))
  = stageContinuationWeight G φ f u * stageContinuationWeight G φ f v
```

The later comparison between independent data and end data under Hamiltonian/chord gauge is still the separate active `cylindrical-comparison--identify-end-complexes` action. It is not assumed to be a coefficientwise equality and is not retired by this finite-sum result.

### `continuation-homotopies`

Use I = the full native incoming/triangular test-curve chord carrier of the fixed selected A, and O = the full native outgoing/sphere test-curve carrier. D is its whole original isolated-strip fibre with the same retainedMovingWeight; no quotient subset is selected.

NativeRelativeContinuationMovingData.data_hamiltonian_left identifies the left physical window with Kplus(s+T); data_hamiltonian_right identifies the right window with Kminus(s−T). In native input-positive/output-negative order:

- Inc = entire index-zero fibre of the **right** Kminus, from I to O.
- Proj = entire index-zero fibre of the **left** Kplus, from O to I.
- H(i,j) = the entire set of (tau,u) with tau > 0, u a solution of the SAME translatedData Kplus Kminus bplus bminus tau c*, with the original full outer chords i,j and original fixed-tau state index −1. There is no translation quotient on H, nor an independent choice of c*. Its whole-fibre finiteness is the existing retired homotopy-count-finiteness deduction from the still-active parameter-unbroken-convergence inputs.
- IdF(i,j) = entire original native index-zero fibre at tau=0 of the same relative family, with the original relative coefficient view.

The actual composition boundary is often stored in increasing physical order (u_plus,u_minus). Its equivalence to PairFibre Inc Proj sends it to (u_minus,u_plus) at the SAME intermediate full chord. Then pairWeight is exactly w_plus*w_minus, the native sewing order. For negative-end ordinary breaking use PairFibre H D; for positive-end ordinary breaking use PairFibre D H. The original tau value remains part of H.

The accepted ContinuationIdentityFace/NativeCount.lean exports selectedNativeIdentity_fibre_isEmpty_of_ne and selectedNativeIdentity_existsUnique_with_weight for the installed original selector itself. Packaging their solution as the index-zero subtype gives the two hypotheses of countMatrix_eq_one_of_identity_fibres, hence hId without any replacement packet or relative parameter. The common-weight and exact state-index assertions stay those of this theorem.

The hypothesis of homotopy_of_boundary_equiv is exactly the remaining `continuation-homotopies--weighted-boundary` action: it already owns the four original tags, their original same-collar weight identities, and cancellation on the compact relative one-manifold. The algebra introduces neither a new compactification nor new boundary classification. The selected maps are defined once as these countLinearMap values and used everywhere thereafter.

### Longitudinal convention and the actual triangular splitting

The native definitions place positive-end input in a column and negative-end output in a row. The paper's x(−infinity)→y(+infinity) convention transposes **every** ordinary and continuation count. VertexSelectedContinuationCount.IncreasingContinuationTrajectory x i j := NativeContinuationTrajectory x j i documents this exact reversal on native maps. The new countMatrix_reverse works for distinct carriers. chainMap_matrix_transpose transforms C DIn = DOut C into C.transpose DOut.transpose = DIn.transpose C.transpose. homotopy_matrix_transpose transforms the complete formula, swapping Inc/Proj and the two end-breaking terms. Thus the original Kplus/Kminus windows are not swapped physically.

The baseline end-block source provides the original full native-to-triangular linear equivalences and intertwining: CylindricalEndBlocks.Main.incoming_isolated_triangular_stageCounts, selected_regular_endBlocks, and IsolatedBridge.selected_regular_endBlocks_isolated. Use those same equivalences and their already selected endpoint gauges. If Psi maps the displayed triangular coordinates to the native full carrier and Theta maps sphere coordinates to the native outgoing carrier, the displayed maps are defined as Theta.symm ∘ Inc ∘ Psi, Psi.symm ∘ Proj ∘ Theta, and Psi.symm ∘ H ∘ Psi. This is conjugation of the exact equations, not an independently supplied ChainRetract. The later independently selected ordinary-stage comparison remains its active action.

The original ChainRetract API did not contain this exact coordinate transport; it has now been implemented and freshly checked in the new module. `transportMap e0 e1 a` is definitionally `e1.symm.toLinearMap.comp (a.comp e0.toLinearMap)`. `transportMap_eq_of_intertwines` proves this is the original displayed map b whenever `a.comp e0.toLinearMap = e1.toLinearMap.comp b`, exactly the accepted end-block intertwining. `chainMap_conjugate` transports the rectangular chain equation under the two specified equivalences. `homotopy_conjugate` transports the same Inc, Proj and H together; its proof cancels the very same intermediate equivalence. There is no surviving coordinate-transport adapter to complete.

The full transport theorem statements (all modules are arbitrary K-modules with additive commutative groups) are:

```
transportMap_eq_of_intertwines
  (e0 : V0 ≃ₗ[K] W0) (e1 : V1 ≃ₗ[K] W1)
  (a : W0 →ₗ[K] W1) (b : V0 →ₗ[K] V1)
  (h : a.comp e0.toLinearMap = e1.toLinearMap.comp b) :
  transportMap e0 e1 a = b

chainMap_conjugate
  (e0 : V0 ≃ₗ[K] W0) (e1 : V1 ≃ₗ[K] W1)
  (DIn : W0 →ₗ[K] W0) (DOut : W1 →ₗ[K] W1) (C : W0 →ₗ[K] W1)
  (h : C.comp DIn = DOut.comp C) :
  (transportMap e0 e1 C).comp (transportMap e0 e0 DIn)
  = (transportMap e1 e1 DOut).comp (transportMap e0 e1 C)

homotopy_conjugate
  (e0 : V0 ≃ₗ[K] W0) (e1 : V1 ≃ₗ[K] W1)
  (D H : W0 →ₗ[K] W0) (Inc : W0 →ₗ[K] W1) (Proj : W1 →ₗ[K] W0)
  (h : LinearMap.id = Proj.comp Inc + (D.comp H + H.comp D)) :
  LinearMap.id = (transportMap e1 e0 Proj).comp (transportMap e0 e1 Inc)
    + ((transportMap e0 e0 D).comp (transportMap e0 e0 H)
       + (transportMap e0 e0 H).comp (transportMap e0 e0 D))
```

Apply the two endpoint `transportMap_eq_of_intertwines` equalities to the conclusion. This is the displayed original triangular homotopy, with i,p,h given by the same transported counted maps. The module requires no square-zero or homological-complex structure at any step.

## Current compiler outcome

Fresh `local_ci.py plan --base origin/main --contribution ci/lean/contributions/finite-weighted-boundary-980c.json`, then `build --plan .lean-ci/plan.json --fresh`, passed on Lean 4.36.0. Final run (including coordinate transport): `.lean-ci/runs/1796953780404110302`. Both implementation and exhaustive audit were freshly strict checked with warnings treated as errors. Inventory: 38 actual-origin declarations, including two private declarations; 29 required public heads (20 theorems, nine definitions/abbreviations). Every recursive axiom set is contained in propext, Classical.choice, Quot.sound. This receipt is compilation and exhaustive type/body/axiom evidence, not by itself the final independent native-contract acceptance.


The final untruncated build plus fresh-root audit log is `/workspace/scratch/980c823349ea/finite-weighted-boundary-ci.log` (411451 bytes). Implementation SHA256 `0c2847b182d51f35ebf21a2f6a1fc7b20ff57ad62ab18a51d4903edfb6a7d94b`; audit SHA256 `d0650c8d52e76f42b2737093ad648de4128fd2398061e04ebdab52be1542e91c`. Final receipt supersedes the earlier 22-head build.
