# Same-data continuation splice assembly map

**Action:** continuation-maps--breaking-sliced-inverse (#213).  
**Contract baseline:** main `916e927b6bdb9dde0f3dc155eb1594edf171711c`.  
**Status:** source-level dependency and mathematical assembly audit. The action remains Open. No compiler was launched, and pending research modules are not treated as accepted.

## 1. What the existing production assembler already proves

The production theorem `Splice.exists_onePhaseInverse_of_component_cuts` constructs the full right inverse, exact original phase-kernel range, slice injectivity, augmented invertibility and full kernel rank one. It assumes local component right inverses, both exact partitions, both small commutator budgets, local kernel ranks, and the actual approximate physical column. It does **not** assume Fredholmness, a right inverse, index one, or a kernel bound for the full preglue derivative.

Its forward approximate inverse is the literal sum
`Σ put_i ∘ localInverse_i ∘ targetCut_i`. The reverse cuts in `TwoPatch` independently derive injection of the full kernel into the local kernels. The original endpoint index-one and central index-zero component properties are legitimate inputs of the current action; they are not new missing whole-preglue conclusions.

Pinned implementation: [Splice](https://github.com/gexahedron/unit-vector-flows-lean/blob/916e927b6bdb9dde0f3dc155eb1594edf171711c/JainFirst/Unconditional/ContinuationBreakingSlicedInverse/Splice.lean), [TwoPatch](https://github.com/gexahedron/unit-vector-flows-lean/blob/916e927b6bdb9dde0f3dc155eb1594edf171711c/JainFirst/Unconditional/ContinuationBreakingSlicedInverse/TwoPatch.lean).

## 2. Component operators and exact original data

| Required component fact | Exact source route | Status and qualification |
| --- | --- | --- |
| Ordinary directional Fredholmness and a right inverse at slope −δ / +δ | Accepted `NativeOrdinaryOriginalDirectionalAllStages` at 42654468, applied to the original ordinary C, its original Hamiltonian identity and onto linearization | Actual all-stage gate accepted. Includes the empty stage. The explicit initial base-cap certificate is still required; no directional gauge is assumed invertible. |
| Ordinary directional kernel rank at most one | `sectionDirectional_finrank_ker_le_of_growing`, with the all-stage theorem over the entire interval `|a'|≤δ` | Production theorem. The original weighted component index one and onto regularity give its weighted kernel rank one; the exact index transport gives the required directional upper bound. |
| Central inverse and rank zero | Original actual derivative at C,x is Fredholm, onto and index zero; pinned TauCeti index API gives bijectivity; the genuine smooth gauge gives the unweighted central inverse | New source c4132c4d, uncompiled. Both statements preserve C,x,a,δ and planes. The first applies to any coefficient already chosen by the central cut supplier. |
| Same actual original-state coefficient | `RetainedReadoutAt.exists_stateCoefficient` | On main916 with source 9bac3ef3. Its geometry certificate must belong to that same C,x; it is not obtained by enriching an arbitrary weak chart choice. |
| Original physical translation vector | `exists_originalOrdinary_translation_of_originalPacket` at accepted 7c949e88 | Full weighted raw jet, nonzero vector and kernel membership are retained separately. Its auxiliary slice is discarded, preserving the original physical phase. |

The central input is the literal operator
`D_K = fderiv (fun q => C_K.sectionMap(q,a)) x_K`.
`NativeRegularAt` supplies Fredholmness, onto regularity, and equality of its index to the same retained centre index. It does not itself assert index zero. The breaking contract supplies the original index-zero component property; it must be attached to this D_K (using the retained index equality if zero was recorded at the centre).

The new [c413 attachment](https://github.com/gexahedron/unit-vector-flows-lean/blob/c4132c4d4cc9cd5b7c3bdb82801e2e369801da9b/docs/research/continuation-readout-retention-6e96/central-indexzero-inverse-candidate/JainFirst/Pairwise/NativeRetainedContinuationIndexZeroInverse.lean) selects only a coefficient and its inverse, not a new chart or state. Its norm bound is fixed before R. A caller that already has N from the central cut theorem uses its first theorem and that exact N instead of choosing another coefficient.

## 3. What the existing retained suppliers discharge

**The ordinary recovery Q.** The accepted stronger initial supplier `exists_originalOrdinary_regionalRecovery_withTrace` at 186535 returns one Q together with its global smooth-domain, zero, original-radius recovery, regional full first-jet bound and one boundary radius valid on both complete edges. These are precisely the clauses used by the pending ordinary cut and physical-column callers. Choose this stronger tuple once at the original construction. There is no claim that an old weak existential's `Classical.choose` is equal to this stronger choice.

**Endpoint rates.** Main916 `ContinuationPreglueResidual/Paper.lean` already proves `paperRateSuppliers` from the original `OriginalPacketCylindricalWeight`, covering all nine paper cases at their actual retained endpoint members. Its ordinary projection `ordinary_endpointRateSupplier` covers every stage, including empty. `negative_matchedEndJets` and `positive_matchedEndJets` then derive one rate above the same δ for both matched pieces. The hRate premises in the native estimates are therefore predecessor projections when that original weight certificate is retained, not new target estimates.

**Same-T readout naturality and boundary traces.** The existing integration-only EquationPredecessor adapter at e781f88e derives the required full-fibre phase predecessor and boundary traces from the original same-T `PaperRetainedIsContinuous` certificate. The current equation-continuity contract explicitly retains that certificate. The derivative-column hNatural is a projection of this same-T input. The named continuous selector must be chosen initially; an older arbitrary weak T cannot be replaced after its phase is fixed. The exact current-main quantifier audit is already public at eb7d7b7a.

**Central readout geometry.** The accepted local compact/moving constructors can retain the exact readout geometry, but ordinary `NativeRegularAt` as a proposition does not include it. The common-parameter stronger initial selection must retain that property with the same C,x. Its weaker forgetful projection is safe; selecting a fresh richer chart for a previously fixed weak witness is not justified.

**The base-cap retention difference.** Accepted allstage426 consumes
`∃ cap, BaseModelWeightCap G φ ε cap ∧ δ < cap`.
Current `OriginalPacketCylindricalWeight` does not explicitly store it. The existing `selectedWeightOrder_with_originalPacket_baseModels` obtains it at the initial packet choice. A faithful joint initial selector is available: intersect the positive complete-cylindrical cap and the positive base-model cap, invoke the original bounded packet selector once, and retain both certificates at that one F,aL,δ. This is a prospective initial-selection attachment, not a theorem about an already selected weaker δ. A separate bounded candidate is being prepared; this audit does not silently treat the retention gap as closed.

## 4. Actual cut and commutator data now available in source

For an ordinary endpoint breaking, pending 26b85 supplies genuine unweighted native source patch/cut and target merge/cut, with the actual signed shift +R at the negative end and −R at the positive end. Its fixed recovery is the original Q. It returns both completed commutator bounds and the pointwise ordinary composition
`A_o(z)(D_o(z)v) = χ_R(s) v`.

Pending central 5cdc32 supplies the untranslated maps on the strict exact-central region, with the actual original off-centre state x_K. It returns
`A_K(z)(D_K(z)v) = (1-χ_R(s)) v`
and both completed commutator bounds. The central guard support was placed wholly inside the exact-central region, so no separate central off-centre recovery is required.

With constants fixed before R, the source bounds have the form
```text
e_o(ε,R) = ε + [δ/(R/4)^2] B_o + [64 d/R] B_o,
e_K(R)   = [64 d/R] B_K,
d        = cutoffDerivativeBound.
```
The ordinary coefficient/residual terms in e_o are genuinely derived; the physical residual is not set to zero in the splice. The original ordinary radius and actual first jets are retained.

The two pointwise composition identities give the actual source and target partitions using production `FibrePartition` and the native patch/cut composition lemmas. The partition is not a new supplied field. It remains to write the final caller with these exact returned maps.

### Independent coefficient choices need only completed equality

Ordinary and central suppliers may return different Lp coefficients L_o and L_K for the same preglue derivative. It is unnecessary to assert equality of their Lp representatives. Both prove
`D_δ = stripJetOperator δ W.planes 4 L`
and the identity longitudinal slot. The exact smooth gauge therefore gives
`D_0(L) G = T D_δ`.
Since G is surjective, their completed unweighted operators are equal. This is the equality needed to combine the two completed commutator estimates. It must be proved explicitly in the caller.

Likewise, use the c413 first theorem on the **exact** central coefficient already supplied before R. No new central coefficient selection is required.

### Preserve the same physical-column patch

The phase-response theorem at 8c2 chooses v once and works for **every** b with the literal guard-times-frame field. The combined a623 physical-defect wrapper returns only that forward patch, discarding some of 26b's reverse/partition data. A final assembler can retain the full 26b tuple at the same obtain, use 8c2 on that exact forward b, and apply generic 2924 to its actual forward commutator. This avoids independent patch choices. Alternatively equality of the exact map fields can identify separately returned maps, but such equality cannot merely be assumed.

## 5. Return the actual cuts to the original weighted full source

A simple faithful route is to run Splice directly on the original weighted preglue derivative. Keep the two local component operators on their already supplied unweighted carriers. Let G_R be the full preglue source smooth gauge from weight δ to zero, and T_δ its target gauge. For each of the two actual unweighted patches define
```text
put_i^δ       = G_R^{-1} ∘ put_i^0,
cut_i^δ       = cut_i^0 ∘ G_R,
targetPut_i^δ = T_δ^{-1} ∘ targetPut_i^0,
targetCut_i^δ = targetCut_i^0 ∘ T_δ.
```
The two partitions transport exactly. From `D_0 G_R = T_δ D_δ`, the actual forward and reverse defects become
```text
D_δ put_i^δ - targetPut_i^δ D_i
  = T_δ^{-1} (D_0 put_i^0 - targetPut_i^0 D_i),

D_i cut_i^δ - targetCut_i^δ D_δ
  = (D_i cut_i^0 - targetCut_i^0 D_0) G_R.
```
Thus the weighted estimates are derived from the proven unweighted commutators; they are not added as hypotheses.

Production gives the R-independent bounds
`g = exp(|δ|)(1+|δ|)` for both source gauge directions and
`t = exp(|δ|)` for both target gauge directions.
The factor g*t is the established `exp(2|δ|)(1+|δ|)`. No translation is treated as an isometry at nonzero weight. The only translation estimates used here are the already proved genuine weight-zero maps.

These exact transported identities and their norm estimates are still a small implementation task. They have not been claimed as an existing native assembly theorem in this checkpoint.

## 6. Concrete budgets and quantifier order

Fix one original breaking. Let B≥1 bound both components' unweighted cut/patch/merge norms; let H≥1 bound the two chosen local inverse norms. These choices occur before R. The transported cuts above give the splice bound
`A = 2 g t B^2 H`.
The Splice forward and reverse budgets are bounded by
```text
H B t^2 (e_o + e_K),
H B g^2 (e_o + e_K),
```
respectively. Make the first ≤1/2 and the second <1 by choosing one sufficiently small ε>0, then one sufficiently large neck. There is no need to assume a neck-uniform inverse of the full operator.

The fixed original physical phase uses the nonzero normalization `c_R=exp(δR)`. The existing compact-phase source supplies
```text
‖c_R λ_R‖ ≤ B_phase,
‖column_R‖ ≤ exp(δ)(1+δ)^2 B_o ‖v‖,
‖(c_R λ_R) column_R - id‖ ≤ (δ/R) I_phase,
‖D_δ column_R‖ ≤ exp(δ)(1+δ) ‖v‖ e_o,
```
for the same original vector v and the actual selected patch. I_phase is the fixed absolute integral on the original compact test support. All these constants precede ε and R; the same original δ≥0 is retained.

Increase the neck until the column defect is ≤1 and
`phaseError + B_phase*(2*A)*columnError ≤ 1/2`.
Then production Splice returns the original phase-kernel inverse with bound
`(1 + 2*(C_column + 2*A)*B_phase)*(2*A)`.
Adding 1 gives a strictly positive per-member bound if needed.

This route uses a fixed tolerance chosen from the finite budget constants and eventual neck bounds. It does not falsely turn a `∀ ε, eventually R` supplier into an already defined error function tending to zero for an arbitrary preselected family of patches.

## 7. Exact endpoint scope across the nine paper constructors

The geometric central package is stated for the actual retained continuation component and can be used when its readout/brane certificates are available. The present **endpoint** frame, inverse and phase-column assembly is narrower:

| Paper constructor | Endpoint side literally handled by the ordinary pipeline |
| --- | --- |
| ordinary | Both ordinary endpoint sides |
| ordinaryToIncoming | The ordinary side; original incoming-brane support identification must be applied exactly |
| incomingToOrdinary | The ordinary side; same qualification |
| ordinaryToSelectedIncoming | The ordinary side |
| selectedIncomingToOrdinary | The ordinary side |
| compactPhysical | Not supplied by the literal ordinary-family theorem as stated |
| compactFinal | Not supplied by that theorem as stated |
| selectedCompact | Not supplied by that theorem as stated |
| selectedMoving | Not supplied; these are the actual noncompact cylindrical endpoint carriers |

The compact/selected endpoint data must not be replaced by a convenient ordinary family or another height. A future exact identification may reuse existing end analysis, but it must retain the actual operator, branes, full chord and δ. The selected-moving case requires its actual endpoint directional operators, retained recovery/trace/frame estimates and original phase response. A finite-carrier maximum does not repair a missing per-member theorem.

This is the principal remaining **scope** gap toward the complete nine-case paper action, even after the ordinary native assembly is written and compiled. No paper error follows from this missing implementation.

## 8. Finite-carrier uniformity and what remains open

Production `Finite.exists_common_onePhaseInverse_of_finite` already takes finite maxima of per-member inverse bounds and necks, allowing heterogeneous completed sources/targets and neck dependence. It preserves every original D, phase, chart, norm and witness. Apply it to the actual finite dependent union of allowed breaking carriers for the required selected problems, not to all possible seed continuation families and not to a finite sample.

It does not establish that the actual geometric carrier is finite. The current finite-carrier/compactness predecessors remain separate. Once their genuine finite carrier and the per-member native result are supplied, no new uniform-in-neck analytic theorem is required for this final aggregation.

Remaining implementation or attachment tasks, without invented target hypotheses:

1. Joint initial packet/cap retention and same-witness regularity/readout retention before downstream choices.
2. Final ordinary-branch caller retaining the full returned cut tuple, identifying the actual completed preglue operator, and transporting partitions/commutators through the genuine smooth gauge.
3. Explicit numerical eventual-threshold assembly with the original fixed phase/vector, followed by the existing Splice theorem.
4. Actual compiler/audit acceptance of pending central, ordinary, phase and new inverse source.
5. Actual endpoint constructions for the nonordinary selected compact/final/moving branches.
6. The independent geometric finite-carrier input and the final finite maximum application.

## 9. Validation and source identities

`SOURCE-PINS.json` records complete immutable input bytes and Git blob IDs. The author fully read the production splice/uniform/finite/rank/gauge interfaces, current original-weight/rate contracts, and the displayed native supplier contracts. Source and mathematical scope were checked; no fresh compiler output, native source inventory, or actual theorem contract is generated by this audit.

Allstage426 and original translation7c949 have completed accepted gates according to the preserved team evidence. Main916 contains the accepted state coefficient. Central5cdc is a pending actual retry; ordinary26b, compact phase8c2, native physical callera623, generic2924 and newc413 remain source-only here. Their source review is not silently promoted to compiler acceptance.

The host was offline during this checkpoint; the report is saved directly as exact GitHub text. It contains no archive export or compiled cache data. No production, workflow, paper or blueprint source is changed.
