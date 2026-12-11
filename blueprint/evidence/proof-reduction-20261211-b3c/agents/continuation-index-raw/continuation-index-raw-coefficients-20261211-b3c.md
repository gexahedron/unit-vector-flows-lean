# Raw coefficient and end-complex audit — UNDER REVIEW

Scope: read-only audit of `5540b7a7cd6707adc3952da36af914702e7d9579`, 660 nodes / 52 Open. No Lean compilation, git mutation, cache copy, canonical edit, external-model consultation or source modification was performed. All claims below are source inspection and mathematical reasoning, not new compiler acceptance. The report answers the continuation-index subtask concerning raw coefficients and finite-operator replacement.

## Result

**No NEW positive net Open reduction is certified by this sub-audit.** The useful raw rectangular count route is already accepted in round 980c, while the independent native end comparison still has a genuinely different source datum. None of the following proposals passes the literal original full-proof contract. Thus proposed retirements = 0, added obligations = 0, net Open decrease = 0; no consumer rewrite or obsolete-node closure is proposed.

## Exact existing raw-count theorem and mathematical proof

`JainFirst/Pairwise/FiniteWeightedBoundary.lean:35–43` defines, for complete original fibres `F : I → O → Type*`,

```
countMatrix F w : Matrix O I K := fun o i => ∑ u : F i o, w i o u
countLinearMap F w : (I → K) →ₗ[K] (O → K) := (countMatrix F w).mulVecLin
```

The carriers `I` and `O` may differ. There is no `HomologicalComplex` or square-zero input.

At lines 84–100, the matched two-level fibre and its weight are

```
PairFibre A B i o := Σ m : M, A i m × B m o
pairWeight wA wB u := wB u.1 o u.2.2 * wA i u.1 u.2.1
∑ u : PairFibre A B i o, pairWeight wA wB u
  = (countMatrix B wB * countMatrix A wA) o i
```

Proof: split the finite sigma sum over the *entire* intermediate chord carrier `M`, then the product sum over the two entire component fibres; distribute multiplication. This is exactly full matrix multiplication, with output rows and positive-end input columns. It neither discards class fibres nor introduces a finite surrogate source.

The exact same-data chain-map type is lines 155–166:

```
chainMap_of_boundary_equiv [CharP K 2]
  (Boundary : I → O → Type*) [∀ i o, Fintype (Boundary i o)]
  (wBoundary : ∀ i o, Boundary i o → K)
  (e : ∀ i o, Boundary i o ≃ ChainBoundary RIn C ROut i o)
  (hw : ∀ i o u, wBoundary i o u =
    chainBoundaryWeight RIn C ROut wIn wC wOut (e i o u))
  (hzero : ∀ i o, (∑ u : Boundary i o, wBoundary i o u) = 0) :
  (countLinearMap C wC).comp (countLinearMap RIn wIn) =
    (countLinearMap ROut wOut).comp (countLinearMap C wC)
```

Its proof splits the two original boundary tags, identifies both complete pair sums by the previous identity, and uses characteristic two to turn the zero sum into equality. The four-tag analogue `homotopy_of_boundary_equiv`, lines 233–247, concludes

```
LinearMap.id = countLinearMap Proj wProj ∘ₗ countLinearMap Inc wInc
  + (countLinearMap D wD ∘ₗ countLinearMap H wH
     + countLinearMap H wH ∘ₗ countLinearMap D wD)
```

from `countMatrix IdF wId = 1`, the complete four-tag boundary equivalence, exact original weights, and zero weighted boundary. It retains the original counted `i,p,h` literally. Lines 286–325 then transport the chain and homotopy identities together under *specified* linear equivalences; the same intermediate equivalence cancels in the composition term.

Round 980c already supplies the exact native substitutions and acceptance: `blueprint/evidence/proof-reduction-980c/finite-count-application-review.md:151–232`. In particular, index-zero fibres use the identical selected fixed-state derivative at the retained weight; original K/H members, full chords, installed character and two windows are unchanged. Lines 207 and 230 explicitly retain independent ordinary/end comparison as a distinct action. This route cannot be counted a second time.

## Six checked routes and cost ledger

| Route, all UNDER REVIEW | Actual source-level outcome | New obligation if forced | Net new Open decrease |
| --- | --- | --- | --- |
| 1. Work only with raw native weighted coefficients and skip finite-operator replacement | Already accomplished: `FiniteWeightedBoundary:35–43,155–166,233–247`; adopted 980c for the three original finite-count corollaries | None for the accepted algebra; no surviving Open action is discharged | 0 |
| 2. Use exact complete fibre equivalence to identify the remaining maps | `countMatrix_eq_of_fibreEquiv:47–54` requires `∀ i o, F i o ≃ G i o` and weight equality on that equivalence. No equivalence is supplied between independently selected original `P.data s` and `Q.data pStar (s,false)` | A new same-native-data trajectory equivalence and exact weight attachment, or the already charged geometric comparison | ≤0 |
| 3. Use proved end-block gauge conjugacy as the independent endpoint comparison | `EndBlocks/Main:771–799` intertwines native ambient counts with counts over `Q.data p`; `falseEndStageCounts:848–854` sets its datum literally to `Q.data p (s',false)`. It does not set it to `P.data s'`. `incoming_isolated_triangular_stageCounts:866ff` likewise uses those same Q carriers | Exact independent P–Q comparison (unchanged remaining geometry), not a basis reindexing | ≤0 |
| 4. Replace strict EdgeComparison by the weaker existing retracted endpoint | `RetractedEdgeComparison:44–62` asks for FOUR explicit counted ChainRetracts. The file provides no native instantiation and only converts strict→retracted at79–86. The graph endpoint itself changes from strict `EdgeComparison` to `RetractedEdgeComparison` | At least the unconstructed independent compact native round trips and their endpoint/readback attachments; strict original contract still unproved | Not admissible; no literal-contract reduction |
| 5. Turn the parameter class-addition actions into scalar weight multiplication because finite boundaries only consume weights | This would narrow both full signed labelled-class contracts. Character evaluation is generally not injective. It also cannot close the finer collared/capped index attachment | Retain full class geometry as a separate obligation, or prove a new exact class bridge; neither is supplied by scalar equality | ≤0; forbidden narrowing |
| 6. Remove `joint--edge-comparison` as a structure constructor after raw count identities | `RawFiniteCountWitness.replaceEdge:39–41` still literally requires `EdgeComparison` on the two SAME chosen ordinary-stage operators. `EdgeReplacement:35–39` requires a strict triangular operator on those operators. Existing raw boundary identities apply to actual selected cylindrical/end operators, and accepted Q end-block gauges do not identify Q with independent P | Exact strict ordinary/end attachment or a new strictification theorem preserving the specified native counted maps | ≤0 |

## The strict field that survives

`JainFirst/Pairwise/RawFiniteStageCountEndpoint.lean:35–43` retains

```
replaceEdge : ∀ s e, e ∉ s →
  EdgeComparison ((stage (insert e s)).differentialOver f)
    ((stage s).differentialOver f)
```

`JainFirst/Pairwise/EdgeReplacement.lean:18–24` defines `ChainRetract d d'` with literal maps `i,p,h`, the two pointwise chain-map equations, and `x = p(i x) + d(h x) + h(d x)`. At35–39 the strict `EdgeComparison` uses `triangular s a t` and a retraction to the *same* `s`.

The generic weaker endpoint has mathematically valid acyclicity propagation, but it does not construct that strict field. Its four obligations at `RetractedEdgeComparison.lean:50–53` are

```
sphereIncoming : ChainRetract dU s
sphereOutgoing : ChainRetract dO s
cylinder : ChainRetract (triangular dU a dW) dO
torusIncoming : ChainRetract t dW
```

Existing actual cylindrical K/H count and end-block transport can supply the cylinder direction after its original geometric producers. They do not thereby supply the independent native compact comparisons in the other three directions or change literal `Q` data to literal `P` data. A repo-wide `ChainRetract`/`RetractedEdgeComparison` search found definitions, endpoint hypotheses, audits and strict→weaker conversions, but no additional native endpoint-instantiation theorem.

Prior decisions were checked, not silently repeated: `proof-reduction-7cbd/chain-retract-review.md` retires only the redundant six-field constructor while retaining the strict end action; `7cbd/triangular-identification-review.md` makes the Q-versus-P boundary explicit. `proof-reduction-0afad/broad-review.md:63` already declines this weaker-retract shortcut. Round980c resolves the previously missing raw finite algebra but explicitly preserves independent end comparison. Round920f rejects coefficient-class→collared-index inference at `integration-review.md:38–46`.

## Index metadata warning for the parent audit

The current `capped-weights--continuation-parameter-class-addition` evidence says the parameter chain-index identity gives state index zero from `(-1)+1`. Its statement gives addition of original coefficient-labelled classes. Round920f's rejection for fixed K observes that the installed moving coefficient class is in the enlarged lower label, whereas the geometric index class is in the genuine graph lower label. Exact current sources are `ContinuationMovingCoefficientLabels/OriginalContract.lean:249` (`retainedK_originalClass`) and286 (`retainedH_originalClass`), `Geometry.lean:76` (every profile lies in the enlarged coefficient lower support), and `ContinuationCollaredClass/ActualTransverseCorrection.lean:129` (actual graph-labelled collared class). Unless the parameter chain-index action has an extra exact same-map bridge that the parent locates, the quoted H index sentence appears to have the same unproved class-type transport. This is a warning to preserve obligations, not a proposed retirement.

## Consumer/dependency instructions

No canonical change is proposed. Preserve `cylindrical-comparison--identify-end-complexes` and its sole direct consumer `joint--edge-comparison`; preserve the latter's original strict statement and original generic-field coefficients. Keep both coherent-class-addition actions and fixed-K recovered-index-one Open. Preserve all original frame/phase/inverse/physical-jet/compactification/class/index suppliers and selected witnesses. No obsolete node can be closed from this audit.
