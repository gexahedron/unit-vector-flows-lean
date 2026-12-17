module

public import JainFirst.Unconditional.Final.InteriorAnalyticPremises
public import JainFirst.PaperFaithful.RootNative
public import JainFirst.PaperFaithful.CO.GraphMaps
import all JainFirst.PaperFaithful.CO.GraphMaps
import all JainFirst.Unconditional.Final.InteriorAnalyticPremises
import all JainFirst.PaperFaithful.RootNative
import all JainFirst.PaperFaithful.ReducedConstruction
import all JainFirst.PaperFaithful.ClassesNative
import all JainFirst.PaperFaithful.ClassesCounts
import all JainFirst.PaperFaithful.ClassesGeometry
import all JainFirst.Floer.V3.PositiveCounts
import all JainFirst.Floer.V3.MixedCounts
import all JainFirst.Floer.V3.CurvedInsertions
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.V2.GraphCountConstruction

/-!
# The geometric inputs consumed by the direct endpoint

The analytic fields of `PaperFaithful.AnalyticPremises` (charts, realization, regularity,
index grading on `D`, `S`, `T`) are read by exactly one consumer in the whole chain:
`PaperFaithful.countParity_of_regular_index`, inside `nativeCountConclusions_of_gluing`,
which turns them into `CountParity` of the positive counts of `D`, `S` and `T`. The direct
endpoint therefore takes these three parity statements themselves as its premise
(`DirectCountPremises`), and depends on no chart predicate.

Of the other conjuncts of `AnalyticPremises`, a consumer reads only
* `V4.BoundaryStructureAt D none J_prod` (`completedEndpoint_formula`: the endpoint
  potential of the label `none`, used for the mixed scalar squares on `D` and for the ring
  boundary on `T`), and
* `V4.DisjointPairHamiltonian G D` (the final intersection step).
These two form `DirectSpecPremises`. `V4.PerturbationCoherence D` and the boundary
structures at `some .vertex`, `some .edge`, `some .torus` are passed by the original
endpoint only into fields of `V4.GraphCountPremises` that
`V4.intersection_of_graphCountPremises` never reads (`hcoh`; `VertexEdgePotentialsZero`;
`CriticalTorusPotentialZero` and the ring disc potential); they are dropped.

Of `PaperFaithful.NativeCompactificationAcceptance` a consumer reads only finite realized
classes at positive arities (positive rigid finiteness) and the full-building
compactification (bubble-inclusive gluing); `ConsumedCompactificationAcceptance` keeps
exactly these two (stable extraction is not read).

Proved here: both existing analytic premises imply the new ones
(`directCountPremises_of_analyticPremises`, `directCountPremises_of_interiorAnalyticPremises`,
`directSpecPremises_of_analyticPremises`, `directSpecPremises_of_interiorAnalyticPremises`),
and the count identities used downstream are re-derived from them and the gluing, split into
the source part (`D`, `S`) and the universal-torus part (`T`).
-/

public noncomputable section

open CategoryTheory Function Set TauCeti
open JainFirst.Floer JainFirst.Floer.V3
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048

set_option allowUnsafeReducibility true in
attribute [local reducible] V2.decoration V2.graphLabels

section Geometry

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L)

/-! ### The consumed part of a native compactification -/

variable (J : O → SmoothAlmostComplexStructure I M) (μ : ∀ a, DiscClass (L a) → ℤ)

/-- The two parts of `PaperFaithful.NativeCompactificationAcceptance` that a consumer reads:
finite realized classes at positive arities (read by
`positiveRigidFiniteness_of_nativeCompactification`) and the full-building compactification
(read by `bubbleInclusive_of_nativeCompactification`). The stable-extraction conjunct is
read by neither. -/
@[expose] def ConsumedCompactificationAcceptance : Prop :=
  (∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
    (x : ∀ k : Fin n, D.Generators (X k.castSucc) (X k.succ))
    (z : D.Generators (X 0) (X (Fin.last n))),
    NativeInterface.V2.FiniteRealizedClassesAcceptance D X x z) ∧
    ∃ full : ∀ n (X : Fin (n + 1) → O)
      (x : ∀ k : Fin n, D.Generators (X k.castSucc) (X k.succ))
      (z : D.Generators (X 0) (X (Fin.last n)))
      (B : NativeInterface.RelativeClass L),
      V2.StableCompactification D J μ X x z B → NativeInterface.V2.FullBuilding D J,
      NativeInterface.V2.CompactificationAcceptance D J μ full

theorem consumedCompactificationAcceptance_of_native
    (h : PaperFaithful.NativeCompactificationAcceptance D J μ) :
    ConsumedCompactificationAcceptance D J μ :=
  ⟨fun n hn X x z ↦ (h.1 n hn X x z).2, h.2⟩

/-- Positive rigid finiteness, as in `positiveRigidFiniteness_of_nativeCompactification`. -/
theorem positiveRigidFiniteness_of_consumedCompactification
    (h : ConsumedCompactificationAcceptance D J μ) : PositiveRigidFiniteness D := by
  intro n X x z
  exact NativeInterface.V2.finite_rigid_of_finiteRealizedClasses D X x z
    (h.1 (n + 1) (Nat.succ_pos n) X x z)

/-- The bubble-inclusive gluing, as in `bubbleInclusive_of_nativeCompactification`. -/
theorem bubbleInclusive_of_consumedCompactification
    (h : ConsumedCompactificationAcceptance D J μ) : V2.BubbleInclusiveGluing D J μ := by
  obtain ⟨full, hfull⟩ := h.2
  exact NativeInterface.V2.bubbleInclusive_of_compactification D J μ full hfull

end Geometry

/-! ### The graph premises -/

section Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

/-- **The consumed count premise.** Parity of the actual positive counts of `D` and of its
literal source and universal pullbacks. This is the only consequence of the analytic fields
that any consumer reads. -/
@[expose] def DirectCountPremises
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (fR : PositiveRigidFiniteness D)
    (fSource : PositiveRigidFiniteness (V2.pullbackGeometry D
      (some : V2.Label → Option V2.Label)))
    (fTorus : PositiveRigidFiniteness (V2.pullbackGeometry D
      (fun _ : Unit ↦ (none : Option V2.Label)))) : Prop :=
  CountParity D fR ∧
    CountParity (V2.pullbackGeometry D (some : V2.Label → Option V2.Label)) fSource ∧
    CountParity (V2.pullbackGeometry D (fun _ : Unit ↦ (none : Option V2.Label))) fTorus

/-- The source part of `DirectCountPremises`: parity of the positive counts of `D` and of
its literal source pullback. -/
@[expose] def SourceCountPremises
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (fR : PositiveRigidFiniteness D)
    (fSource : PositiveRigidFiniteness (V2.pullbackGeometry D
      (some : V2.Label → Option V2.Label))) : Prop :=
  CountParity D fR ∧
    CountParity (V2.pullbackGeometry D (some : V2.Label → Option V2.Label)) fSource

omit [Fintype V] in
theorem sourceCountPremises_of_direct
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (fR : PositiveRigidFiniteness D)
    (fSource : PositiveRigidFiniteness (V2.pullbackGeometry D
      (some : V2.Label → Option V2.Label)))
    (fTorus : PositiveRigidFiniteness (V2.pullbackGeometry D
      (fun _ : Unit ↦ (none : Option V2.Label))))
    (h : DirectCountPremises G D fR fSource fTorus) : SourceCountPremises G D fR fSource :=
  ⟨h.1, h.2.1⟩

/-- **The consumed specification facts.** The product boundary structure at the label `none`
and the disjoint-pair Hamiltonian convention: the only conjuncts of `AnalyticPremises`
besides the analytic fields that a consumer reads. -/
@[expose] def DirectSpecPremises
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G)) : Prop :=
  V4.BoundaryStructureAt D none (V4.potentialProductStructure (Dart E)) ∧
    V4.DisjointPairHamiltonian G D

omit [Fintype V] in
/-- Nothing is lost: the original analytic premise gives the three parities, by the original
consumer `countParity_of_regular_index`. -/
theorem directCountPremises_of_analyticPremises
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (fR : PositiveRigidFiniteness D)
    (fSource : PositiveRigidFiniteness (V2.pullbackGeometry D
      (some : V2.Label → Option V2.Label)))
    (fTorus : PositiveRigidFiniteness (V2.pullbackGeometry D
      (fun _ : Unit ↦ (none : Option V2.Label))))
    (hA : PaperFaithful.AnalyticPremises G D) : DirectCountPremises G D fR fSource fTorus := by
  obtain ⟨A, AS, AT, -, -, hreg, hindex, -, hregS, hindexS, -, hregT, hindexT,
    -, -, -, -, -⟩ := hA
  exact ⟨PaperFaithful.countParity_of_regular_index D fR A hreg hindex,
    PaperFaithful.countParity_of_regular_index _ fSource AS hregS hindexS,
    PaperFaithful.countParity_of_regular_index _ fTorus AT hregT hindexT⟩

omit [Fintype V] in
/-- Gate2's interior-representative premise gives the three parities, by
`countParity_of_interiorAnalyticFields`. -/
theorem directCountPremises_of_interiorAnalyticPremises
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (fR : PositiveRigidFiniteness D)
    (fSource : PositiveRigidFiniteness (V2.pullbackGeometry D
      (some : V2.Label → Option V2.Label)))
    (fTorus : PositiveRigidFiniteness (V2.pullbackGeometry D
      (fun _ : Unit ↦ (none : Option V2.Label))))
    (hA : InteriorAnalyticPremises G D) : DirectCountPremises G D fR fSource fTorus := by
  obtain ⟨A, AS, AT, -, hFD, hFS, hFT, -, -, -, -, -⟩ := hA
  exact ⟨countParity_of_interiorAnalyticFields D fR A hFD,
    countParity_of_interiorAnalyticFields _ fSource AS hFS,
    countParity_of_interiorAnalyticFields _ fTorus AT hFT⟩

omit [Fintype V] in
/-- The original analytic premise gives the consumed specification facts. -/
theorem directSpecPremises_of_analyticPremises
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (hA : PaperFaithful.AnalyticPremises G D) : DirectSpecPremises G D := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hJU, hzero⟩ := hA
  exact ⟨hJU, hzero⟩

omit [Fintype V] in
/-- Gate2's interior-representative premise gives the consumed specification facts. -/
theorem directSpecPremises_of_interiorAnalyticPremises
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (hA : InteriorAnalyticPremises G D) : DirectSpecPremises G D := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hJU, hzero⟩ := hA
  exact ⟨hJU, hzero⟩

variable (hc : G.Cubic)

/-- The consumed parts of the native compactifications of `D` and of its literal source
pullback (the first two of the three conjuncts of
`PaperFaithful.GraphNativeCompactifications`, without stable extraction). -/
@[expose] def SourceCompactifications
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G)) : Prop :=
  ConsumedCompactificationAcceptance D
      (fun _ ↦ V4.potentialProductStructure (Dart E)) (PaperFaithful.decoratedMaslov G hc) ∧
    ConsumedCompactificationAcceptance
      (V2.pullbackGeometry D (some : V2.Label → Option V2.Label))
      (fun _ ↦ V4.potentialProductStructure (Dart E)) (PaperFaithful.pullbackSourceMaslov G hc)

theorem sourceCompactifications_of_graph
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (h : PaperFaithful.GraphNativeCompactifications G hc D) :
    SourceCompactifications G hc D :=
  ⟨consumedCompactificationAcceptance_of_native D _ _ h.1,
    consumedCompactificationAcceptance_of_native _ _ _ h.2.1⟩

variable (q : Dart E → Kˣ)
  (hq : ∀ v : V, letI := Fintype.ofFinite (G.Incident v)
    ∑ d : G.Incident v, (↑(q d.val) : K)⁻¹ = 0)
  (βV : Lift G.vertexBranePair (twistingClass q))
  (βE : Lift (Graph.edgeBranePair E) (twistingClass q))

open PaperFaithful in
include hq in
/-- The count identities on `D` and its source pullback consumed by the direct endpoint:
the source part of `PaperFaithful.nativeCountConclusions_of_gluing`, from the parity of `D`,
the boundary structure at `none` and the gluing of `D` and `S` only. -/
theorem directSourceCountConclusions
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (fG : ∀ X Y, Fintype (D.Generators X Y)) (fR : PositiveRigidFiniteness D)
    (fSource : PositiveRigidFiniteness (V2.pullbackGeometry D
      (some : V2.Label → Option V2.Label)))
    (hpar : CountParity D fR)
    (hJU : V4.BoundaryStructureAt D none (V4.potentialProductStructure (Dart E)))
    (hgD : V2.BubbleInclusiveGluing D (fun _ ↦ V4.potentialProductStructure (Dart E))
      (decoratedMaslov G hc))
    (hgS : V2.BubbleInclusiveGluing (V2.pullbackGeometry D (some : V2.Label → Option V2.Label))
      (fun _ ↦ V4.potentialProductStructure (Dart E)) (pullbackSourceMaslov G hc)) :
    letI := fG
    let S := V2.pullbackGeometry D (some : V2.Label → Option V2.Label)
    letI : ∀ X Y, Fintype (S.Generators X Y) := fun X Y ↦ fG (some X) (some Y)
    WeightedBoundary S fSource (CO.sourceCharacter G q βV βE) ∧
      (∀ X : V2.Label, MixedScalarSquare D fR (completedWeight G q βV βE)
        none (some X) (completedPotential q)) ∧
      V4.MixedPositiveStasheff D fR (completedWeight G q βV βE) none some := by
  let := fG
  let S := V2.pullbackGeometry D (some : V2.Label → Option V2.Label)
  let : ∀ X Y, Fintype (S.Generators X Y) := fun X Y ↦ fG (some X) (some Y)
  let : ∀ X (p : V2.decoratedLabels G X),
      Finite (MaslovTwoEvaluationFiber (V4.potentialProductStructure (Dart E))
        (decoratedMaslov G hc X) p) := decoratedDiscFinite G hc
  let : ∀ X (p : (V2.decoratedLabels G ∘ some) X),
      Finite (MaslovTwoEvaluationFiber (V4.potentialProductStructure (Dart E))
        (pullbackSourceMaslov G hc X) p) := by
    intro X p
    convert sourceDiscFinite G hc X (sourcePointOriginal G X p) using 1; rfl
  have hSp (X : V2.Label) (p : (V2.decoratedLabels G ∘ some) X) :
      ringEndpointPotential (fun _ ↦ V4.potentialProductStructure (Dart E))
        (pullbackSourceMaslov G hc) (sourceWeight G q βV βE) X p = 0 := by
    convert sourceEndpointPotential_zero G hc q hq βV βE X
      (sourcePointOriginal G X p) using 1; rfl
  have hbS : WeightedBoundary S fSource (sourceWeight G q βV βE) :=
    ringWeightedBoundary_of_gluing S fSource
      (fun _ ↦ V4.potentialProductStructure (Dart E)) (pullbackSourceMaslov G hc)
      (sourceWeight G q βV βE) hgS (fun X Y z ↦
        (hSp X ⟨z.val chordStart, z.property.1⟩).trans
          (hSp Y ⟨z.val chordFinish, z.property.2.1⟩).symm)
  refine ⟨hbS, ?_, ?_⟩
  · intro X
    simpa only [decoratedPotential, add_zero] using
      mixedScalarSquare_of_gluing D fR
        (fun _ ↦ V4.potentialProductStructure (Dart E)) (decoratedMaslov G hc)
        (completedWeight G q βV βE) hpar hgD (decoratedPotential q)
        (completedEndpoint_formula G hc q hq βV βE D hJU) none (some X)
  · exact mixedPositiveStasheff_of_gluing D fR
      (fun _ ↦ V4.potentialProductStructure (Dart E)) (decoratedMaslov G hc)
      (completedWeight G q βV βE) none some hgD

open PaperFaithful in
include hq in
/-- The universal-torus ring boundary of `PaperFaithful.nativeCountConclusions_of_gluing`,
from the boundary structure at `none` and the gluing of the universal pullback. -/
theorem directTorusBoundary
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    (fG : ∀ X Y, Fintype (D.Generators X Y))
    (fTorus : PositiveRigidFiniteness (V2.pullbackGeometry D
      (fun _ : Unit ↦ (none : Option V2.Label))))
    (hJU : V4.BoundaryStructureAt D none (V4.potentialProductStructure (Dart E)))
    (hgT : V2.BubbleInclusiveGluing (V2.pullbackGeometry D
      (fun _ : Unit ↦ (none : Option V2.Label)))
      (fun _ ↦ V4.potentialProductStructure (Dart E))
      (fun _ ↦ decoratedMaslov G hc none)) :
    letI := fG
    let T := V2.pullbackGeometry D (fun _ : Unit ↦ (none : Option V2.Label))
    letI : ∀ X Y, Fintype (T.Generators X Y) := fun _ _ ↦ fG none none
    RingWeightedBoundary T fTorus (CO.universalWeight G q βV βE) := by
  let := fG
  let T := V2.pullbackGeometry D (fun _ : Unit ↦ (none : Option V2.Label))
  let : ∀ X Y, Fintype (T.Generators X Y) := fun _ _ ↦ fG none none
  let : ∀ X (p : V2.decoratedLabels G X),
      Finite (MaslovTwoEvaluationFiber (V4.potentialProductStructure (Dart E))
        (decoratedMaslov G hc X) p) := decoratedDiscFinite G hc
  let : ∀ _X : Unit, ∀ p : V2.decoratedLabels G none,
      Finite (MaslovTwoEvaluationFiber (V4.potentialProductStructure (Dart E))
        (decoratedMaslov G hc none) p) := fun _ p ↦ decoratedDiscFinite G hc none p
  let wT := (completedWeight G q βV βE).comp
    (pullbackClassMap (L := V2.decoratedLabels G)
      (fun _ : Unit ↦ (none : Option V2.Label)))
  have hTp (X : Unit) (p : V2.decoratedLabels G none) :
      ringEndpointPotential (fun _ : Unit ↦ V4.potentialProductStructure (Dart E))
        (fun _ ↦ decoratedMaslov G hc none) wT X p = completedPotential q := by
    exact (ringEndpointPotential_pullback
      (fun _ : Option V2.Label ↦ V4.potentialProductStructure (Dart E))
      (decoratedMaslov G hc) (completedWeight G q βV βE)
      (fun _ : Unit ↦ (none : Option V2.Label)) X p).trans
        (completedEndpoint_formula G hc q hq βV βE D hJU none p)
  exact ringWeightedBoundary_of_gluing T fTorus
    (fun _ ↦ V4.potentialProductStructure (Dart E))
    (fun _ ↦ decoratedMaslov G hc none) wT hgT (fun X Y z ↦
      (hTp X ⟨z.val chordStart, z.property.1⟩).trans
        (hTp Y ⟨z.val chordFinish, z.property.2.1⟩).symm)

end Graph

end JainFirst.Unconditional
