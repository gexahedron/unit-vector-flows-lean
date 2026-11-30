module

public import JainFirst.PolygonFredholmCapping
public import JainFirst.PolygonFredholmSlice
import all JainFirst.PolygonFredholmCapping
public import JainFirst.Floer.V4.PinnedRegularity
import all JainFirst.Floer.V4.PinnedRegularity
import all JainFirst.Floer.V4.Regularity
import all JainFirst.Floer.GeometricCounts

/-!
# Pinned capping comparisons and the V4.1 analytic cards

This file applies the linear capping theorem to the identical nonlinear derivatives
used by `AnalyticRealizationPinned`, `IndexGrading` and `Regularity`. The exponent is
four. End weights belong to the prescribed `EndWeightData`, before any configuration
or arity is selected; no alternative completion is substituted.

The hypotheses are deliberately separate:

* `PinnedNormRealization` asserts all the nonlinear and weighted norm conditions of
  `RealizesPinned`, and the actual chord gap estimates. It omits only Fredholmness.
* `PinnedCappingComparison` is the linear excision comparison and the identification
  of the actual derivative, for every positive configuration.
* `PinnedCappingGrading` compares the topological capping expression with the actual
  parity assignment of `D`. `FloerGeometry.degree` has no such law by definition.
* `RegularOrbitSlices` asserts surjectivity, infinitesimal orbit invariance, and an
  isolated nonlinear level in a three-dimensional automorphism slice at isolated orbits.

The conclusions below discharge no existence premise in that list. In particular,
weighted end excision, nonlinear Banach charts, geometric chord grading, compatible
perturbation transversality and local quotient slices remain analytic/topological work.
The dimension-three index is proved by the implicit-function theorem, not assumed in
`RegularOrbitSlices`. The same implications apply to any literal label pullback of D
once those premises are supplied with the literally restricted end weights.
-/

public noncomputable section

open Filter Function Module Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold NNReal Topology

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

namespace JainFirst.Floer.V4

/-- The pinned finite Sobolev exponent satisfies the normed `Lp` exponent bound. -/
instance pinnedExponentFact : Fact (1 ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)

/-- The nonlinear realization and actual pinned norms, with only Fredholmness removed
from `AnalyticRealizationPinned`. Every clause of `RealizesPinned` is retained. -/
def PinnedNormRealization (P : EndWeightData D) (A : AnalyticDataPinned D) : Prop :=
  AdmissibleEndWeights D P ∧
    ∀ (n : ℕ) (X : Fin (n + 2) → O)
      (x : ∀ i : Fin (n + 1), D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last (n + 1)))) (u : D.Configurations X x z),
      RealizesPinned D P (A (n + 1) X x z u) x z u

/-- Capping coordinate data for the actual positive-arity operator family. The
`n + 2` parameters are the positions of all punctures, including the output. -/
abbrev PinnedCappingData (A : AnalyticDataPinned D) :=
  ∀ (n : ℕ) (X : Fin (n + 2) → O)
    (x : ∀ i : Fin (n + 1), D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last (n + 1)))) (u : D.Configurations X x z),
    PolygonFredholm.CappingData (p := 4) (by norm_num) (n + 2)
      (A (n + 1) X x z u).underlying.source (A (n + 1) X x z u).underlying.target

/-- The capping comparison is required on the given actual derivatives. This is the
open linear geometric excision input, not an assertion about freely chosen operators. -/
def PinnedCappingComparison (A : AnalyticDataPinned D) (C : PinnedCappingData D A) : Prop :=
  ∀ (n : ℕ) (X : Fin (n + 2) → O)
    (x : ∀ i : Fin (n + 1), D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last (n + 1)))) (u : D.Configurations X x z),
    (C n X x z u).CompactComparison ∧
      (C n X x z u).RealizesLinearization (A (n + 1) X x z u).underlying.linearization

/-- The Maslov/chord compatibility of the prescribed grading. This condition contains
the boundary and cap indices, and contains no index of the polygon linearization. -/
def PinnedCappingGrading (A : AnalyticDataPinned D) (C : PinnedCappingData D A) : Prop :=
  ∀ (n : ℕ) (X : Fin (n + 2) → O)
    (x : ∀ i : Fin (n + 1), D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last (n + 1)))) (u : D.Configurations X x z),
    ((C n X x z u).viterboIndex : ZMod 2) =
      (∑ j, D.degree (X j.castSucc) (X j.succ) (x j)) -
        D.degree (X 0) (X (Fin.last (n + 1))) z

/-- Chordwise cap indices give the capping grading when the closed boundary loop has
even Maslov index. The output cap uses the dual convention, with the rank shift.
End-index additivity, these cap normalizations and evenness remain explicit inputs. -/
theorem pinnedCappingGrading_of_chord_caps (A : AnalyticDataPinned D)
    (C : PinnedCappingData D A)
    (inputIndex outputIndex : ∀ X Y, D.Generators X Y → ℤ)
    (hinput : ∀ X Y g, (inputIndex X Y g : ZMod 2) = D.degree X Y g)
    (houtput : ∀ n X x z u,
      (outputIndex (X 0) (X (Fin.last (n + 1))) z : ZMod 2) =
        D.degree (X 0) (X (Fin.last (n + 1))) z + (C n X x z u).rank)
    (hcap : ∀ n X x z u, (C n X x z u).capOperator.index =
      outputIndex (X 0) (X (Fin.last (n + 1))) z +
        ∑ j, inputIndex (X j.castSucc) (X j.succ) (x j))
    (hmaslov : ∀ n X x z u, ((C n X x z u).boundaryLoop.maslovIndex : ZMod 2) = 0) :
    PinnedCappingGrading D A C := by
  intro n X x z u
  simp only [PolygonFredholm.CappingData.viterboIndex, hcap n X x z u,
    Int.cast_sub, Int.cast_add, Int.cast_sum, Int.cast_natCast, hmaslov n X x z u,
    houtput n X x z u, add_zero]
  simp_rw [hinput]
  simp only [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
  ring_nf
  simp only [show (2 : ZMod 2) = 0 from by decide, mul_zero, zero_add]

/-- The actual derivative is Fredholm with the parametrized integer polygon index.
This implication uses linear capping; nonlinear realization is a separate premise. -/
theorem pinned_linearization_isFredholm_index (A : AnalyticDataPinned D)
    (C : PinnedCappingData D A) (hC : PinnedCappingComparison D A C)
    (n : ℕ) (X : Fin (n + 2) → O)
    (x : ∀ i : Fin (n + 1), D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last (n + 1)))) (u : D.Configurations X x z) :
    (A (n + 1) X x z u).underlying.linearization.IsFredholm ∧
      (A (n + 1) X x z u).underlying.linearization.index =
        (C n X x z u).viterboIndex + (n + 2 : ℕ) := by
  exact (C n X x z u).isFredholm_index _ (hC n X x z u).1 (hC n X x z u).2

/-- Linear capping supplies the Fredholm clause missing from the pinned nonlinear
norm realization, on exactly the same operators and completions. -/
theorem analyticRealizationPinned_of_capping (P : EndWeightData D)
    (A : AnalyticDataPinned D) (C : PinnedCappingData D A)
    (hnonlinear : PinnedNormRealization D P A) (hC : PinnedCappingComparison D A C) :
    AnalyticRealizationPinned D P A := by
  refine ⟨hnonlinear.1, fun n X x z u ↦ ?_⟩
  exact ⟨hnonlinear.2 n X x z u,
    (pinned_linearization_isFredholm_index D A C hC n X x z u).1⟩

/-- Maslov/chord compatibility and the integer capping theorem imply the frozen V4
index grading law, with the quotient correction of three and the prescribed arity term. -/
theorem indexGrading_of_capping (A : AnalyticDataPinned D) (C : PinnedCappingData D A)
    (hC : PinnedCappingComparison D A C) (hgrading : PinnedCappingGrading D A C) :
    IndexGrading D (AnalyticDataPinned.toAnalyticData D A) := by
  intro n X x z u
  change (((A (n + 1) X x z u).underlying.linearization.index - 3 : ℤ) : ZMod 2) = _
  rw [(pinned_linearization_isFredholm_index D A C hC n X x z u).2]
  push_cast
  rw [hgrading n X x z u]
  simp only [sub_eq_add_neg, ZMod.neg_eq_self_mod_two,
    show (2 : ZMod 2) = 0 from by decide, show (3 : ZMod 2) = 1 from by decide]
  ring

variable {D} {n : ℕ} {X : Fin (n + 1) → O}

/-- Coordinate data for a linear complement to a three-dimensional automorphism orbit.
No invariance, slice-isolation, transversality or index assertion is a field. -/
structure OperatorOrbitSlice (A : BanachOperatorChart D X) where
  /-- The Banach model for the slice. -/
  source : Type
  /-- The slice norm. -/
  [sourceNorm : NormedAddCommGroup source]
  /-- Real scalars on the slice. -/
  [sourceSpace : NormedSpace ℝ source]
  /-- Completeness of the slice model. -/
  [sourceComplete : CompleteSpace source]
  /-- Coordinates separating slice and infinitesimal automorphism directions. -/
  coordinates : A.source ≃L[ℝ] (source × (Fin 3 → ℝ))

attribute [instance] OperatorOrbitSlice.sourceNorm OperatorOrbitSlice.sourceSpace
  OperatorOrbitSlice.sourceComplete

variable {A : BanachOperatorChart D X}

/-- The actual nonlinear section restricted to the proposed slice. -/
def OperatorOrbitSlice.nonlinear (S : OperatorOrbitSlice A) (s : S.source) : A.target :=
  A.chart.nonlinear (S.coordinates.symm (s, 0))

/-- The derivative restricted to the proposed slice directions. -/
def OperatorOrbitSlice.linearization (S : OperatorOrbitSlice A) :
    S.source →L[ℝ] A.target :=
  (A.linearization.comp S.coordinates.symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.inl ℝ S.source (Fin 3 → ℝ))

/-- Infinitesimal invariance in the proposed three automorphism directions. -/
def OperatorOrbitSlice.OrbitDirectionsKilled (S : OperatorOrbitSlice A) : Prop :=
  (A.linearization.comp S.coordinates.symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.inr ℝ S.source (Fin 3 → ℝ)) = 0

/-- The nonlinear level through the configuration is isolated in the actual slice. -/
def OperatorOrbitSlice.IsolatedLevel (S : OperatorOrbitSlice A) : Prop :=
  ∃ U ∈ 𝓝 (0 : S.source), ∀ s ∈ U, S.nonlinear s = S.nonlinear 0 → s = 0

private theorem OperatorOrbitSlice.split_linearization (S : OperatorOrbitSlice A)
    (hS : S.OrbitDirectionsKilled) :
    A.linearization = (S.linearization.coprod (0 : (Fin 3 → ℝ) →L[ℝ] A.target)).comp
      S.coordinates.toContinuousLinearMap := by
  have hsplit : A.linearization.comp S.coordinates.symm.toContinuousLinearMap =
      S.linearization.coprod (0 : (Fin 3 → ℝ) →L[ℝ] A.target) := by
    conv_lhs => rw [← ContinuousLinearMap.coprod_comp_inl_inr
      (A.linearization.comp S.coordinates.symm.toContinuousLinearMap)]
    rw [show (A.linearization.comp S.coordinates.symm.toContinuousLinearMap).comp
      (ContinuousLinearMap.inr ℝ S.source (Fin 3 → ℝ)) = 0 from hS]
    rfl
  rw [← hsplit]
  ext b
  simp

/-- Restricting the actual `C¹` section gives its strict derivative in the slice.
This uses the full original V4 realization, without assuming a separate smooth slice map. -/
theorem OperatorOrbitSlice.hasStrictFDerivAt
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    (S : OperatorOrbitSlice A) (u : D.Configurations X x z)
    (hreal : OperatorChart.Realizes D A.chart u) :
    HasStrictFDerivAt S.nonlinear S.linearization 0 := by
  obtain ⟨U, hU, h0, -, -, hC1, -⟩ := hreal
  let J := S.coordinates.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ S.source (Fin 3 → ℝ))
  have hf : HasStrictFDerivAt A.chart.nonlinear A.linearization (J 0) := by
    simpa using (hC1.contDiffAt (hU.mem_nhds h0)).hasStrictFDerivAt_fderiv (by norm_num)
  rw [OperatorOrbitSlice.linearization, ContinuousLinearMap.comp_assoc]
  change HasStrictFDerivAt (A.chart.nonlinear ∘ J) (A.linearization.comp J) 0
  exact hf.comp 0 J.hasStrictFDerivAt

/-- A regular isolated orbit with this actual local slice has parametrized index three.
No integer-index premise occurs in the slice assumptions. -/
theorem OperatorOrbitSlice.index_eq_three
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    (S : OperatorOrbitSlice A) (u : D.Configurations X x z)
    (hreal : OperatorChart.Realizes D A.chart u) (hFred : A.linearization.IsFredholm)
    (honto : Surjective A.linearization) (horbit : S.OrbitDirectionsKilled)
    (hisolated : S.IsolatedLevel) : A.linearization.index = 3 := by
  exact PolygonFredholm.index_eq_three_of_isolated_slice A.linearization S.linearization
    S.coordinates S.nonlinear (S.split_linearization horbit) hFred honto
    (S.hasStrictFDerivAt u hreal) hisolated

variable (D)

/-- Proposed local slice coordinates for every positive configuration of the common datum. -/
abbrev PinnedOrbitSliceData (A : AnalyticDataPinned D) :=
  ∀ (n : ℕ) (X : Fin (n + 2) → O)
    (x : ∀ i : Fin (n + 1), D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last (n + 1)))) (u : D.Configurations X x z),
    OperatorOrbitSlice (A (n + 1) X x z u).underlying

/-- The geometric slice and transversality obligations at isolated quotient points.
The derivative index and the dimension of its kernel are not premises. -/
def RegularOrbitSlices (A : AnalyticDataPinned D) (S : PinnedOrbitSliceData D A) : Prop :=
  ∀ (n : ℕ) (X : Fin (n + 2) → O)
    (x : ∀ i : Fin (n + 1), D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last (n + 1)))) (q : D.Moduli X x z),
    IsOpen ({q} : Set (D.Moduli X x z)) →
    ∀ u : D.Configurations X x z, Quotient.mk _ u = q →
      Surjective (A (n + 1) X x z u).underlying.linearization ∧
        (S n X x z u).OrbitDirectionsKilled ∧ (S n X x z u).IsolatedLevel

/-- Capping, the pinned nonlinear realization, and regular local orbit slices imply
the frozen V4 regularity card. The index-three clause is derived by the slice theorem. -/
theorem regularity_of_pinned_capping (P : EndWeightData D) (A : AnalyticDataPinned D)
    (C : PinnedCappingData D A) (S : PinnedOrbitSliceData D A)
    (hnonlinear : PinnedNormRealization D P A) (hC : PinnedCappingComparison D A C)
    (hS : RegularOrbitSlices D A S) :
    Regularity D (AnalyticDataPinned.toAnalyticData D A) := by
  intro n X x z q hq u hu
  obtain ⟨honto, horbit, hisolated⟩ := hS n X x z q hq u hu
  have hreal := (hnonlinear.2 n X x z u).1
  have hFred := (pinned_linearization_isFredholm_index D A C hC n X x z u).1
  exact ⟨hreal, hFred, honto,
    (S n X x z u).index_eq_three u hreal hFred honto horbit hisolated⟩

/-- Simultaneous conditional discharge of the three V4.1 analytic cards for one and
the same pinned family. All four remaining geometric premises are explicit. -/
theorem analytic_cards_of_pinned_capping (P : EndWeightData D) (A : AnalyticDataPinned D)
    (C : PinnedCappingData D A) (S : PinnedOrbitSliceData D A)
    (hnonlinear : PinnedNormRealization D P A) (hC : PinnedCappingComparison D A C)
    (hgrading : PinnedCappingGrading D A C) (hS : RegularOrbitSlices D A S) :
    AnalyticRealizationPinned D P A ∧
      IndexGrading D (AnalyticDataPinned.toAnalyticData D A) ∧
      Regularity D (AnalyticDataPinned.toAnalyticData D A) := by
  exact ⟨analyticRealizationPinned_of_capping D P A C hnonlinear hC,
    indexGrading_of_capping D A C hC hgrading,
    regularity_of_pinned_capping D P A C S hnonlinear hC hS⟩

end JainFirst.Floer.V4
