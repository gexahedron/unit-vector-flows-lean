module

public import JainFirst.Pairwise.CobordismFixedBoundaryFiniteJointCommonFamily
public import JainFirst.Pairwise.CobordismFixedBoundaryFiniteJointCountableCharts
public import JainFirst.Pairwise.CobordismFixedBoundaryFiniteJointZeroChart
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import all JainFirst.NativeInterface.V2.StripSpaces

/-!
# One small regular parameter for finitely many original weighted zero charts

The genuinely shared compatible family is fixed first. The countable
chart exceptional sets at the different centres therefore lie in one
and the same finite real parameter space. Their finite union is null.
The original weighted zero chart at each centre retains its original
state index and its own augmented index; at a common good parameter,
every actual zero in these chart neighborhoods has onto state
linearization. No existence of a zero at the good parameter is used.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory MeasureTheory.Measure Metric Set TauCeti
  TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 120000

local instance finiteJointCommonRegularSelectionFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ κ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  [Fintype κ]
  {centres : κ → CobordismFixedBoundaryFiniteJointNativeCentre A i j₀ j₁ L₀ L₁}
  {hform : form.IsNondegenerate} {O : Set (ℝ × M)}
  {spans : ∀ k, CobordismFixedBoundaryFiniteJointLocalSpan (centres k) hform O}
  {margin : ℝ}
  (D : CobordismFixedBoundaryFiniteJointCommonFamily centres spans margin)

namespace CobordismFixedBoundaryFiniteJointCommonFamily

/-- Only the weighted state factor varies between centres; the
parameter factor is literally shared. -/
abbrev weightedDomainAt (k : κ) : Type :=
  StripW1p (centres k).weight (centres k).planes 4 × (Fin D.size → ℝ)

/-- The union is taken in one shared parameter space, over the whole
joint-regular zero subset in each original section. -/
@[expose] def commonJointRegularExceptionalParameters : Set (Fin D.size → ℝ) :=
  ⋃ k, (D.atCentre k).joint.jointRegularExceptionalParameters

/-- One Haar-null exceptional set suffices for all the original charts
of this fixed finite family; it is a finite union of the exact
countable-chart exceptional sets. -/
theorem measure_commonJointRegularExceptionalParameters_eq_zero
    (μ : Measure (Fin D.size → ℝ)) [IsAddHaarMeasure μ] :
    μ D.commonJointRegularExceptionalParameters = 0 := by
  change μ (⋃ k, (D.atCentre k).joint.jointRegularExceptionalParameters) = 0
  refine measure_iUnion_null_iff.2 fun k ↦ ?_
  obtain ⟨_,_,_,_,hμ,_⟩ :=
    (D.atCentre k).joint.exists_countable_actual_jointRegularZeroExceptionalCover μ
  exact hμ

/-- An allowed common value is regular at every actual zero in the
joint-regular subset of every one of the original equations. -/
theorem actualStateDerivative_surjective_of_notMem_commonExceptional
    {a : Fin D.size → ℝ} (ha : a ∉ D.commonJointRegularExceptionalParameters)
    (k : κ) {b : StripW1p (centres k).weight (centres k).planes 4}
    (hb : (b,a) ∈ (D.atCentre k).joint.jointRegularZeroSet) :
    Surjective ((D.atCentre k).joint.actualStateDerivative (b,a)) := by
  by_contra hbad
  apply ha
  exact mem_iUnion.2 ⟨k,b,hb,hbad⟩

/-- Every nonempty open parameter set contains a common value outside
the one exceptional set. This does not assert the existence of a zero
over the value. -/
theorem exists_commonParameter_notMem_exceptional_of_isOpen
    (μ : Measure (Fin D.size → ℝ)) [IsAddHaarMeasure μ]
    {U : Set (Fin D.size → ℝ)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ a ∈ U, a ∉ D.commonJointRegularExceptionalParameters := by
  have hNull := D.measure_commonJointRegularExceptionalParameters_eq_zero μ
  have hAE : ∀ᵐ a ∂μ, a ∉ D.commonJointRegularExceptionalParameters := by
    apply ae_iff.2
    simpa only [not_not, ofPred_mem_eq] using hNull
  exact (Measure.dense_of_ae hAE).inter_open_nonempty U hU hne

include D in
private theorem fixedBoundary_finiteJoint_originalStateFredholm_of_commonAt (k : κ) :
    (centres k).data.linearization.IsFredholm := by
  let C := D.atCentre k
  let J := C.joint
  have hz : (0 : D.weightedDomainAt k) ∈ J.jointRegularRegion := by
    refine ⟨J.zero_mem_jointRegion, ?_⟩
    rw [J.actualJointDerivative_zero]
    exact ⟨C.augmented_fredholm,C.augmented_onto⟩
  have hF := J.actualStateDerivative_isFredholm_of_mem_jointRegularRegion 0 hz
  rwa [J.actualStateDerivative_zero] at hF

/-- The selected original local zero chart, with its exact original
state index and augmented index throughout the chart neighborhood. -/
structure IndexedCentreNeighborhood (k : κ) where
  ambient : Set (D.weightedDomainAt k)
  chart : CobordismFixedBoundaryFiniteJointZeroChart (D.atCentre k).joint.sectionMap
    ((centres k).data.linearization.coprod (D.atCentre k).parameterDerivative) ambient
    (D.atCentre k).joint.sectionMap_zero
  subset_jointRegular : chart.neighborhood ⊆ (D.atCentre k).joint.jointRegularRegion
  kernel_dimension :
    (Module.finrank ℝ ((centres k).data.linearization.coprod (D.atCentre k).parameterDerivative).ker :
      ℤ) = (centres k).data.linearization.index + (D.size : ℤ)
  regular_and_indices : ∀ q ∈ chart.neighborhood,
    ((D.atCentre k).joint.actualJointDerivative q).IsFredholm ∧
    Surjective ((D.atCentre k).joint.actualJointDerivative q) ∧
    ((D.atCentre k).joint.actualJointDerivative q).index =
      (centres k).data.linearization.index + (D.size : ℤ) ∧
    ((D.atCentre k).joint.actualStateDerivative q).IsFredholm ∧
    ((D.atCentre k).joint.actualStateDerivative q).index = (centres k).data.linearization.index

/-- Obtain the actual index-preserving local chart without a new
Fredholm assumption, from the common family and its actual augmented
operator. -/
theorem exists_indexedCentreNeighborhood (k : κ) :
    Nonempty (D.IndexedCentreNeighborhood k) := by
  let C := D.atCentre k
  let J := C.joint
  obtain ⟨V,_,_,hV,hReg,_,hDim,⟨Z⟩⟩ := J.exists_actual_regularZeroChart
    (D.fixedBoundary_finiteJoint_originalStateFredholm_of_commonAt k) C.augmented_onto
  exact ⟨{ ambient := V
           chart := Z
           subset_jointRegular := fun q hq ↦
             ⟨hV (Z.neighborhood_subset hq),(hReg q (Z.neighborhood_subset hq)).1,
               (hReg q (Z.neighborhood_subset hq)).2.1⟩
           kernel_dimension := hDim
           regular_and_indices := fun q hq ↦ hReg q (Z.neighborhood_subset hq) }⟩

/-- A choice of the actual index-preserving charts is made independently
of measure and parameter radius. The arbitrarily small parameters use
one common, measure-independent exceptional set. -/
structure CommonRegularSelection where
  charts : ∀ k, D.IndexedCentreNeighborhood k
  exceptional_null : ∀ (μ : Measure (Fin D.size → ℝ)) [IsAddHaarMeasure μ],
    μ D.commonJointRegularExceptionalParameters = 0
  arbitrarily_small : ∀ (ε : ℝ), 0 < ε →
    ∃ a : Fin D.size → ℝ, ‖a‖ < ε ∧ a ∉ D.commonJointRegularExceptionalParameters ∧
      ∀ (k : κ) (b : StripW1p (centres k).weight (centres k).planes 4),
        (b,a) ∈ (charts k).chart.neighborhood → (D.atCentre k).joint.sectionMap (b,a) = 0 →
          Surjective ((D.atCentre k).joint.actualStateDerivative (b,a)) ∧
          ((D.atCentre k).joint.actualStateDerivative (b,a)).IsFredholm ∧
          ((D.atCentre k).joint.actualStateDerivative (b,a)).index =
            (centres k).data.linearization.index

/-- Select the original neighborhoods and then arbitrarily small common
regular parameters of the already chosen physical family. -/
theorem exists_commonRegularSelection : Nonempty D.CommonRegularSelection := by
  let C (k : κ) : D.IndexedCentreNeighborhood k := Classical.choice (D.exists_indexedCentreNeighborhood k)
  refine ⟨{ charts := C, exceptional_null := fun μ _ ↦
    D.measure_commonJointRegularExceptionalParameters_eq_zero μ, arbitrarily_small := ?_ }⟩
  intro ε hε
  obtain ⟨a,ha,haGood⟩ :=
    D.exists_commonParameter_notMem_exceptional_of_isOpen (volume : Measure (Fin D.size → ℝ))
      (U := ball 0 ε) isOpen_ball ⟨0,mem_ball_self hε⟩
  refine ⟨a,mem_ball_zero_iff.1 ha,haGood,fun k b hb hz ↦ ?_⟩
  have hW := (C k).regular_and_indices (b,a) hb
  exact ⟨D.actualStateDerivative_surjective_of_notMem_commonExceptional haGood k
    ⟨(C k).subset_jointRegular hb,hz⟩,hW.2.2.2.1,hW.2.2.2.2⟩

end CobordismFixedBoundaryFiniteJointCommonFamily

/-- In a supplied finite collection of original zero-H centres with
visits in the same allowed open region, choose one compatible
perturbation family and retain that identical family in all the
weighted charts and in the common regular-parameter conclusion. -/
theorem exists_cobordismFixedBoundary_finiteJoint_commonRegularParameters_atVisits
    [I.Boundaryless]
    (centres : κ → CobordismFixedBoundaryFiniteJointNativeCentre A i j₀ j₁ L₀ L₁)
    (hform : form.IsNondegenerate) (hO : IsOpen O)
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hNonstationary : ∀ k, (centres k).strip.Nonstationary)
    (hFred : ∀ k, (centres k).data.linearization.IsFredholm)
    (hEnd : ∀ k out t, (centres k).endGraphPoint out t ∉ O)
    (hHit : ∀ k, ∃ z ∈ openStrip, (z.2, stripMap (centres k).strip.map z) ∈ O)
    {margin : ℝ} (hMargin : 0 < margin) :
    ∃ (spans : ∀ k, CobordismFixedBoundaryFiniteJointLocalSpan (centres k) hform O)
      (D : CobordismFixedBoundaryFiniteJointCommonFamily centres spans margin),
      Nonempty D.CommonRegularSelection := by
  obtain ⟨spans,⟨D⟩⟩ := exists_cobordismFixedBoundary_finiteJoint_commonFamily_atVisits centres
    hform hO hZero hNonstationary hFred hEnd hHit hMargin
  exact ⟨spans,D,D.exists_commonRegularSelection⟩

end JainFirst.Pairwise
