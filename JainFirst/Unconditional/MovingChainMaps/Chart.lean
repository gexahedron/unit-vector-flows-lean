module

public import JainFirst.Unconditional.ContinuationIndexOneTopology.Openness
public import JainFirst.Unconditional.MovingTotalHomotopy.Near
public import JainFirst.Unconditional.ContinuationLocalFullness.NativeTopology
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Fredholm.SmallPerturbation
import TauCeti.Analysis.Normed.Operator.Surjective

/-! Keep the very same geometric chart for all nearby fixed continuation solutions. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.MovingChainMaps

open Floer Analysis NativeInterface.V2 Unconditional.ContinuationData
  Pairwise.NativeSelectedContinuationRegularity ContinuationLocalFullness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Λ" => HilbertParameters
local notation "Square" => (ChordInterval × ChordInterval)

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O K : Set M}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)} {a : Λ}


theorem in_same_chart
    (C : RetainedNativeChart (Z := Z) family δ lower upper lowerBrane upperBrane input output)
    (m : NativeFibre family a lower upper input output)
    (x : StripW1p δ C.planes 4) (hxD : (x,a) ∈ C.stateDomain) (hxCore : x ∈ C.tube.core)
    (hMap : C.tube.map x = m.val) (hZero : C.sectionMap (x,a) = 0)
    (hFred : (fderiv ℝ (fun y ↦ C.sectionMap (y,a)) x).IsFredholm)
    (hOnto : Surjective (fderiv ℝ (fun y ↦ C.sectionMap (y,a)) x))
    (hIndex : (fderiv ℝ (fun y ↦ C.sectionMap (y,a)) x).index = 1) :
    ∀ᶠ n in 𝓝 m, ∃ y : StripW1p δ C.planes 4,
      (y,a) ∈ C.stateDomain ∧ y ∈ C.tube.core ∧ C.tube.map y = n.val ∧ C.sectionMap (y,a) = 0 ∧
      (fderiv ℝ (fun z ↦ C.sectionMap (z,a)) y).IsFredholm ∧
      Surjective (fderiv ℝ (fun z ↦ C.sectionMap (z,a)) y) ∧
      (fderiv ℝ (fun z ↦ C.sectionMap (z,a)) y).index = 1 := by
  classical
  let W := StripW1p δ C.planes 4
  let : CompleteSpace W := Submodule.topologicalClosure.completeSpace _
  let f : W → StripLp (E := E) 4 := fun y ↦ C.sectionMap (y, a)
  let L : W →L[ℝ] StripLp (E := E) 4 := fderiv ℝ f x
  have hxRegion : x ∈ C.tube.region := C.tube.core_subset_region hxCore
  have hf : ContDiffOn ℝ ∞ f C.tube.region :=
    C.section_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun y hy ↦ ⟨hy, mem_univ a⟩)
  have hD : ContinuousAt (fderiv ℝ f) x :=
    (hf.continuousOn_fderiv_of_isOpen C.tube.region_isOpen (by simp)).continuousAt
      (C.tube.region_isOpen.mem_nhds hxRegion)
  have hOntoNear : ∀ᶠ B : W →L[ℝ] StripLp (E := E) 4 in 𝓝 L, Surjective B := by
    obtain ⟨R, hR⟩ := L.exists_nonlinearRightInverse_of_surjective
      (L.range_eq_top_of_surjective hOnto)
    have hρ : 0 < ((R.nnNorm : ℝ)⁻¹) := inv_pos.mpr (by exact_mod_cast hR)
    filter_upwards [ball_mem_nhds L hρ] with B hB
    rw [mem_ball, _root_.dist_eq_norm B L] at hB
    exact ContinuousLinearMap.surjective_of_norm_sub_lt_inv_rightInverse L B R hB
  have hGood : ∀ᶠ y in 𝓝 x,
      (fderiv ℝ f y).IsFredholm ∧
      (fderiv ℝ f y).index = L.index ∧ Surjective (fderiv ℝ f y) := by
    filter_upwards [hD.eventually hFred.eventually_isFredholm_and_index_eq,
      hD.eventually hOntoNear] with y hF hS
    exact ⟨hF.1, hF.2, hS⟩
  have hNhd : {y : W |
      ((fderiv ℝ f y).IsFredholm ∧ (fderiv ℝ f y).index = L.index ∧
        Surjective (fderiv ℝ f y)) ∧ y ∈ C.tube.region} ∈ 𝓝 x :=
    inter_mem hGood (C.tube.region_isOpen.mem_nhds hxRegion)
  obtain ⟨N, hNsub, hNopen, hxN⟩ := _root_.mem_nhds_iff.mp hNhd
  let B := FixedRegionalZeros C a
  let b₀ : B := ⟨⟨x, hZero⟩, hxD⟩
  let physical : B → NativeFibre family a lower upper input output :=
    fun b ↦ (fixedParameterZeroHomeomorph C a b).val
  have hPhysical : IsOpenEmbedding physical :=
    (fixedRegionalNative_isOpen C a).isOpenEmbedding_subtypeVal.comp
      (fixedParameterZeroHomeomorph C a).isOpenEmbedding
  have hPhysical₀ : physical b₀ = m :=
    Subtype.ext ((fixedParameterZeroHomeomorph_readout C a b₀).trans hMap)
  have hBN : {b : B | b.val.val ∈ N} ∈ 𝓝 b₀ :=
    (hNopen.preimage (continuous_subtype_val.comp continuous_subtype_val)).mem_nhds hxN
  have hImage : physical '' {b : B | b.val.val ∈ N} ∈ 𝓝 m := by
    rw [← hPhysical₀]
    exact hPhysical.isOpenMap.image_mem_nhds hBN
  apply mem_of_superset hImage
  rintro n ⟨b, hb, rfl⟩
  have hbGood := hNsub hb
  obtain ⟨v, hv⟩ := (fixedParameterZeroHomeomorph C a b).val.property
  change v.map = C.tube.map b.val.val at hv
  exact ⟨b.val.val,b.property,C.core_of_native b.val.val hbGood.2 a v hv.symm,rfl,
    b.val.property,hbGood.1.1,hbGood.1.2.2,hbGood.1.2.1.trans hIndex⟩

end JainFirst.Unconditional.MovingChainMaps
