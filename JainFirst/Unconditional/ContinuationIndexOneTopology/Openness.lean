module

public import JainFirst.Unconditional.ContinuationLocalFullness.Curve
public import JainFirst.Unconditional.ContinuationLocalFullness.NativeTopology
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Fredholm.SmallPerturbation
import TauCeti.Analysis.Normed.Operator.Surjective

/-!
# The original retained index-one continuation fibre is locally real

The index predicate here is the existing `HasRetainedIndexOneMap`, with its
original chart, actual represented state derivative, and comparison to that
same chart's centre derivative. It is not an arbitrary supplied integer
function. A regular derivative stays onto and Fredholm with the same index
in an open state neighbourhood. The original fixed-parameter zero
homeomorphism transfers this neighbourhood to the actual physical-map
carrier. Thus the original index-one subspace is open, and the already
constructed real coordinate restricts to that exact subspace.

No continuation datum, weight, brane, full chord, chart or native map is
reselected. This file constructs no boundary collar or extracted limit.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationIndexOneTopology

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

/-- The actual retained index-one predicate is open in the full native
fibre. The witness at every nearby point is the very same original chart. -/
theorem isOpen_hasRetainedIndexOneMap :
    IsOpen {m : NativeFibre family a lower upper input output |
      HasRetainedIndexOneMap (Z := Z) family δ lower upper lowerBrane upperBrane
        input output a m} := by
  classical
  apply isOpen_iff_mem_nhds.2
  intro m hm
  obtain ⟨C, x, hxD, hxCore, hMap, hZero, hFred, hCentre, hOnto, hIndex⟩ := hm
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
  refine ⟨C, b.val.val, b.property,
    C.core_of_native b.val.val hbGood.2 a v hv.symm, rfl,
    b.val.property, hbGood.1.1, ?_, hbGood.1.2.2, ?_⟩
  · exact hbGood.1.2.1.trans hCentre
  · exact hbGood.1.2.1.trans hIndex

/-- Every point of the complete original retained index-one subspace has
an open real coordinate in that same subspace. This supplies the interior
chart input of `FaceCollars.exists_compactification`. -/
theorem indexOneFibre_locallyReal
    (q : IndexOneFibre (Z := Z) family δ lower upper lowerBrane upperBrane input output a) :
    ∃ U : Set (IndexOneFibre (Z := Z) family δ lower upper lowerBrane upperBrane
        input output a), IsOpen U ∧ q ∈ U ∧ ∃ φ : U → ℝ, IsOpenEmbedding φ := by
  let Y := IndexOneFibre (Z := Z) family δ lower upper lowerBrane upperBrane input output a
  have hYemb : IsOpenEmbedding
      (Subtype.val : Y → NativeFibre family a lower upper input output) :=
    isOpen_hasRetainedIndexOneMap.isOpenEmbedding_subtypeVal
  obtain ⟨e, he, _⟩ := exists_realCoordinate_of_retainedIndexOne q.val q.property
  let U : Set Y := Subtype.val ⁻¹' e.source
  have hU : IsOpen U := e.open_source.preimage continuous_subtype_val
  have hqU : q ∈ U := he
  let i (x : U) : e.source := ⟨x.val.val, x.property⟩
  have hi : IsOpenEmbedding i :=
    IsOpenEmbedding.of_comp i e.open_source.isOpenEmbedding_subtypeVal
      (hYemb.comp hU.isOpenEmbedding_subtypeVal)
  exact ⟨U, hU, hqU, e.source.domRestrict e ∘ i, e.isOpenEmbedding_restrict.comp hi⟩

/-- The original index-one fibre is second countable as a subspace of the
space of continuous maps of the full compactified square. -/
theorem indexOneFibre_secondCountable [SecondCountableTopology M] :
    SecondCountableTopology
      (IndexOneFibre (Z := Z) family δ lower upper lowerBrane upperBrane input output a) := by
  let : LocallyCompactSpace ChordInterval := isClosed_Icc.locallyCompactSpace
  let : SecondCountableTopology C(Square, M) := ContinuousMap.instSecondCountableTopology
  infer_instance

end JainFirst.Unconditional.ContinuationIndexOneTopology
