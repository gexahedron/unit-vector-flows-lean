module

public import JainFirst.Unconditional.CrossBlock.Compactness.DensityBound
public import JainFirst.Floer.StripDensityBeforeEnergy
public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Finite energy before constructing a native strip on a noncompact target

A smooth compactified map has compact image even when its target is not
compact. On that image the original two-form and the ambient extension of
the actual complex structure are bounded. The physical equation therefore
bounds the original strip density by the squared ambient longitudinal
derivative. Square integrability of that derivative gives finite original
energy without presuming a native `Strip` or its finite-energy field.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Floer.ConfinedMapEnergy

open Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} (A : StripData form)
  (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W)
  (normalize : W → M) {O : Set W} (hO : IsOpen O)
  (hNormalize : ContMDiffOn 𝓘(ℝ, W) I ∞ normalize O)
  (hImage : range i ⊆ O) (hLeft : LeftInverse normalize i)

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

include normalize hO hNormalize hImage hLeft in
/-- Bound the actual geometric density on a specified compact image.
The input is a map satisfying the equation, with no energy assumption. -/
theorem exists_stripDensity_bound_on_compact {K : Set M} (hK : IsCompact K) :
    ∃ B > (0 : ℝ), ∀ (q : C(Square, M)), range q ⊆ K →
      ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap q) closedStrip →
      (∀ z ∈ openStrip,
        mfderiv 𝓘(ℝ, Point) I (stripMap q) z (1, 0) +
          A.complexStructure.tangentEndomorphism (z.2, stripMap q z)
            (stripTimeDerivative A q z) = 0) →
      ∀ z ∈ openStrip, |stripDensity A q z| ≤
        B * ‖fderiv ℝ (i ∘ stripMap q) z (1, 0)‖ ^ 2 := by
  obtain ⟨C, hC, hForm⟩ :=
    JainFirst.Unconditional.CrossBlock.Confined.exists_abs_eval₂_le_ambient_tangent_product_confined
      form i.isSmoothEmbedding.isEmbedding i.isSmoothEmbedding.isImmersion hK
  let J := spatialAmbientStructure i normalize A.complexStructure
  let KJ : Set (ℝ × W) := Icc (0 : ℝ) 1 ×ˢ (i '' K)
  have hKJ : IsCompact KJ := isCompact_Icc.prod (hK.image i.contMDiff.continuous)
  have hKJO : KJ ⊆ univ ×ˢ O := by
    rintro ⟨t, y⟩ ⟨_, x, _, rfl⟩
    exact ⟨mem_univ _, hImage (mem_range_self x)⟩
  obtain ⟨D, hD⟩ := hKJ.exists_bound_of_continuousOn
    ((contDiffOn_spatialAmbientStructure i normalize A.complexStructure hO
      i.contMDiff hNormalize).continuousOn.mono hKJO)
  let D' : ℝ := max 1 D
  have hD' : 0 < D' := one_pos.trans_le (le_max_left _ _)
  refine ⟨C * D', mul_pos hC hD', fun q hqK hq hEq z hz ↦ ?_⟩
  let x := stripMap q z
  let v : TangentSpace I x := mfderiv 𝓘(ℝ, Point) I (stripMap q) z (1, 0)
  let s := fderiv ℝ (i ∘ stripMap q) z (1, 0)
  have hx : x ∈ K := hqK (mem_range_self (stripParameter z.1, chordParameter z.2))
  have hd : MDifferentiableAt 𝓘(ℝ, Point) I (stripMap q) z :=
    ((hq.mono (fun _ hw ↦ Ioo_subset_Icc_self hw)).contMDiffAt
      ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)).mdifferentiableAt (by simp)
  have hi := i.contMDiff.mdifferentiableAt (x := x) (by simp)
  have hchain := mfderiv_comp z hi hd
  rw [mfderiv_eq_fderiv] at hchain
  have hs : s = mfderiv I 𝓘(ℝ, W) i x v :=
    DFunLike.congr_fun hchain (1, 0)
  have hJ : J (z.2, i x) (mfderiv I 𝓘(ℝ, W) i x v) =
      mfderiv I 𝓘(ℝ, W) i x
        (A.complexStructure.tangentEndomorphism (z.2, x) v) :=
    spatialAmbientStructure_apply_inclusion i normalize A.complexStructure hO
      i.contMDiff hNormalize (fun p _ ↦ hImage (mem_range_self p)) hLeft z.2 x v
  have hJBound : ‖J (z.2, i x)‖ ≤ D' :=
    (hD (z.2, i x) ⟨Ioo_subset_Icc_self hz, mem_image_of_mem i hx⟩).trans
      (le_max_right _ _)
  have hJs : ‖J (z.2, i x) s‖ ≤ D' * ‖s‖ :=
    ((J (z.2, i x)).le_opNorm s).trans
      (mul_le_mul_of_nonneg_right hJBound (norm_nonneg _))
  have hBound := hForm x hx v (A.complexStructure.tangentEndomorphism (z.2, x) v)
  simp only [mvfderiv_apply_eq_mfderiv_apply] at hBound
  rw [← hJ, ← hs] at hBound
  rw [stripDensity_eq_tame_square_of_equation A q z (hEq z hz)]
  calc
    _ ≤ C * (‖s‖ * ‖J (z.2, i x) s‖) := hBound
    _ ≤ C * (‖s‖ * (D' * ‖s‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJs (norm_nonneg _)) hC.le
    _ = (C * D') * ‖s‖ ^ 2 := by ring

include normalize hO hNormalize hImage hLeft in
/-- A compactified solution with square-integrable actual ambient
longitudinal derivative has finite original geometric energy. Neither
the target nor its entire ambient image is required to be compact. -/
theorem stripFiniteEnergy_of_longitudinal_memLp
    (q : C(Square, M))
    (hq : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap q) closedStrip)
    (hEq : ∀ z ∈ openStrip,
      mfderiv 𝓘(ℝ, Point) I (stripMap q) z (1, 0) +
        A.complexStructure.tangentEndomorphism (z.2, stripMap q z)
          (stripTimeDerivative A q z) = 0)
    (hds : MemLp (fun z ↦ fderiv ℝ (i ∘ stripMap q) z (1, 0)) 2
      (volume.restrict openStrip)) :
    IntegrableOn (stripDensity A q) openStrip := by
  obtain ⟨B, _, hB⟩ := exists_stripDensity_bound_on_compact A i normalize hO hNormalize
    hImage hLeft (isCompact_range q.continuous)
  have hm := (stripDensity_continuousOn_of_equation A q hq hEq).aestronglyMeasurable
    (μ := volume) (isOpen_Ioo.preimage continuous_snd).measurableSet
  apply ((hds.integrable_norm_pow (by decide)).const_mul B).mono' hm
  filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
  simpa only [Real.norm_eq_abs] using hB q Subset.rfl hq hEq z hz

end JainFirst.Floer.ConfinedMapEnergy
