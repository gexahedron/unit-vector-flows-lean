module

public import JainFirst.NativePairedCompletedZeroRegularity
public import JainFirst.Native.StripAnalysis.SquareIntegrable
public import JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Reference-subtracted velocity of the original completed reader

The known reference velocity is subtracted before estimating the actual
smooth finite readout. Its bounded background derivative therefore multiplies
the displacement, with no positive constant to integrate on the infinite
strip. The same positive-weight W¹,⁴ state supplies unweighted L² values and
longitudinal derivatives after regularity has been proved.

These generic helpers retain the original reader, weight and planes. They
add no energy premise or smaller-radius condition on an unknown zero.
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.NativePairedCompletedZero

open Floer Floer.V4 NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "ds" => ((1, 0) : Point)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

section RelativeComposition

variable {Z E W : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The exact derivative identity subtracts the centre horizontal term.
No estimate on the background derivative has yet been used. -/
theorem reference_subtracted_fderiv_apply
    (Λ : Z × E → W) (hΛ : ContDiff ℝ 1 Λ)
    (χ : Point → Z) (ξ : Point → E) {z a : Point}
    (hχ : DifferentiableAt ℝ χ z) (hξ : DifferentiableAt ℝ ξ z) :
    fderiv ℝ (fun w ↦ Λ (χ w, ξ w)) z a =
      fderiv ℝ (fun w ↦ Λ (χ w, 0)) z a +
        (fderiv ℝ Λ (χ z, ξ z) - fderiv ℝ Λ (χ z, 0))
          (fderiv ℝ χ z a, 0) +
        fderiv ℝ Λ (χ z, ξ z) (0, fderiv ℝ ξ z a) := by
  have hactual := ((hΛ.differentiable one_ne_zero (χ z, ξ z)).hasFDerivAt.comp z
    (hχ.hasFDerivAt.prodMk hξ.hasFDerivAt)).fderiv
  have hcentre := ((hΛ.differentiable one_ne_zero (χ z, (0 : E))).hasFDerivAt.comp z
    (hχ.hasFDerivAt.prodMk (hasFDerivAt_const (0 : E) z))).fderiv
  change fderiv ℝ (fun w ↦ Λ (χ w, ξ w)) z = _ at hactual
  change fderiv ℝ (fun w ↦ Λ (χ w, (0 : E))) z = _ at hcentre
  rw [hactual, hcentre]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, sub_apply]
  have hsplit : (fderiv ℝ χ z a, fderiv ℝ ξ z a) =
      (fderiv ℝ χ z a, (0 : E)) + (0, fderiv ℝ ξ z a) := by simp
  rw [hsplit, map_add]
  abel

/-- A compact feature range and a fixed finite fibre ball bound the actual
readout differential and its difference from the centre differential. -/
theorem exists_readout_differential_bounds
    (Λ : Z × E → W) (hΛ : ContDiff ℝ ∞ Λ)
    {K : Set Z} (hK : IsCompact K) {r : ℝ} (hr : 0 ≤ r) :
    ∃ C ≥ (0 : ℝ), ∀ z ∈ K, ∀ x ∈ closedBall (0 : E) r,
      ‖fderiv ℝ Λ (z, x)‖ ≤ C ∧
      ‖fderiv ℝ Λ (z, x) - fderiv ℝ Λ (z, 0)‖ ≤ C * ‖x‖ := by
  let D := fderiv ℝ Λ
  have hD : ContDiff ℝ ∞ D := contDiffOn_univ.mp
    (hΛ.contDiffOn.fderiv_of_isOpen isOpen_univ (by simp))
  let L := K ×ˢ closedBall (0 : E) r
  have hL : IsCompact L := hK.prod (isCompact_closedBall _ _)
  obtain ⟨M₁, hM₁⟩ := hL.exists_bound_of_continuousOn
    (hΛ.continuous_fderiv (by simp)).continuousOn
  obtain ⟨M₂, hM₂⟩ := hL.exists_bound_of_continuousOn
    (hD.continuous_fderiv (by simp)).continuousOn
  let C := max 0 (max M₁ M₂)
  have hC : 0 ≤ C := le_max_left _ _
  have h₁ (p : Z × E) (hp : p ∈ L) : ‖D p‖ ≤ C :=
    (hM₁ p hp).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h₂ (p : Z × E) (hp : p ∈ L) : ‖fderiv ℝ D p‖ ≤ C :=
    (hM₂ p hp).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, hC, fun z hz x hx ↦ ⟨h₁ (z, x) ⟨hz, hx⟩, ?_⟩⟩
  let f : E → ((Z × E) →L[ℝ] W) := fun y ↦ D (z, y)
  have hf (y : E) : DifferentiableAt ℝ f y :=
    (hD.differentiable (by simp) (z, y)).comp y
      ((differentiableAt_const (c := z)).prodMk differentiableAt_id)
  have hdf (y : E) (hy : y ∈ closedBall (0 : E) r) : ‖fderiv ℝ f y‖ ≤ C := by
    have hd := ((hD.differentiable (by simp) (z, y)).hasFDerivAt.comp y
      ((hasFDerivAt_const z y).prodMk (hasFDerivAt_id y))).fderiv
    change fderiv ℝ f y = _ at hd
    rw [hd]
    change ‖(fderiv ℝ D (z, y)).comp (ContinuousLinearMap.inr ℝ Z E)‖ ≤ C
    calc
      _ ≤ ‖fderiv ℝ D (z, y)‖ * ‖ContinuousLinearMap.inr ℝ Z E‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C * 1 := mul_le_mul (h₂ (z, y) ⟨hz, hy⟩)
        (ContinuousLinearMap.norm_inr_le_one _ _ _) (norm_nonneg _) hC
      _ = C := mul_one _
  have hm := (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ hf y) hdf (mem_closedBall_self hr) hx
  simpa only [f, D, sub_zero] using hm

/-- The reference-subtracted estimate has only the reference velocity and
the true displacement value/velocity on its right side. The bounded
background velocity multiplies the displacement, rather than a constant. -/
theorem exists_reference_subtracted_velocity_bound
    (Λ : Z × E → W) (hΛ : ContDiff ℝ ∞ Λ)
    (χ : Point → Z) (ξ : Point → E) {Ω : Set Point} (hΩ : IsOpen Ω)
    (hχ : ContDiffOn ℝ 1 χ Ω) (hξ : ContDiffOn ℝ 1 ξ Ω)
    {K : Set Z} (hK : IsCompact K) (hχK : MapsTo χ Ω K)
    {r B : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B)
    (hval : ∀ z ∈ Ω, ‖ξ z‖ ≤ r)
    (hbg : ∀ z ∈ Ω, ‖fderiv ℝ χ z ds‖ ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ z ∈ Ω,
      ‖fderiv ℝ (fun w ↦ Λ (χ w, ξ w)) z ds‖ ≤
        ‖fderiv ℝ (fun w ↦ Λ (χ w, 0)) z ds‖ +
          (C * B) * ‖ξ z‖ + C * ‖fderiv ℝ ξ z ds‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_readout_differential_bounds Λ hΛ hK hr
  refine ⟨C, hC, fun z hz ↦ ?_⟩
  obtain ⟨hD, hdiff⟩ := hbound (χ z) (hχK hz) (ξ z)
    (by simpa only [mem_closedBall, dist_zero_right] using hval z hz)
  have hχd := (hχ.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hz)
  have hξd := (hξ.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hz)
  rw [reference_subtracted_fderiv_apply Λ (hΛ.of_le (by simp)) χ ξ hχd hξd]
  have herror : ‖(fderiv ℝ Λ (χ z, ξ z) - fderiv ℝ Λ (χ z, 0))
      (fderiv ℝ χ z ds, 0)‖ ≤ (C * B) * ‖ξ z‖ := by
    calc
      _ ≤ ‖fderiv ℝ Λ (χ z, ξ z) - fderiv ℝ Λ (χ z, 0)‖ *
          ‖(fderiv ℝ χ z ds, (0 : E))‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C * ‖ξ z‖) * B := by
        rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
        exact (mul_le_mul_of_nonneg_left (hbg z hz) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hdiff hB)
      _ = _ := by ring
  have hvert : ‖fderiv ℝ Λ (χ z, ξ z) (0, fderiv ℝ ξ z ds)‖ ≤
      C * ‖fderiv ℝ ξ z ds‖ := by
    calc
      _ ≤ ‖fderiv ℝ Λ (χ z, ξ z)‖ * ‖((0 : Z), fderiv ℝ ξ z ds)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := by
        rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_right hD (norm_nonneg _)
  calc
    ‖fderiv ℝ (fun w ↦ Λ (χ w, 0)) z ds +
        (fderiv ℝ Λ (χ z, ξ z) - fderiv ℝ Λ (χ z, 0)) (fderiv ℝ χ z ds, 0) +
        fderiv ℝ Λ (χ z, ξ z) (0, fderiv ℝ ξ z ds)‖ ≤
        ‖fderiv ℝ (fun w ↦ Λ (χ w, 0)) z ds +
          (fderiv ℝ Λ (χ z, ξ z) - fderiv ℝ Λ (χ z, 0)) (fderiv ℝ χ z ds, 0)‖ +
          ‖fderiv ℝ Λ (χ z, ξ z) (0, fderiv ℝ ξ z ds)‖ := norm_add_le _ _
    _ ≤ (‖fderiv ℝ (fun w ↦ Λ (χ w, 0)) z ds‖ +
          ‖(fderiv ℝ Λ (χ z, ξ z) - fderiv ℝ Λ (χ z, 0)) (fderiv ℝ χ z ds, 0)‖) +
          ‖fderiv ℝ Λ (χ z, ξ z) (0, fderiv ℝ ξ z ds)‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add le_rfl herror) hvert

/-- A smooth finite readout preserves square integrability relative to a
finite-energy reference. No L² hypothesis on `χ_s` is present. -/
theorem memLp_reference_subtracted_velocity_two
    (Λ : Z × E → W) (hΛ : ContDiff ℝ ∞ Λ)
    (χ : Point → Z) (ξ : Point → E) {Ω : Set Point} (hΩ : IsOpen Ω)
    (hχ : ContDiffOn ℝ 1 χ Ω) (hξ : ContDiffOn ℝ 1 ξ Ω)
    {K : Set Z} (hK : IsCompact K) (hχK : MapsTo χ Ω K)
    {r B : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B)
    (hval : ∀ z ∈ Ω, ‖ξ z‖ ≤ r)
    (hbg : ∀ z ∈ Ω, ‖fderiv ℝ χ z ds‖ ≤ B)
    (hcentre : MemLp (fun z ↦ fderiv ℝ (fun w ↦ Λ (χ w, 0)) z ds) 2
      (volume.restrict Ω))
    (hξL2 : MemLp ξ 2 (volume.restrict Ω))
    (hξsL2 : MemLp (fun z ↦ fderiv ℝ ξ z ds) 2 (volume.restrict Ω)) :
    MemLp (fun z ↦ fderiv ℝ (fun w ↦ Λ (χ w, ξ w)) z ds) 2 (volume.restrict Ω) := by
  obtain ⟨C, hC, hbound⟩ := exists_reference_subtracted_velocity_bound Λ hΛ χ ξ hΩ
    hχ hξ hK hχK hr hB hval hbg
  have hs : ContDiffOn ℝ 1 (fun w ↦ Λ (χ w, ξ w)) Ω :=
    (hΛ.of_le (by simp)).comp_contDiffOn (hχ.prodMk hξ)
  have hm : AEStronglyMeasurable
      (fun z : Point ↦ fderiv ℝ (fun w ↦ Λ (χ w, ξ w)) z ds) (volume.restrict Ω) :=
    ((hs.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply
      (continuousOn_const (c := ds))).aestronglyMeasurable (μ := volume) hΩ.measurableSet
  apply ((hcentre.norm.add (hξL2.norm.const_mul (C * B))).add
    (hξsL2.norm.const_mul C)).of_le hm
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
  change ‖fderiv ℝ (fun w ↦ Λ (χ w, ξ w)) z ds‖ ≤
    ‖‖fderiv ℝ (fun w ↦ Λ (χ w, 0)) z ds‖ +
      (C * B) * ‖ξ z‖ + C * ‖fderiv ℝ ξ z ds‖‖
  have hsum : 0 ≤ ‖fderiv ℝ (fun w ↦ Λ (χ w, 0)) z ds‖ +
      (C * B) * ‖ξ z‖ + C * ‖fderiv ℝ ξ z ds‖ :=
    add_nonneg
      (add_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg hC hB) (norm_nonneg _)))
      (mul_nonneg hC (norm_nonneg _))
  rw [Real.norm_of_nonneg hsum]
  exact hbound z hz

end RelativeComposition

section CompletedCoordinates

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] {δ : ℝ}
  {planes : Bool → ℝ → Submodule ℝ E}

/-- Positive original weight supplies unweighted L² values and true
classical longitudinal derivatives of the same original reader. -/
theorem completed_value_and_velocity_memLp_two
    (S : SpatialStripTube I (M := M) δ planes) (hδ : 0 < δ)
    (b : StripW1p δ planes 4)
    (hξ : ContDiffOn ℝ ∞ (S.fullBoundedValue b : Point → E) closedStrip) :
    MemLp (S.fullBoundedValue b : Point → E) 2 ν ∧
      MemLp (fun z ↦ fderiv ℝ (S.fullBoundedValue b : Point → E) z ds) 2 ν := by
  have hraw := memLp_unweightedStripJet_two hδ planes b
  have hv : MemLp (fun z : Point ↦ Real.exp (-δ * |z.1|) • (b.val z).1) 2 ν := by
    have h := (ContinuousLinearMap.fst ℝ E (E × E)).comp_memLp' hraw
    exact MemLp.ae_eq (Filter.Eventually.of_forall fun z ↦
      (ContinuousLinearMap.fst ℝ E (E × E)).map_smul (Real.exp (-δ * |z.1|)) (b.val z)) h
  have hξL2 := MemLp.ae_eq (S.fullBoundedValue_ae b).symm hv
  have hi : ContDiffOn ℝ 1 (S.fullBoundedValue b : Point → E) openStrip :=
    (hξ.of_le (by simp)).mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hd : MemLp (fderiv ℝ (S.fullBoundedValue b : Point → E)) 2 ν := by
    apply MemLp.ae_eq (S.coordinateWeakDerivative_ae_fderiv hδ.le b hi)
    change MemLp (fun z : Point ↦ Real.exp (-δ * |z.1|) •
      JainFirst.StripGluing.Sobolev.jetDerivativeL (b.val z)) 2 ν
    exact memLp_unweightedStripDerivative_two hδ planes b
  refine ⟨hξL2, ?_⟩
  simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
    (ContinuousLinearMap.apply ℝ E ds).comp_memLp' hd

end CompletedCoordinates

end JainFirst.NativePairedCompletedZero
