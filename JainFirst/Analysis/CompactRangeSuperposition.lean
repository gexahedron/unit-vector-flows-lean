module

public import JainFirst.Analysis.BoundedOpenComposition
import all TauCeti.Analysis.Calculus.ContDiff.UniformOn
import all TauCeti.Analysis.Calculus.FDeriv.BoundedContinuousFunction
import Mathlib.Analysis.Calculus.MeanValue

/-! Smooth Banach superposition at a compact-range feature map. -/

public noncomputable section

open Filter Function Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff

namespace JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem exists_fderiv_bound_near_compact {f : X → Y} {K U : Set X}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ r > (0 : ℝ), ∃ C > (0 : ℝ), thickening r K ⊆ U ∧
      (∀ x ∈ thickening r K, ‖fderiv ℝ f x‖ ≤ C) ∧ UniformContinuousOn f (thickening r K) := by
  have hD := (hf.fderiv_of_isOpen (m := 0) hU (by simp)).continuousOn
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn (hD.mono hKU)
  let C := max C₀ 0 + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  let W := U ∩ (fun x ↦ ‖fderiv ℝ f x‖) ⁻¹' Iio C
  have hW : IsOpen W := hD.norm.isOpen_inter_preimage hU isOpen_Iio
  have hKW : K ⊆ W := by
    intro x hx
    refine ⟨hKU hx, ?_⟩
    exact ((hC₀ x hx).trans (le_max_left _ _)).trans_lt (lt_add_one (max C₀ 0))
  obtain ⟨R, hR, hRW⟩ := hK.exists_thickening_subset_open hW hKW
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hrW : thickening r K ⊆ W := (thickening_mono (half_le_self hR.le) K).trans hRW
  refine ⟨r, hr, C, hC, hrW.trans inter_subset_left, fun z hz ↦ (hrW hz).2.le, ?_⟩
  apply Metric.uniformContinuousOn_iff.2
  intro b hb
  let ε := min r (b / C)
  have hε : 0 < ε := lt_min hr (div_pos hb hC)
  refine ⟨ε, hε, fun x hx y _ hxy ↦ ?_⟩
  have hB : ball x r ⊆ thickening R K := by
    intro z hz
    obtain ⟨k, hk, hxk⟩ := mem_thickening_iff.1 hx
    apply mem_thickening_iff.2
    exact ⟨k, hk, (dist_triangle _ _ _).trans_lt
      (by linarith [mem_ball.1 hz, show r = R / 2 from rfl])⟩
  have hxB : x ∈ ball x r := mem_ball_self hr
  have hyB : y ∈ ball x r := mem_ball.2 ((dist_comm y x).symm ▸ hxy.trans_le (min_le_left _ _))
  have hD' (z : X) (hz : z ∈ ball x r) : DifferentiableAt ℝ f z :=
    ((hf.contDiffAt (hU.mem_nhds (hRW (hB hz)).1)).differentiableAt (by simp))
  have hN (z : X) (hz : z ∈ ball x r) : ‖fderiv ℝ f z‖ ≤ C := (hRW (hB hz)).2.le
  have hd : dist (f x) (f y) ≤ C * dist x y := by
    simpa only [dist_eq_norm] using
      (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le hD' hN hyB hxB
  exact hd.trans_lt ((mul_lt_mul_of_pos_left (hxy.trans_le (min_le_right _ _)) hC).trans_eq
    (by rw [mul_comm, div_mul_cancel₀ b (ne_of_gt hC)]))

/-- At any compact set inside an open coefficient domain, every finite order is
uniformly controlled on a common positive-radius thickening. The ambient Banach
space may be infinite-dimensional. -/
theorem exists_uniformContDiffOn_thickening_of_isCompact {f : X → Y} {K U : Set X}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U)
    (n : ℕ) : ∃ r > (0 : ℝ), thickening r K ⊆ U ∧ UniformContDiffOn ℝ n f (thickening r K) := by
  induction n generalizing Y with
  | zero =>
    obtain ⟨r, hr, _, _, hsub, _, hUC⟩ := exists_fderiv_bound_near_compact hK hU hKU hf
    exact ⟨r, hr, hsub, uniformContDiffOn_zero_iff.2 hUC⟩
  | succ n ih =>
    obtain ⟨r, hr, C, _, hrU, hD, hUC⟩ := exists_fderiv_bound_near_compact hK hU hKU hf
    obtain ⟨s, hs, _, hUC'⟩ := ih (hf.fderiv_of_isOpen (m := ∞) hU (by simp))
    let t := min r s
    have ht : 0 < t := lt_min hr hs
    have htr := thickening_mono (min_le_left r s) K
    have hts := thickening_mono (min_le_right r s) K
    have htU := htr.trans hrU
    refine ⟨t, ht, htU, (uniformContDiffOn_succ_iff_fderiv_of_isOpen isOpen_thickening).2
      ⟨(hf.differentiableOn (by simp)).mono htU, hUC.mono htr,
        ⟨C, fun x hx ↦ hD x (htr hx)⟩, hUC'.mono hts⟩⟩

variable {α : Type} [TopologicalSpace α]

/-- Compose wherever the actual values stay in the real coefficient domain and its
readout is bounded. The resulting map allows the source to vary in the full Banach
space of bounded continuous functions. -/
def boundedRangeComposition (G : X → Y) (U : Set X) (hG : ContinuousOn G U)
    (f : α →ᵇ X) : α →ᵇ Y := by
  classical
  exact if h : (∀ z, f z ∈ U) ∧ (∃ C, ∀ z, ‖G (f z)‖ ≤ C) then
      BoundedContinuousFunction.ofNormedAddCommGroup (fun z ↦ G (f z))
        (hG.comp_continuous f.continuous h.1) (Classical.choose h.2) (Classical.choose_spec h.2)
    else 0

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem boundedRangeComposition_apply (G : X → Y) (U : Set X) (hG : ContinuousOn G U)
    (f : α →ᵇ X) (hf : ∀ z, f z ∈ U) (hb : ∃ C, ∀ z, ‖G (f z)‖ ≤ C) (z : α) :
    boundedRangeComposition G U hG f z = G (f z) := by
  rw [boundedRangeComposition, dite_eq_left ⟨hf, hb⟩]
  rfl

private theorem exists_boundedRangeComposition_near_compact {G : X → Y} {U : Set X}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (f₀ : α →ᵇ X) {K : Set X}
    (hK : IsCompact K) (hKU : K ⊆ U) (hf₀ : range f₀ ⊆ K) (n : ℕ) :
    ∃ (S : Set X) (r : ℝ), IsOpen S ∧ 0 < r ∧ S ⊆ U ∧ UniformContDiffOn ℝ n G S ∧
      (∀ z, ball (f₀ z) r ⊆ S) ∧
      ∀ f ∈ ball f₀ r, ∀ z, boundedRangeComposition G U hG.continuousOn f z = G (f z) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hG.continuousOn.mono hKU)
  let V := U ∩ (fun q ↦ ‖G q‖) ⁻¹' Iio (C + 1)
  have hV : IsOpen V := hG.continuousOn.norm.isOpen_inter_preimage hU isOpen_Iio
  have hKV : K ⊆ V := fun x hx ↦ ⟨hKU hx, (hC x hx).trans_lt (lt_add_one C)⟩
  obtain ⟨r, hr, hrV, hUr⟩ :=
    exists_uniformContDiffOn_thickening_of_isCompact hK hV hKV (hG.mono inter_subset_left) n
  let S := thickening r K
  have hball (z : α) : ball (f₀ z) r ⊆ S :=
    fun x hx ↦ mem_thickening_iff.2 ⟨f₀ z, hf₀ (mem_range_self z), mem_ball.1 hx⟩
  refine ⟨S, r, isOpen_thickening, hr, hrV.trans inter_subset_left, hUr, hball, ?_⟩
  intro f hf z
  have hg (w : α) : f w ∈ V := hrV (hball w (mem_ball.2
    ((BoundedContinuousFunction.dist_coe_le_dist w).trans_lt (mem_ball.1 hf))))
  exact boundedRangeComposition_apply G U hG.continuousOn f
    (fun w ↦ (hg w).1) ⟨C + 1, fun w ↦ (hg w).2.le⟩ z

/-- Full Banach smoothness at a genuinely compact-range centre. Nearby bounded maps
are allowed to have noncompact ranges. -/
theorem contDiffAt_boundedRangeComposition_of_isCompact {G : X → Y} {U : Set X}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (f₀ : α →ᵇ X) {K : Set X}
    (hK : IsCompact K) (hKU : K ⊆ U) (hf₀ : range f₀ ⊆ K) :
    ContDiffAt ℝ ∞ (boundedRangeComposition G U hG.continuousOn) f₀ := by
  apply contDiffAt_infty.2
  intro n
  obtain ⟨S, r, _, hr, _, hS, hball, he⟩ :=
    exists_boundedRangeComposition_near_compact hU hG f₀ hK hKU hf₀ n
  exact BoundedContinuousFunction.contDiffAt_of_forall_apply_eq hS hr hball he

/-- The Banach derivative is pointwise the actual coefficient derivative in all
directions. No derivative of a cut-off or artificial extension enters it. -/
theorem hasFDerivAt_boundedRangeComposition_of_isCompact {G : X → Y} {U : Set X}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (f₀ : α →ᵇ X) {K : Set X}
    (hK : IsCompact K) (hKU : K ⊆ U) (hf₀ : range f₀ ⊆ K) :
    ∃ Φ : α →ᵇ (X →L[ℝ] Y), (∀ z, Φ z = fderiv ℝ G (f₀ z)) ∧
      HasFDerivAt (boundedRangeComposition G U hG.continuousOn)
        (BoundedContinuousFunction.applyCLM Φ) f₀ := by
  obtain ⟨S, r, hS, hr, _, hUG, hball, he⟩ :=
    exists_boundedRangeComposition_near_compact hU hG f₀ hK hKU hf₀ 1
  obtain ⟨hD, _, ⟨C, hC⟩, hUCD⟩ :=
    (uniformContDiffOn_succ_iff_fderiv_of_isOpen hS (n := 0)).1 hUG
  have hD₀ (x : X) (hx : x ∈ S) : HasFDerivAt G (fderiv ℝ G x) x :=
    ((hD x hx).differentiableAt (hS.mem_nhds hx)).hasFDerivAt
  have hm (z : α) : f₀ z ∈ S := hball z (mem_ball_self hr)
  let Φ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z ↦ fderiv ℝ G (f₀ z)) (hUCD.continuousOn.comp_continuous f₀.continuous hm)
    C (fun z ↦ hC _ (hm z))
  exact ⟨Φ, fun _ ↦ rfl, BoundedContinuousFunction.hasFDerivAt_of_forall_apply_eq hD₀
    hUCD.uniformContinuousOn hr hball he (fun _ ↦ rfl)⟩

end JainFirst.Analysis
