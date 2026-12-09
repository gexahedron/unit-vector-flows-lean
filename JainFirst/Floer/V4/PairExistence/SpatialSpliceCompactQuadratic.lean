module

public import JainFirst.Analysis.LocalHadamardFactor
public import Mathlib.Analysis.Calculus.MeanValue

/-! The common compact feature range gives one literal nonlinear
remainder constant on a smaller physical fibre ball. -/

public noncomputable section

open Function Metric Set
open scoped ContDiff

namespace JainFirst.Floer.V4

open JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

variable {Z E : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A common compact feature range bounds both native fibre Lipschitz
constants in the quadratic Newton estimate. -/
theorem exists_spatialSplice_fibre_lipschitz_of_compact
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    {K U : Set Z} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {r : ℝ} (hr : 0 < r)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 r)) (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 r)) :
    ∃ C ≥ (0 : ℝ), ∀ q ∈ K, ∀ x y : E, x ∈ ball 0 (r/2) → y ∈ ball 0 (r/2) →
      ‖G (q,x)-G (q,y)‖ ≤ C*‖x-y‖ ∧
      ‖fiberHadamardFactor F (q,x)-fiberHadamardFactor F (q,y)‖ ≤ C*‖x-y‖ := by
  let H (p : Z × E) := (G p,fiberHadamardFactor F p)
  let D := U ×ˢ ball (0 : E) r
  let K' := K ×ˢ closedBall (0 : E) (r/2)
  have hD : IsOpen D := hU.prod isOpen_ball
  have hK' : IsCompact K' := hK.prod (isCompact_closedBall _ _)
  have hKD : K' ⊆ D := fun _ hp ↦ ⟨hKU hp.1,closedBall_subset_ball (half_lt_self hr) hp.2⟩
  have hH : ContDiffOn ℝ ∞ H D := hG.prodMk
    (contDiffOn_fiberHadamardFactor hU isOpen_ball (convex_ball _ _) (mem_ball_self hr) hF)
  have hDerivative := (hH.continuousOn_fderiv_of_isOpen hD (by simp)).mono hKD
  obtain ⟨B,hB⟩ := hK'.exists_bound_of_continuousOn hDerivative
  let C := max B 0
  refine ⟨C,le_max_right _ _,fun q hq x y hx hy ↦ ?_⟩
  let Z₀ := ({q} : Set Z) ×ˢ closedBall (0 : E) (r/2)
  have hZ : Z₀ ⊆ K' := by
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    exact ⟨(mem_singleton_iff.mp ha).symm ▸ hq,hb⟩
  have hConv : Convex ℝ Z₀ := (convex_singleton q).prod (convex_closedBall _ _)
  have hDeriv (p : Z × E) (hp : p ∈ Z₀) : DifferentiableAt ℝ H p :=
    ((hH p (hKD (hZ hp))).contDiffAt (hD.mem_nhds (hKD (hZ hp)))).differentiableAt (by simp)
  have hBound (p : Z × E) (hp : p ∈ Z₀) : ‖fderiv ℝ H p‖ ≤ C :=
    (hB p (hZ hp)).trans (le_max_left _ _)
  have h := hConv.norm_image_sub_le_of_norm_fderiv_le hDeriv hBound
    (show (q,y) ∈ Z₀ from ⟨mem_singleton _,ball_subset_closedBall hy⟩)
    (show (q,x) ∈ Z₀ from ⟨mem_singleton _,ball_subset_closedBall hx⟩)
  change ‖H (q,x)-H (q,y)‖ ≤ C*‖(q,x)-(q,y)‖ at h
  simp only [H,Prod.mk_sub_mk,Prod.norm_def,sub_self,norm_zero,max_eq_right (norm_nonneg (x-y))] at h
  exact ⟨(le_max_left _ _).trans h,(le_max_right _ _).trans h⟩

end JainFirst.Floer.V4
