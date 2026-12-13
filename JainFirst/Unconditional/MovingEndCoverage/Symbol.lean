module

public import JainFirst.Analysis.LocalHadamardFactor
public import Mathlib.Analysis.Calculus.MeanValue

/-! The joint value consists of the state and a real increment. The spatial
derivatives act only on the state, while the zeroth order term acts on both. -/

public noncomputable section

open Function Metric Set
open scoped ContDiff

namespace JainFirst.Unconditional.MovingEndCoverage

open JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

variable {Z E : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]


local notation "Full" => ((E × ℝ) × E × E)

def jointFactor (G : Z × (E × ℝ) → E →L[ℝ] E) (F : Z × (E × ℝ) → E)
    (q : Z) (x : E × ℝ) : Full →L[ℝ] E :=
  (fiberHadamardFactor F (q,x)).coprod ((ContinuousLinearMap.id ℝ E).coprod (G (q,x)))

theorem jointFactor_apply (G : Z × (E × ℝ) → E →L[ℝ] E) (F : Z × (E × ℝ) → E)
    {U : Set Z} {r : ℝ} (hr : 0 < r)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 r)) {q : Z} (hq : q ∈ U)
    {x : E × ℝ} (hx : x ∈ ball 0 r) (s t : E) (a : ℝ) :
    jointFactor G F q x (a • (x,s,t)) =
      a • (s + G (q,x) t + F (q,x)) - a • F (q,0) := by
  rw [map_smul,← smul_sub]
  congr 1
  change fiberHadamardFactor F (q,x) x + (s + G (q,x) t) = _
  rw [← sub_eq_fiberHadamardFactor_apply isOpen_ball (convex_ball _ _) (mem_ball_self hr) hF hq hx]
  abel

theorem jointFactor_lipschitz
    (G : Z × (E × ℝ) → E →L[ℝ] E) (F : Z × (E × ℝ) → E)
    {K U : Set Z} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {r : ℝ} (hr : 0 < r)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 r)) (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 r)) :
    ∃ C ≥ (0 : ℝ), ∀ q ∈ K, ∀ x ∈ ball (0 : E × ℝ) (r/2), ∀ y ∈ ball 0 (r/2),
      ‖jointFactor G F q x - jointFactor G F q y‖ ≤ C * ‖x-y‖ := by
  let H (p : Z × (E × ℝ)) := (G p,fiberHadamardFactor F p)
  let D := U ×ˢ ball (0 : E × ℝ) r
  let K' := K ×ˢ closedBall (0 : E × ℝ) (r/2)
  have hD : IsOpen D := hU.prod isOpen_ball
  have hK' : IsCompact K' := hK.prod (isCompact_closedBall _ _)
  have hKD : K' ⊆ D := fun _ hp ↦ ⟨hKU hp.1,closedBall_subset_ball (half_lt_self hr) hp.2⟩
  have hH : ContDiffOn ℝ ∞ H D := hG.prodMk
    (contDiffOn_fiberHadamardFactor hU isOpen_ball (convex_ball _ _) (mem_ball_self hr) hF)
  have hDerivative := (hH.continuousOn_fderiv_of_isOpen hD (by simp)).mono hKD
  obtain ⟨B,hB⟩ := hK'.exists_bound_of_continuousOn hDerivative
  let C := max B 0
  refine ⟨C+C,add_nonneg (le_max_right _ _) (le_max_right _ _),fun q hq x hx y hy ↦ ?_⟩
  let Z₀ := ({q} : Set Z) ×ˢ closedBall (0 : E × ℝ) (r/2)
  have hZ : Z₀ ⊆ K' := by
    rintro ⟨a,b⟩ ⟨ha,hb⟩
    exact ⟨(mem_singleton_iff.mp ha).symm ▸ hq,hb⟩
  have hConv : Convex ℝ Z₀ := (convex_singleton q).prod (convex_closedBall _ _)
  have hDeriv (p : Z × (E × ℝ)) (hp : p ∈ Z₀) : DifferentiableAt ℝ H p :=
    ((hH p (hKD (hZ hp))).contDiffAt (hD.mem_nhds (hKD (hZ hp)))).differentiableAt (by simp)
  have hBound (p : Z × (E × ℝ)) (hp : p ∈ Z₀) : ‖fderiv ℝ H p‖ ≤ C :=
    (hB p (hZ hp)).trans (le_max_left _ _)
  have h := hConv.norm_image_sub_le_of_norm_fderiv_le hDeriv hBound
    (show (q,y) ∈ Z₀ from ⟨mem_singleton _,ball_subset_closedBall hy⟩)
    (show (q,x) ∈ Z₀ from ⟨mem_singleton _,ball_subset_closedBall hx⟩)
  change ‖H (q,x)-H (q,y)‖ ≤ C*‖(q,x)-(q,y)‖ at h
  have hxy : ‖(q,x)-(q,y)‖ = ‖x-y‖ := by
    rw [Prod.mk_sub_mk,sub_self,Prod.norm_def]
    exact max_eq_right (by simpa only [norm_zero] using norm_nonneg (x-y))
  rw [hxy] at h
  simp only [H,Prod.mk_sub_mk,Prod.norm_def] at h
  have h₁ : ‖G (q,x) - G (q,y)‖ ≤ C*‖x-y‖ := (le_max_left _ _).trans h
  have h₂ : ‖fiberHadamardFactor F (q,x) - fiberHadamardFactor F (q,y)‖ ≤ C*‖x-y‖ :=
    (le_max_right _ _).trans h
  have hC : 0 ≤ C := le_max_right _ _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro v
  have he : (jointFactor G F q x - jointFactor G F q y) v =
      (fiberHadamardFactor F (q,x) - fiberHadamardFactor F (q,y)) v.1 +
      (G (q,x) - G (q,y)) v.2.2 := by
    simp only [jointFactor,sub_apply,ContinuousLinearMap.coprod_apply]
    abel
  rw [he,add_mul,add_mul]
  apply (norm_add_le _ _).trans
  exact add_le_add
    (((fiberHadamardFactor F (q,x) - fiberHadamardFactor F (q,y)).le_of_opNorm_le h₂ _).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le v) (by positivity)))
    (((G (q,x) - G (q,y)).le_of_opNorm_le h₁ _).trans
      (mul_le_mul_of_nonneg_left ((norm_snd_le v.2).trans (norm_snd_le v)) (by positivity)))

end JainFirst.Unconditional.MovingEndCoverage
