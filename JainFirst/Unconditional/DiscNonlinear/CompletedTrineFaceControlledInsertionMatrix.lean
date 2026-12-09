module

public import JainFirst.Unconditional.DiscNonlinear.Scale
public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.CompactJets

/-! A true fixed compact matrix/frame, composed with the original marked
disc coordinate, has uniform first jets in any retained source scale that
already controls that same coordinate. This does not select an inverse norm. -/

@[expose] public noncomputable section

open Function Metric Set
open scoped ContDiff

namespace JainFirst.Unconditional.DiscNonlinear.TrineFace

open JainFirst.Floer JainFirst.NativeDiscFacePreglue
open JainFirst.Unconditional.DiscResidual
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option quotPrecheck false

local notation "Point" => (ℝ × ℝ)
local notation "K" => (Icc (0 : ℝ) 1 ×ˢ (closedDisc : Set ℂ))

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The chosen source scale is applied to the actual within-closedStrip jet
of the native strip/disc composite, including either boundary. -/
theorem exists_uniform_actual_insert_matrix_derivative (R : ℝ × ℂ → V)
    (hR : ContDiffOn ℝ ∞ R K) (w : Bool → ℝ → ℝ → Point → ℝ)
    (hwn : ∀ upper node ε p, 0 ≤ w upper node ε p)
    (hwu : ∀ upper node ε p, w upper node ε p ≤ 1)
    {B : ℝ} (hB : 0 ≤ B)
    (hβ : ∀ (upper : Bool) (node ε : ℝ), 0 < ε → ε ≤ 1 → ∀ p ∈ closedStrip,
      w upper node ε p * ‖fderiv ℝ (discCoordinate upper node ε) p‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (upper : Bool) (node ε : ℝ), 0 < ε → ε ≤ 1 →
      ∀ p ∈ closedStrip,
        w upper node ε p *
          ‖fderivWithin ℝ (fun z : Point ↦ R (z.2, discCoordinate upper node ε z)) closedStrip p‖
          ≤ C := by
  have hDiskUD : UniqueDiffOn ℝ (closedDisc : Set ℂ) :=
    uniqueDiffOn_convex (convex_closedBall _ _) (by
      rw [closedDisc, interior_closedBall _ (by norm_num : (1 : ℝ) ≠ 0)]
      exact nonempty_ball.2 zero_lt_one)
  have hKUD : UniqueDiffOn ℝ K :=
    (uniqueDiffOn_Icc (show (0 : ℝ) < 1 by norm_num)).prod hDiskUD
  have hKC : IsCompact K := isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) 1)
  obtain ⟨M, hM⟩ := hKC.exists_bound_of_continuousOn (hR.continuousOn_fderivWithin hKUD (by simp))
  refine ⟨max 0 M * (1 + B), by positivity, ?_⟩
  intro upper node ε hε hε1 p hp
  let ξ := discCoordinate upper node ε
  let g (z : Point) : ℝ × ℂ := (z.2, ξ z)
  have hmap : MapsTo g closedStrip K := by
    intro z hz
    refine ⟨hz, ?_⟩
    rw [mem_closedBall_zero_iff]
    exact discCoordinate_norm_le_one upper node hε hz
  have hg : HasFDerivAt g ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (fderiv ℝ ξ p)) p := by
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.prodMk
      (differentiableAt_discCoordinate upper node hε hp).hasFDerivAt
  have hF := ((hR.differentiableOn (by simp) (g p) (hmap hp)).hasFDerivWithinAt).comp
    p hg.hasFDerivWithinAt hmap
  have hclosed := hF.fderivWithin (uniqueDiffOn_closedStrip p hp)
  have hsnd : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
  have hprod : ‖(ContinuousLinearMap.snd ℝ ℝ ℝ).prod (fderiv ℝ ξ p)‖ ≤
      1 + ‖fderiv ℝ ξ p‖ := by
    rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def]
    exact max_le (hsnd.trans (le_add_of_nonneg_right (norm_nonneg _)))
      (le_add_of_nonneg_left zero_le_one)
  have hraw : ‖fderivWithin ℝ (fun z : Point ↦ R (z.2, ξ z)) closedStrip p‖ ≤
      max 0 M * (1 + ‖fderiv ℝ ξ p‖) := by
    change ‖fderivWithin ℝ (R ∘ g) closedStrip p‖ ≤ _
    rw [hclosed]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ((hM (g p) (hmap hp)).trans (le_max_right _ _)) hprod
        (norm_nonneg _) (le_max_left _ _))
  calc
    w upper node ε p * ‖fderivWithin ℝ (fun z : Point ↦ R (z.2, ξ z)) closedStrip p‖
        ≤ w upper node ε p * (max 0 M * (1 + ‖fderiv ℝ ξ p‖)) :=
      mul_le_mul_of_nonneg_left hraw (hwn upper node ε p)
    _ = max 0 M * (w upper node ε p + w upper node ε p * ‖fderiv ℝ ξ p‖) := by ring
    _ ≤ max 0 M * (1 + B) := mul_le_mul_of_nonneg_left
      (add_le_add (hwu upper node ε p) (hβ upper node ε hε hε1 p hp)) (le_max_left _ _)

end JainFirst.Unconditional.DiscNonlinear.TrineFace

/-- info: 'JainFirst.Unconditional.DiscNonlinear.TrineFace.exists_uniform_actual_insert_matrix_derivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.TrineFace.exists_uniform_actual_insert_matrix_derivative
