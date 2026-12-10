module

public import JainFirst.Analysis.CompactFiberFirstJet
public import JainFirst.Analysis.SpatialCoefficientFirstJet

/-!
# A compact bound for the full spatial coefficient first-jet difference

UNCOMPILED SOURCE CANDIDATE. Outside production and contribution manifests.

The actual four-term symbol retains the derivative of the principal
coefficient against the transverse state derivative. Compact smooth
coefficient data derive the bound; no bound on the target symbol is
assumed.
-/

@[expose] public noncomputable section

open Function Metric Set
open scoped ContDiff Topology

namespace JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

variable {Z F : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F] [CompleteSpace F]

/-- Smooth coefficients on the original product domain give a uniform
bound for the complete coefficient-symbol difference on a compact
parameter range. The constant precedes every parameter, displacement,
transverse derivative and independent raw variation jet. -/
theorem exists_spatialCoefficientFirstJet_fiber_bound
    (G : Z × F → F →L[ℝ] F) (H : Z × F → F)
    (U : Set Z) (hU : IsOpen U) {ρ : ℝ} (hρ : 0 < ρ)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball (0 : F) ρ))
    (hH : ContDiffOn ℝ ∞ H (U ×ˢ ball (0 : F) ρ))
    (K : Set Z) (hK : IsCompact K) (hKU : K ⊆ U)
    {r : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ) :
    ∃ B > (0 : ℝ), ∀ a ∈ K, ∀ x tx : F, ‖x‖ ≤ r →
      ∀ j : F × F × F,
        ‖spatialCoefficientFirstJet G H a x tx j -
          spatialCoefficientFirstJet G H a 0 0 j‖ ≤
            B * (‖x‖ + ‖tx‖) * ‖j‖ := by
  let D : Z × F → F →L[ℝ] F := fun p ↦ fderiv ℝ (fun y ↦ H (p.1, y)) p.2
  have huncurry : (Function.uncurry fun a y ↦ H (a, y)) = H := by
    funext p
    rcases p with ⟨a, y⟩
    rfl
  have hD : ContDiffOn ℝ ∞ D (U ×ˢ ball (0 : F) ρ) :=
    ContDiffOn.fderiv_right (𝕜 := ℝ) (n := ∞)
      (f := fun a y ↦ H (a, y)) (s := U) isOpen_ball
      (by simpa only [huncurry, ENat.coe_top_add_one] using hH)
  obtain ⟨BG, hBG, hGdiff⟩ := exists_fiberDifference_firstJet_bound
    G U hU hρ hG K hK hKU (r := r) (A := 0) hr hrρ (by simp)
  obtain ⟨BD, hBD, hDdiff⟩ := exists_fiberDifference_firstJet_bound
    D U hU hρ hD K hK hKU (r := r) (A := 0) hr hrρ (by simp)
  let L : Set (Z × F) := K ×ˢ closedBall 0 r
  have hL : IsCompact L := hK.prod (isCompact_closedBall 0 r)
  have hLO : L ⊆ U ×ˢ ball (0 : F) ρ :=
    fun p hp ↦ ⟨hKU hp.1, closedBall_subset_ball hrρ hp.2⟩
  obtain ⟨M₀, hM₀⟩ := hL.exists_bound_of_continuousOn
    ((hG.continuousOn_fderiv_of_isOpen (hU.prod isOpen_ball) (by simp)).mono hLO)
  let M := max 1 M₀
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  let B := BG + BD + M
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, fun a ha x tx hx j ↦ ?_⟩
  have hGvalue : ‖G (a, x) - G (a, 0)‖ ≤ BG * ‖x‖ := by
    have h := hGdiff a ha x hx 0 0 (by simp)
    have h' := (le_add_of_nonneg_right (norm_nonneg _)).trans h
    simpa only [norm_zero, add_zero] using h'
  have hDvalue : ‖D (a, x) - D (a, 0)‖ ≤ BD * ‖x‖ := by
    have h := hDdiff a ha x hx 0 0 (by simp)
    have h' := (le_add_of_nonneg_right (norm_nonneg _)).trans h
    simpa only [norm_zero, add_zero] using h'
  have hDG : ‖fderiv ℝ G (a, x)‖ ≤ M :=
    (hM₀ (a, x) ⟨ha, mem_closedBall_zero_iff.mpr hx⟩).trans (le_max_right _ _)
  have hZeroSlot : ‖((0 : Z), j.1)‖ = ‖j.1‖ := by simp
  have hPrincipal :
      ‖(G (a, x) - G (a, 0)) j.2.2‖ ≤ BG * ‖x‖ * ‖j.2.2‖ :=
    ((G (a, x) - G (a, 0)).le_opNorm j.2.2).trans
      (mul_le_mul_of_nonneg_right hGvalue (norm_nonneg _))
  have hMixed :
      ‖fderiv ℝ G (a, x) (0, j.1) tx‖ ≤ M * ‖j.1‖ * ‖tx‖ := by
    have h := ((fderiv ℝ G (a, x)).le_opNorm (0, j.1)).trans
      (mul_le_mul_of_nonneg_right hDG (norm_nonneg _))
    rw [hZeroSlot] at h
    exact ((fderiv ℝ G (a, x) (0, j.1)).le_opNorm tx).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have hZeroth :
      ‖(D (a, x) - D (a, 0)) j.1‖ ≤ BD * ‖x‖ * ‖j.1‖ :=
    ((D (a, x) - D (a, 0)).le_opNorm j.1).trans
      (mul_le_mul_of_nonneg_right hDvalue (norm_nonneg _))
  have hFormula :
      spatialCoefficientFirstJet G H a x tx j - spatialCoefficientFirstJet G H a 0 0 j =
        (G (a, x) - G (a, 0)) j.2.2 +
          fderiv ℝ G (a, x) (0, j.1) tx + (D (a, x) - D (a, 0)) j.1 := by
    simp only [spatialCoefficientFirstJet, D, map_zero, add_zero, ContinuousLinearMap.sub_apply]
    abel
  have hj₀ : ‖j.1‖ ≤ ‖j‖ := norm_fst_le j
  have hj₂ : ‖j.2.2‖ ≤ ‖j‖ := (norm_snd_le j.2).trans (norm_snd_le j)
  have hB₁ : BG + BD ≤ B := by dsimp [B]; exact le_add_of_nonneg_right hM.le
  have hB₂ : M ≤ B := by dsimp [B]; linarith
  rw [hFormula]
  calc
    _ ≤ (‖(G (a, x) - G (a, 0)) j.2.2‖ +
        ‖fderiv ℝ G (a, x) (0, j.1) tx‖) + ‖(D (a, x) - D (a, 0)) j.1‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ BG * ‖x‖ * ‖j.2.2‖ + M * ‖j.1‖ * ‖tx‖ + BD * ‖x‖ * ‖j.1‖ :=
      add_le_add (add_le_add hPrincipal hMixed) hZeroth
    _ ≤ BG * ‖x‖ * ‖j‖ + M * ‖j‖ * ‖tx‖ + BD * ‖x‖ * ‖j‖ :=
      add_le_add
        (add_le_add
          (mul_le_mul_of_nonneg_left hj₂ (mul_nonneg hBG.le (norm_nonneg _)))
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hj₀ hM.le) (norm_nonneg _)))
        (mul_le_mul_of_nonneg_left hj₀ (mul_nonneg hBD.le (norm_nonneg _)))
    _ = ((BG + BD) * ‖x‖ + M * ‖tx‖) * ‖j‖ := by ring
    _ ≤ (B * ‖x‖ + B * ‖tx‖) * ‖j‖ :=
      mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_right hB₁ (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hB₂ (norm_nonneg _))) (norm_nonneg _)
    _ = B * (‖x‖ + ‖tx‖) * ‖j‖ := by ring

end JainFirst.Analysis
