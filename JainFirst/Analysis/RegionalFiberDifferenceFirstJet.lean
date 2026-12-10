module

public import JainFirst.Analysis.CompactFiberFirstJet
public import JainFirst.Native.StripAnalysis.StripLongitudinalJet

/-!
# A regional full first-jet bound for a finite fibre difference

UNCOMPILED SOURCE CANDIDATE. Outside production and contribution manifests.

The compact finite-dimensional estimate is applied at the actual point.
Only local differentiability and point membership are needed. There is
no global smallness assumption on the displacement field outside the
region of application.
-/

@[expose] public noncomputable section

open Function Metric Set
open scoped ContDiff Topology

namespace JainFirst.Analysis

open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Point" => (ℝ × ℝ)

variable {Z V Y : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- The full source operator norm of the derivative of a finite fibre
difference is bounded from the original compact finite estimate. One
constant precedes every parameter field, displacement field and point. -/
theorem exists_regional_fiberDifference_firstJet_bound
    (Q : Z × V → Y) (U : Set Z) (hU : IsOpen U) {ρ : ℝ} (hρ : 0 < ρ)
    (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : V) ρ))
    (K : Set Z) (hK : IsCompact K) (hKU : K ⊆ U)
    {r A : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ) (hA : 0 ≤ A) :
    ∃ B > (0 : ℝ), ∀ (a : Point → Z) (e : Point → V) (z : Point),
      DifferentiableAt ℝ a z → DifferentiableAt ℝ e z →
      a z ∈ K → ‖e z‖ ≤ r → ‖fderiv ℝ a z‖ ≤ A →
      ‖Q (a z, e z) - Q (a z, 0)‖ +
        ‖fderiv ℝ (fun q ↦ Q (a q, e q) - Q (a q, 0)) z‖ ≤
          B * (‖e z‖ + ‖fderiv ℝ e z‖) := by
  obtain ⟨C, hC, hbound⟩ := exists_fiberDifference_firstJet_bound
    Q U hU hρ hQ K hK hKU hr hrρ hA
  refine ⟨3 * C, mul_pos (by norm_num) hC, fun a e z ha he haK her hDa ↦ ?_⟩
  let P : Z × V → Y := fun p ↦ Q p - Q (p.1, 0)
  let H : Point → Y := fun q ↦ Q (a q, e q) - Q (a q, 0)
  have hP : ContDiffOn ℝ ∞ P (U ×ˢ ball (0 : V) ρ) :=
    hQ.sub (hQ.comp (contDiffOn_fst.prodMk contDiffOn_const)
      (fun p hp ↦ ⟨hp.1, mem_ball_self hρ⟩))
  have hp : (a z, e z) ∈ U ×ˢ ball (0 : V) ρ :=
    ⟨hKU haK, mem_ball_zero_iff.mpr (her.trans_lt hrρ)⟩
  have hPd : DifferentiableAt ℝ P (a z, e z) :=
    (hP.contDiffAt ((hU.prod isOpen_ball).mem_nhds hp)).differentiableAt (by simp)
  have hD : fderiv ℝ H z =
      (fderiv ℝ P (a z, e z)).comp ((fderiv ℝ a z).prod (fderiv ℝ e z)) := by
    simpa only [H, P, Function.comp_def] using
      (hPd.hasFDerivAt.comp z (ha.hasFDerivAt.prodMk he.hasFDerivAt)).fderiv
  have hdir (d : Point) (hd : ‖d‖ ≤ 1) :
      ‖H z‖ + ‖fderiv ℝ H z d‖ ≤ C * (‖e z‖ + ‖fderiv ℝ e z‖) := by
    have hda : ‖fderiv ℝ a z d‖ ≤ A :=
      ((fderiv ℝ a z).le_opNorm d).trans
        ((mul_le_mul hDa hd (norm_nonneg _) hA).trans_eq (mul_one A))
    have hde : ‖fderiv ℝ e z d‖ ≤ ‖fderiv ℝ e z‖ :=
      ((fderiv ℝ e z).le_opNorm d).trans
        ((mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans_eq (mul_one _))
    rw [hD]
    exact (hbound (a z) haK (e z) her _ _ hda).trans
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hde) hC.le)
  have hs := hdir (1, 0) (by simp [Prod.norm_def])
  have ht := hdir (0, 1) (by simp [Prod.norm_def])
  have hV := (le_add_of_nonneg_right (norm_nonneg _)).trans hs
  have hDs := (le_add_of_nonneg_left (norm_nonneg _)).trans hs
  have hDt := (le_add_of_nonneg_left (norm_nonneg _)).trans ht
  change ‖H z‖ + ‖fderiv ℝ H z‖ ≤ _
  calc
    _ ≤ ‖H z‖ + (‖fderiv ℝ H z (1, 0)‖ + ‖fderiv ℝ H z (0, 1)‖) :=
      add_le_add (le_refl _) (norm_plane_linearMap_le_directions (fderiv ℝ H z))
    _ ≤ C * (‖e z‖ + ‖fderiv ℝ e z‖) +
        (C * (‖e z‖ + ‖fderiv ℝ e z‖) + C * (‖e z‖ + ‖fderiv ℝ e z‖)) :=
      add_le_add hV (add_le_add hDs hDt)
    _ = _ := by ring

end JainFirst.Analysis
