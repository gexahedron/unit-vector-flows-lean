module

public import JainFirst.Analysis.CompactFiberFirstJet

/-! First-jet bounds for an actual composite displacement field. -/

public noncomputable section

open Function Metric Set
open scoped ContDiff Topology

namespace JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false

variable {X Z V Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- A bounded first jet of the parameter field preserves the first-jet
size of a small displacement, with one uniform constant on the compact
parameter range. This applies on closed domains, including their boundary. -/
theorem exists_fiberDifference_comp_firstJet_bound
    (Q : Z × V → Y) (U : Set Z) (hU : IsOpen U) {ρ : ℝ} (hρ : 0 < ρ)
    (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : V) ρ))
    (K : Set Z) (hK : IsCompact K) (hKU : K ⊆ U)
    {r A : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ) (hA : 0 ≤ A)
    (s : Set X) (hs : UniqueDiffOn ℝ s)
    (a : X → Z) (e : X → V)
    (ha : ContDiffOn ℝ 1 a s) (he : ContDiffOn ℝ 1 e s)
    (haK : MapsTo a s K) (her : ∀ x ∈ s, ‖e x‖ ≤ r)
    (hDa : ∀ x ∈ s, ‖fderivWithin ℝ a s x‖ ≤ A) :
    ∃ C > (0 : ℝ), ∀ x ∈ s, ∀ d : X, ‖d‖ ≤ 1 →
      ‖Q (a x, e x) - Q (a x, 0)‖ +
        ‖fderivWithin ℝ (fun y ↦ Q (a y, e y) - Q (a y, 0)) s x d‖ ≤
          C * (‖e x‖ + ‖fderivWithin ℝ e s x‖) := by
  obtain ⟨C, hC, hbound⟩ := exists_fiberDifference_firstJet_bound
    Q U hU hρ hQ K hK hKU hr hrρ hA
  refine ⟨C, hC, fun x hx d hd ↦ ?_⟩
  let P : Z × V → Y := fun p ↦ Q p - Q (p.1, 0)
  have hP : ContDiffOn ℝ ∞ P (U ×ˢ ball (0 : V) ρ) :=
    hQ.sub (hQ.comp (contDiffOn_fst.prodMk contDiffOn_const)
      (fun p hp ↦ ⟨hp.1, mem_ball_self hρ⟩))
  have hp : (a x, e x) ∈ U ×ˢ ball (0 : V) ρ :=
    ⟨hKU (haK hx), mem_ball_zero_iff.mpr ((her x hx).trans_lt hrρ)⟩
  have hPd := (hP.contDiffAt ((hU.prod isOpen_ball).mem_nhds hp)).differentiableAt
    (by simp)
  have had := (ha.differentiableOn (by simp) x hx).hasFDerivWithinAt
  have hed := (he.differentiableOn (by simp) x hx).hasFDerivWithinAt
  have hcomp := (hPd.hasFDerivAt.comp_hasFDerivWithinAt x (had.prodMk hed)).fderivWithin
    (hs x hx)
  have hdir := DFunLike.congr_fun hcomp d
  change fderivWithin ℝ (fun y ↦ Q (a y, e y) - Q (a y, 0)) s x d =
    fderiv ℝ P (a x, e x) (fderivWithin ℝ a s x d, fderivWithin ℝ e s x d) at hdir
  have hda : ‖fderivWithin ℝ a s x d‖ ≤ A :=
    ((fderivWithin ℝ a s x).le_opNorm d).trans
      ((mul_le_mul (hDa x hx) hd (norm_nonneg _) hA).trans_eq (mul_one A))
  have hde : ‖fderivWithin ℝ e s x d‖ ≤ ‖fderivWithin ℝ e s x‖ :=
    ((fderivWithin ℝ e s x).le_opNorm d).trans
      ((mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans_eq (mul_one _))
  rw [hdir]
  exact (hbound (a x) (haK hx) (e x) (her x hx) _ _ hda).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right hde _) hC.le)

end JainFirst.Analysis
