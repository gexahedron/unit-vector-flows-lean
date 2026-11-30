module

public import JainFirst.Analysis.CompactFiberFirstJet

/-! The directional derivative of a small fibre difference is controlled
by the displacement and its derivative in that same direction. -/

public noncomputable section

open Function Metric Set
open scoped ContDiff Topology

namespace JainFirst.Analysis

variable {X Z E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem exists_fiberDifference_comp_direction_bound
    (Q : Z × E → F) (U : Set Z) (hU : IsOpen U) {ρ : ℝ} (hρ : 0 < ρ)
    (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : E) ρ))
    (K : Set Z) (hK : IsCompact K) (hKU : K ⊆ U)
    {r A : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ) (hA : 0 ≤ A)
    (s : Set X) (hs : IsOpen s) (a : X → Z) (e : X → E) (v : X)
    (ha : ContDiffOn ℝ 1 a s) (he : ContDiffOn ℝ 1 e s)
    (haK : MapsTo a s K) (her : ∀ x ∈ s, ‖e x‖ ≤ r)
    (hDa : ∀ x ∈ s, ‖fderiv ℝ a x v‖ ≤ A) :
    ∃ C > (0 : ℝ), ∀ x ∈ s,
      ‖fderiv ℝ (fun x ↦ Q (a x,e x) - Q (a x,0)) x v‖ ≤ C * (‖e x‖ + ‖fderiv ℝ e x v‖) := by
  obtain ⟨C,hC,hB⟩ := exists_fiberDifference_firstJet_bound Q U hU hρ hQ K hK hKU hr hrρ hA
  refine ⟨C,hC,fun x hx ↦ ?_⟩
  let P (q : Z × E) := Q q - Q (q.1,0)
  have hP : ContDiffOn ℝ ∞ P (U ×ˢ ball (0 : E) ρ) :=
    hQ.sub (hQ.comp (contDiffOn_fst.prodMk contDiffOn_const) (fun q hq ↦ ⟨hq.1,mem_ball_self hρ⟩))
  have hp : (a x,e x) ∈ U ×ˢ ball (0 : E) ρ := ⟨hKU (haK hx),mem_ball_zero_iff.mpr ((her x hx).trans_lt hrρ)⟩
  have hpD := (hP.contDiffAt ((hU.prod isOpen_ball).mem_nhds hp)).differentiableAt (by simp)
  have haD := ((ha x hx).contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)
  have heD := ((he x hx).contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)
  have h := DFunLike.congr_fun (hpD.hasFDerivAt.comp x (haD.hasFDerivAt.prodMk heD.hasFDerivAt)).fderiv v
  change fderiv ℝ (fun x ↦ Q (a x,e x) - Q (a x,0)) x v =
    fderiv ℝ P (a x,e x) (fderiv ℝ a x v,fderiv ℝ e x v) at h
  rw [h]
  have hBound := hB (a x) (haK hx) (e x) (her x hx) (fderiv ℝ a x v) (fderiv ℝ e x v) (hDa x hx)
  exact (le_add_of_nonneg_left (norm_nonneg (Q (a x,e x) - Q (a x,0)))).trans hBound

end JainFirst.Analysis
