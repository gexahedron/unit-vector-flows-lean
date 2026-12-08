module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentResidualSubsequence
public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckWindows

/-! A charged half-probe at literal radius d fits in one fixed
compact test of its normalized chart, bounded away from zero. -/

@[expose] public noncomputable section

open Complex Filter Metric Set
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false

def nativeBoundaryProbeRing : Set ℂ :=
  boundaryHalfPlane ∩ (closedBall (0 : ℂ) (3/2) \ ball 0 (1/2))

theorem nativeBoundaryProbeRing_compact : IsCompact nativeBoundaryProbeRing := by
  exact ((isCompact_closedBall _ _).diff isOpen_ball).inter_left
    (isClosed_le continuous_const Complex.continuous_im)

theorem nativeBoundaryProbeRing_off_zero : nativeBoundaryProbeRing ⊆ boundaryHalfPlane \ {0} := by
  intro q hq
  refine ⟨hq.1,?_⟩
  intro hz
  have he : q = 0 := mem_singleton_iff.1 hz
  exact hq.2.2 (he.symm ▸ mem_ball_self (show (0 : ℝ) < 1/2 by norm_num))

/-- The actual original charged region is not collapsed into the
puncture. Its whole signed half-ball belongs to this single test. -/
theorem native_boundary_probe_subset_fixed_rescaled_ring
    {c z : ℂ} (hc : c.im = 0) (hd : 0 < ‖z-c‖) :
    boundaryNeckProbe c z ⊆ StableExtraction.planeRescale c ‖z-c‖ '' nativeBoundaryProbeRing := by
  intro w hw
  let d := ‖z-c‖
  let q := (w-c)/(d : ℂ)
  have hwd : ‖w-z‖ ≤ d/2 := by simpa only [d, mem_closedBall, dist_eq_norm] using hw.2
  have hlo : d/2 ≤ ‖w-c‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub z w c
    rw [norm_sub_rev z w] at h
    change d ≤ ‖w-z‖ + ‖w-c‖ at h
    linarith
  have hhi : ‖w-c‖ ≤ (3/2) * d := by
    have h := norm_sub_le_norm_sub_add_norm_sub w z c
    change ‖w-c‖ ≤ ‖w-z‖ + d at h
    linarith
  have hPos : 0 < d := hd
  have hQn : ‖q‖ = ‖w-c‖/d := by
    dsimp [q]
    rw [norm_div, Complex.norm_real,Real.norm_eq_abs,abs_of_pos hPos]
  have hQ : q ∈ nativeBoundaryProbeRing := by
    refine ⟨?_,?_,?_⟩
    · change 0 ≤ q.im
      simp only [q,Complex.div_ofReal_im,Complex.sub_im,hc,sub_zero]
      exact div_nonneg hw.1 hPos.le
    · exact mem_closedBall_zero_iff.2 (hQn.symm ▸ (div_le_iff₀ hPos).2 hhi)
    · intro h
      have h' := mem_ball_zero_iff.1 h
      rw [hQn] at h'
      have hMul : (1/2 : ℝ)*d ≤ ‖w-c‖ := by linarith only [hlo]
      exact (not_lt_of_ge ((le_div_iff₀ hPos).2 hMul)) h'
  refine ⟨q,hQ,?_⟩
  change StableExtraction.planeRescale c d q = w
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hPos.ne'
  simp only [StableExtraction.planeRescale,Complex.real_smul,q]
  rw [mul_comm (d : ℂ), div_mul_cancel₀ _ hdC]
  abel

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.nativeBoundaryProbeRing_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.nativeBoundaryProbeRing_compact

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_boundary_probe_subset_fixed_rescaled_ring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_boundary_probe_subset_fixed_rescaled_ring
