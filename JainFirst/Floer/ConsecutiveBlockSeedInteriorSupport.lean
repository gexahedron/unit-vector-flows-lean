module

public import JainFirst.Floer.ConsecutiveBlockSeedTransportSupport
import all JainFirst.Floer.ConsecutiveBlockCoreCoordinates
import all JainFirst.Floer.ConsecutiveBlockSeedHamiltonian
import all JainFirst.NativeInterface.V2.HarmonicNormalizedSourceTransport
import all JainFirst.NativeInterface.V2.AffineDomainTransportCoordinates
import all JainFirst.NativeInterface.V2.AffineDomainTransportSurface

/-! Over a compact parameter neighborhood the common source support stays inside the open disc. -/

public noncomputable section

open Complex Function Metric Set TauCeti
open scoped ContDiff BigOperators

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (hn : 2 ≤ n) (d₀ : NormalizedDomain n)

local notation "A" => harmonicNormalizedSource hn d₀
local notation "Param" => (Fin (n-2) → ℝ)

private def transportedBlockCore (C : ConsecutiveMarkBlock n) (q : Param × ℂ) : ℂ :=
  blockCoreDomainCoordinate ((A).domain q.1) C ((A).discTransport q.1 q.2)

private theorem transportedBlockCore_continuousAt (C : ConsecutiveMarkBlock n) (q : Param × ℂ)
    (hq : q.1 ∈ (A).transportParameters) (hz : q.2 ∈ d₀.val.surface) :
    ContinuousAt (transportedBlockCore hn d₀ C) q := by
  let d (p : Param × ℂ) := (A).domain p.1
  let τ (p : Param × ℂ) := (A).discTransport p.1 p.2
  have hd : ContDiffAt ℝ ∞ (fun p ↦ (d p).angle) q :=
    ((harmonicNormalizedSource_angle_contDiff hn d₀).comp contDiff_fst).contDiffAt
  have hτ : ContDiffAt ℝ ∞ τ q := harmonicNormalizedSource_transport_contDiffAt hn d₀ q.1 hz
  have hy : τ q ∈ (d q).surface := (A).discTransport_mapsTo hq hz
  have hW := contDiffAt_outputHalfPlaneCoordinate (d := d) hd hτ hy
  have hX := contDiffAt_pi.mpr fun i ↦ contDiffAt_finiteCoordinate (d := d) hd i
  exact ((blockCoreCoordinate_contDiffAt C (coordinate_strictMono (d q))).comp q (hX.prodMk hW)).continuousAt

private theorem transportedBlockCore_im_zero_of_not_mem_openDisc (C : ConsecutiveMarkBlock n)
    (q : Param × ℂ) (hz : q.2 ∈ d₀.val.surface) (hOpen : q.2 ∉ openDisc) :
    (transportedBlockCore hn d₀ C q).im = 0 := by
  let w := outputHalfPlaneCoordinate d₀.val q.2
  have hNot : ¬ 0 < w.im := by
    intro h
    apply hOpen
    rw [← fromOutputHalfPlane_left d₀.val hz]
    exact (outputFrame d₀.val).interior_inv (cayley_mem_openDisc_of_im_pos h)
  have hReal : w.im = 0 := le_antisymm (le_of_not_gt hNot) (outputHalfPlaneCoordinate_im_nonneg d₀.val hz)
  have hTarget := ((A).planeTransport_im_eq_zero_iff q.1 w).2 hReal
  have hW : (outputHalfPlaneCoordinate ((A).domain q.1) ((A).discTransport q.1 q.2)).im = 0 := by
    unfold MovingAffineEnds.discTransport
    change (outputHalfPlaneCoordinate ((A).domain q.1)
      (fromOutputHalfPlane ((A).domain q.1) ((A).planeTransport q.1 w))).im = 0
    rw [fromOutputHalfPlane_right _ (le_of_eq hTarget.symm)]
    exact hTarget
  have hw : outputHalfPlaneCoordinate ((A).domain q.1) ((A).discTransport q.1 q.2) =
      ((outputHalfPlaneCoordinate ((A).domain q.1) ((A).discTransport q.1 q.2)).re : ℂ) := by
    apply Complex.ext
    · rw [ofReal_re]
    · rw [ofReal_im,hW]
  change (blockCoreCoordinate (finiteCoordinate ((A).domain q.1)) C
    (outputHalfPlaneCoordinate ((A).domain q.1) ((A).discTransport q.1 q.2))).im = 0
  rw [blockCoreCoordinate,hw,← ofReal_sub,← ofReal_div,ofReal_im]

set_option maxHeartbeats 1900000 in
/-- A single compact subset of the reference open disc contains every seed support for the
actual transported sources over any compact set of admissible parameters. -/
theorem exists_harmonicBlockSeed_compact_interior_support {Q : Set Param}
    (hQ : IsCompact Q) (hQA : Q ⊆ (A).transportParameters) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ openDisc ∧
      ∀ a ∈ Q, ∀ z ∈ d₀.val.surface, z ∉ K → ∀ {M : Type}
        (r : ℕ) (η : ℂ → M → ℂ →L[ℝ] ℝ) (x : M),
        blockSeedHamiltonian r η ((A).domain a) ((A).discTransport a z) x = 0 := by
  obtain ⟨K₀,hK₀,hK₀S,hOuter⟩ := exists_harmonicBlockSeed_compact_support hn d₀
  let S := Q ×ˢ K₀
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (hQ.prod hK₀)
  let T (C : ConsecutiveMarkBlock n) := {q : S | transportedBlockCore hn d₀ C q.1 ∈ closedBall Complex.I (1/4)}
  let proj (q : S) := q.1.2
  let K := ⋃ C, proj '' T C
  have hC (C : ConsecutiveMarkBlock n) : Continuous (fun q : S ↦ transportedBlockCore hn d₀ C q.1) := by
    apply continuous_iff_continuousAt.mpr
    intro q
    have hVal : ContinuousAt (Subtype.val : S → Param × ℂ) q := continuous_subtype_val.continuousAt
    exact (transportedBlockCore_continuousAt hn d₀ C q.1 (hQA q.2.1) (hK₀S q.2.2)).comp hVal
  have hClosed (C : ConsecutiveMarkBlock n) : IsClosed (T C) := isClosed_closedBall.preimage (hC C)
  refine ⟨K,isCompact_iUnion (fun C ↦ (hClosed C).isCompact.image
    (continuous_snd.comp continuous_subtype_val)),?_ ,?_⟩
  · intro z hz
    by_contra hOpen
    obtain ⟨C,hz⟩ := mem_iUnion.mp hz
    obtain ⟨q,hq,rfl⟩ := hz
    have him := transportedBlockCore_im_zero_of_not_mem_openDisc hn d₀ C q.1 (hK₀S q.2.2) hOpen
    have hNorm := Complex.abs_im_le_norm (transportedBlockCore hn d₀ C q.1 - Complex.I)
    rw [sub_im,I_im,him,zero_sub,abs_neg,abs_one] at hNorm
    have hLt : ‖transportedBlockCore hn d₀ C q.1 - Complex.I‖ ≤ 1/4 :=
      by simpa only [dist_eq_norm] using mem_closedBall.mp hq
    linarith
  · intro a ha z hz hOut M r η x
    by_cases hzK : z ∈ K₀
    · have hB (C : ConsecutiveMarkBlock n) :
          blockCoreBump (blockCoreDomainCoordinate ((A).domain a) C ((A).discTransport a z)) = 0 := by
        by_contra h
        have hc : transportedBlockCore hn d₀ C (a,z) ∈ closedBall Complex.I (1/4) :=
          mem_closedBall.mpr (by rw [dist_eq_norm]; exact (blockCoreBump_support h).le)
        exact hOut (mem_iUnion.mpr ⟨C,⟨⟨(a,z),ha,hzK⟩,hc,rfl⟩⟩)
      simp only [blockSeedHamiltonian,hB,mul_zero,zero_smul,Finset.sum_const_zero,smul_zero]
    · exact hOuter a z hz hzK r η x

theorem exists_harmonicBlockSeed_compact_interior_near_center :
    ∃ ε > 0, ∃ K : Set ℂ, IsCompact K ∧ K ⊆ openDisc ∧
      ∀ a ∈ ball (harmonicNormalizedSourceCenter hn d₀) ε, ∀ z ∈ d₀.val.surface, z ∉ K →
        ∀ {M : Type} (r : ℕ) (η : ℂ → M → ℂ →L[ℝ] ℝ) (x : M),
          blockSeedHamiltonian r η ((A).domain a) ((A).discTransport a z) x = 0 := by
  obtain ⟨δ,hδ,hA⟩ := Metric.mem_nhds_iff.mp ((harmonicNormalizedSource_isOpen hn d₀).mem_nhds
    (harmonicNormalizedSource_center_mem hn d₀))
  obtain ⟨K,hK,hD,hOff⟩ := exists_harmonicBlockSeed_compact_interior_support hn d₀
    (isCompact_closedBall (x := harmonicNormalizedSourceCenter hn d₀) (r := δ/2))
    ((closedBall_subset_ball (half_lt_self hδ)).trans hA)
  exact ⟨δ/2,half_pos hδ,K,hK,hD,fun a ha ↦ hOff a (ball_subset_closedBall ha)⟩

end JainFirst.NativeInterface.V2
