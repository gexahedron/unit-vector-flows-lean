module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckAttachmentEstimate
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassBands
public import JainFirst.StripBubble2Separation
public import JainFirst.StableExtraction3PlaneRescaling
import all JainFirst.StripBubble2Separation
import Mathlib.Topology.MetricSpace.Thickening

/-! Fixed old paid cores may extend to the inner and outer charts or
to finitely many genuine nonzero points of the intermediate lens.
These actual radial and pointwise envelopes imply exactly the clean
signed tests required by the paid boundary bypass. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
namespace JainFirst.Unconditional.ContinuationBubbles

open StripCompactness StableExtraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

local notation "HP" => boundaryHalfPlane

/-- The old core is allowed to retain all its represented mass.
Only the two clean signed bands and compact affine tests off the
collapsed old points are required to avoid it. -/
theorem native_boundary_neck_fixed_core_fences_of_actual_old_envelopes
    {c : ℕ → ℂ} (hc : ∀ n, (c n).im = 0)
    {ε d ρ : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hd : ∀ n, 0 < d n) (hρ : ∀ n, 0 < ρ n)
    (hI : Tendsto (fun n ↦ ε n/d n) atTop (𝓝 0))
    (hO : Tendsto (fun n ↦ d n/ρ n) atTop (𝓝 0))
    {allowed : ℕ → Set ℂ} {core : ℕ → ℕ → Set ℂ}
    {μ : ℝ} (hμ : 0 < μ) (hAllowed : ∀ᶠ n in atTop, HP ∩ ball (c n) (μ*ρ n) ⊆ allowed n)
    (F : Finset ℂ)
    (hOld : ∀ k, ∃ α l u γ : ℝ, 0 < l ∧ 0 < γ ∧ ∀ r > 0,
      ∀ᶠ n in atTop, ∀ z ∈ core k n,
        ‖z-c n‖ ≤ α*ε n ∨
        (l*d n ≤ ‖z-c n‖ ∧ ‖z-c n‖ ≤ u*d n ∧
          ∃ w : ℂ, z = planeRescale (c n) (d n) w ∧ ∃ f ∈ F, dist w f < r) ∨
        γ*ρ n ≤ ‖z-c n‖) :
    (∀ T : Set ℂ, IsCompact T → T ⊆ HP \ (↑(insert 0 F) : Set ℂ) →
      (∀ᶠ n in atTop, StripCompactness.affineFootprint (c n) (d n) T ⊆ allowed n) ∧
      (∀ k, ∀ᶠ n in atTop, Disjoint (StripCompactness.affineFootprint (c n) (d n) T) (core k n))) ∧
    (∀ k, ∃ a₀ b₀ : ℝ, 0 < b₀ ∧ ∀ a ≥ a₀, ∀ b ∈ Ioo 0 b₀,
      (∀ᶠ n in atTop, boundaryNeckHalfAnnulus (c n) (ε n*a/2) (2*(d n*b)) ⊆ allowed n) ∧
      (∀ᶠ n in atTop, Disjoint (boundaryNeckHalfAnnulus (c n) (ε n*a/2) (2*(d n*b))) (core k n))) ∧
    (∀ k, ∃ a₀ b₀ : ℝ, 0 < b₀ ∧ ∀ a ≥ a₀, ∀ b ∈ Ioo 0 b₀,
      (∀ᶠ n in atTop, boundaryNeckHalfAnnulus (c n) (d n*a/2) (2*(ρ n*b)) ⊆ allowed n) ∧
      (∀ᶠ n in atTop, Disjoint (boundaryNeckHalfAnnulus (c n) (d n*a/2) (2*(ρ n*b))) (core k n))) := by
  classical
  let F₀ := insert (0:ℂ) F
  let a (n : ℕ) := planeRescale (c n) (d n)
  have hNorm (n : ℕ) (w : ℂ) : ‖a n w-c n‖ = d n*‖w‖ := by
    simp [a,planeRescale,Real.norm_eq_abs,abs_of_pos (hd n)]
  have hHP (n : ℕ) : MapsTo (a n) HP HP := by
    intro w hw
    change 0 ≤ (a n w).im
    simp only [a,planeRescale,add_im,hc,Complex.smul_im,smul_eq_mul,zero_add]
    exact mul_nonneg (hd n).le hw
  have hInj (n : ℕ) : Injective (a n) := fun x y h ↦ by
    change c n+d n • x = c n+d n • y at h
    exact smul_right_injective ℂ (hd n).ne' (add_left_cancel h)
  have hεd : ∀ᶠ n in atTop, ε n ≤ d n :=
    (hI.eventually (gt_mem_nhds one_pos)).mono fun n hn ↦ by
      simpa only [one_mul] using ((div_lt_iff₀ (hd n)).1 hn).le
  have hdρ : ∀ᶠ n in atTop, d n ≤ ρ n :=
    (hO.eventually (gt_mem_nhds one_pos)).mono fun n hn ↦ by
      simpa only [one_mul] using ((div_lt_iff₀ (hρ n)).1 hn).le
  have hBandAllowed (κ β : ℕ → ℝ) (hβ : ∀ᶠ n in atTop, β n ≤ ρ n)
      (x b : ℝ) (hb : 0 < b) (hb' : b < μ/2) :
      ∀ᶠ n in atTop, boundaryNeckHalfAnnulus (c n) (κ n*x/2) (2*(β n*b)) ⊆ allowed n := by
    filter_upwards [hAllowed,hβ] with n hn hβn z hz
    apply hn
    refine ⟨hz.1,mem_ball.2 ?_⟩
    rw [dist_eq_norm]
    nlinarith only [hz.2.2,mul_le_mul_of_nonneg_right hβn hb.le,
      mul_pos (hρ n) (show 0 < μ-2*b by linarith)]
  have hBand (k : ℕ) :
      ∃ a₀ b₀ : ℝ, 0 < b₀ ∧
      (∀ x ≥ a₀, ∀ b ∈ Ioo 0 b₀,
        (∀ᶠ n in atTop, boundaryNeckHalfAnnulus (c n) (ε n*x/2) (2*(d n*b)) ⊆ allowed n) ∧
        (∀ᶠ n in atTop, Disjoint (boundaryNeckHalfAnnulus (c n) (ε n*x/2) (2*(d n*b))) (core k n))) ∧
      (∀ x ≥ a₀, ∀ b ∈ Ioo 0 b₀,
        (∀ᶠ n in atTop, boundaryNeckHalfAnnulus (c n) (d n*x/2) (2*(ρ n*b)) ⊆ allowed n) ∧
        (∀ᶠ n in atTop, Disjoint (boundaryNeckHalfAnnulus (c n) (d n*x/2) (2*(ρ n*b))) (core k n))) := by
    obtain ⟨α,l,u,γ,hl,hγ,hk⟩ := hOld k
    have hEnv : ∀ (_ : Unit), ∀ᶠ n in atTop, ∀ z ∈ core k n,
        ‖z-c n‖ ≤ α*ε n ∨ (l*d n ≤ ‖z-c n‖ ∧ ‖z-c n‖ ≤ u*d n) ∨ γ*ρ n ≤ ‖z-c n‖ := by
      intro _
      filter_upwards [hk 1 one_pos] with n hn z hz
      rcases hn z hz with h | ⟨hl,hu,_⟩ | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨hl,hu⟩)
      · exact Or.inr (Or.inr h)
    obtain ⟨x₀,b₀,_,hb₀,hInner,hOuter⟩ :=
      interior_neck_clean_bands_of_old_radial_envelopes (fun _ : Unit ↦ core k) c ε d ρ
        hε hd hρ hεd hdρ hl hγ hEnv
    refine ⟨x₀,min b₀ (μ/2),lt_min hb₀ (half_pos hμ),?_,?_⟩
    · intro x hx b hb
      have hb0 : b ∈ Ioo 0 b₀ := ⟨hb.1,hb.2.trans_le (min_le_left _ _)⟩
      refine ⟨hBandAllowed ε d hdρ x b hb.1 (hb.2.trans_le (min_le_right _ _)),?_⟩
      filter_upwards [hInner x hx b hb0] with n hn
      exact Set.disjoint_left.2 (fun z hz hOld ↦ hn hz.2 (mem_iUnion.2 ⟨(),hOld⟩))
    · intro x hx b hb
      have hb0 : b ∈ Ioo 0 b₀ := ⟨hb.1,hb.2.trans_le (min_le_left _ _)⟩
      refine ⟨hBandAllowed d ρ (Eventually.of_forall fun _ ↦ le_rfl) x b hb.1 (hb.2.trans_le (min_le_right _ _)),?_⟩
      filter_upwards [hOuter x hx b hb0] with n hn
      exact Set.disjoint_left.2 (fun z hz hOld ↦ hn hz.2 (mem_iUnion.2 ⟨(),hOld⟩))
  refine ⟨?_,fun k ↦ ?_,fun k ↦ ?_⟩
  · intro T hTc hT
    obtain ⟨r,hr,hClear⟩ := hTc.exists_cthickening_subset_open
      F₀.finite_toSet.isClosed.isOpen_compl (fun z hz ↦ (hT hz).2)
    obtain ⟨R,hR⟩ := hTc.isBounded.subset_closedBall (0:ℂ)
    let Mx := max R 1
    have hSize (z : ℂ) (hz : z ∈ T) : ‖z‖ ≤ Mx :=
      (mem_closedBall_zero_iff.1 (hR hz)).trans (le_max_left _ _)
    have hOuterLim : Tendsto (fun n ↦ (d n/ρ n)*Mx) atTop (𝓝 0) := by
      simpa only [zero_mul] using hO.mul_const Mx
    have hBall (γ : ℝ) (hγ : 0 < γ) :
        ∀ᶠ n in atTop, ∀ z ∈ T, ‖a n z-c n‖ < γ*ρ n := by
      filter_upwards [hOuterLim.eventually (gt_mem_nhds hγ)] with n hn z hz
      rw [show d n/ρ n*Mx = (d n*Mx)/ρ n by ring] at hn
      rw [hNorm]
      exact (mul_le_mul_of_nonneg_left (hSize z hz) (hd n).le).trans_lt ((div_lt_iff₀ (hρ n)).1 hn)
    refine ⟨?_,?_⟩
    · filter_upwards [hAllowed,hBall μ hμ] with n hn hDist
      rintro _ ⟨w,hw,rfl⟩
      apply hn
      exact ⟨hHP n (hT hw).1,mem_ball.2 (by rw [dist_eq_norm]; exact hDist w hw)⟩
    · intro k
      obtain ⟨α,l,u,γ,hl,hγ,hk⟩ := hOld k
      have hInnerLim : Tendsto (fun n ↦ α*(ε n/d n)) atTop (𝓝 0) := by
        simpa only [mul_zero] using hI.const_mul α
      filter_upwards [hk r hr,hBall γ hγ,hInnerLim.eventually (gt_mem_nhds hr)] with n hn hOut hIn
      apply Set.disjoint_left.2
      rintro _ ⟨w,hw,rfl⟩ hCore
      have hOldz := hn (a n w) hCore
      rcases hOldz with hi | ⟨_,_,z,hz,f,hfF,hfDist⟩ | ho
      · rw [show α*(ε n/d n) = (α*ε n)/d n by ring] at hIn
        rw [hNorm] at hi
        have hw' : ‖w‖ < r := by
          have h := (div_lt_iff₀ (hd n)).1 hIn
          by_contra! hle
          have hp := mul_le_mul_of_nonneg_left hle (hd n).le
          linarith only [h,hi,hp]
        have h0 : (0:ℂ) ∈ cthickening r T :=
          closedBall_subset_cthickening hw r (mem_closedBall.2 (by simpa [dist_zero_left] using hw'.le))
        exact hClear h0 (Finset.mem_insert_self _ _)
      · have hwz : w = z := hInj n hz
        have hF : f ∈ cthickening r T :=
          closedBall_subset_cthickening hw r
            (mem_closedBall.2 (by rw [dist_comm,hwz]; exact hfDist.le))
        exact hClear hF (Finset.mem_insert_of_mem hfF)
      · exact (not_lt_of_ge ho) (hOut w hw)
  · obtain ⟨a₀,b₀,hb,hIn,_⟩ := hBand k
    exact ⟨a₀,b₀,hb,hIn⟩
  · obtain ⟨a₀,b₀,hb,_,hOut⟩ := hBand k
    exact ⟨a₀,b₀,hb,hOut⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_boundary_neck_fixed_core_fences_of_actual_old_envelopes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_boundary_neck_fixed_core_fences_of_actual_old_envelopes
