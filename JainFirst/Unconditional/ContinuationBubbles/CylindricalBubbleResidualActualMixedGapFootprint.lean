module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestEmptyGapRefine
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckProbeFixedRing
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckComparableNativeAffineReadback
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentResidualReadback
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleResidualMixed

/-! The two descriptions of the outer mixed gap use the same physical
tests. Projecting the sphere centre to the signed edge only changes
the normalized centre by its clearance divided by the much larger
gap width; the exact upper half-turn does not affect the radial bound. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open ContinuationRemovable StableExtraction StripCompactness

set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm

/-- The selected signed boundary footprint has the literal original
centre and the original signed width, not the positive edge width. -/
theorem signed_mixed_boundary_ring_eq_original_footprint (top : Bool)
    (q : R2) (s : ℝ) (c : ℂ) (d : ℝ) :
    originalNeckProbeFootprint (boundarySourceAffine top q) s
      (planeRescale c d '' nativeBoundaryProbeRing) =
    physicalBubbleFootprint (LInv (boundarySourceAffine top q c)+(s:ℂ))
      (if top then -d else d) nativeBoundaryProbeRing := by
  unfold originalNeckProbeFootprint physicalBubbleFootprint affineFootprint
  simp only [image_image]
  apply congrArg (fun h : ℂ → R2 ↦ h '' nativeBoundaryProbeRing)
  funext z
  have h := congrFun (boundarySourceAffine_comp_planeRescale top q c d) z
  simp only [Function.comp_apply] at h
  have hs : L (s:ℂ) = (s,0) := by
    ext <;> simp [Complex.equivRealProdCLM_apply]
  rw [h,← hs,← map_add]
  apply congrArg L
  simp only [planeRescale,Complex.real_smul]
  abel

/-- Useful fixed compact test on the sphere-centred side. It is
strictly off zero, with enough slack to contain the signed ring whose
centre drifts by an amount negligible relative to the width. -/
def mixedOuterEnlargedProbeRing : Set ℂ :=
  closedBall (0:ℂ) 2 \ ball 0 (1/4)

theorem mixedOuterEnlargedProbeRing_compact : IsCompact mixedOuterEnlargedProbeRing :=
  (isCompact_closedBall _ _).diff isOpen_ball

theorem mixedOuterEnlargedProbeRing_off_zero : (0 : ℂ) ∉ mixedOuterEnlargedProbeRing := by
  intro h
  exact h.2 (mem_ball_self (by norm_num))

/-- Eventually the actual signed ring sits in an original compact
sphere-centred test with the same positive radius. This statement
does not transfer, replace, or make up any energy. -/
theorem signed_mixed_outer_footprint_subset_enlarged
    (top : Bool) {c c' : ℕ → ℂ} {d : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hDrift : Tendsto (fun n ↦ (c' n-c n)/(d n:ℂ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      physicalBubbleFootprint (c' n) (if top then -d n else d n) nativeBoundaryProbeRing ⊆
        physicalBubbleFootprint (c n) (d n) mixedOuterEnlargedProbeRing := by
  let χ : ℝ := if top then -1 else 1
  have hχ : |χ| = 1 := by cases top <;> norm_num [χ]
  have hSign (n : ℕ) : (if top then -d n else d n) = d n*χ := by cases top <;> simp [χ]
  have hSmall := hDrift.norm
  rw [norm_zero] at hSmall
  filter_upwards [hSmall.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with n hn
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  let v : ℂ := (c' n-c n)/(d n:ℂ)
  let w : ℂ := (χ:ℂ)*z+v
  have hW : ‖(χ:ℂ)*z‖ = ‖z‖ := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,hχ,one_mul]
  have hzlo : (1/2:ℝ) ≤ ‖z‖ := le_of_not_gt (fun h ↦ hz.2.2 (mem_ball_zero_iff.2 h))
  have hzhi : ‖z‖ ≤ (3/2:ℝ) := mem_closedBall_zero_iff.1 hz.2.1
  have hv : ‖v‖ < (1/4:ℝ) := hn
  have hi : ‖w‖ ≤ 2 := (norm_add_le _ _).trans (by linarith only [hW,hzhi,hv])
  have hlo : (1/4:ℝ) ≤ ‖w‖ := by
    have h := norm_sub_le (w) v
    change ‖w-v‖ ≤ ‖w‖+‖v‖ at h
    rw [show w-v = (χ:ℂ)*z by dsimp [w]; abel,hW] at h
    linarith only [h,hzlo,hv]
  have hWm : w ∈ mixedOuterEnlargedProbeRing :=
    ⟨mem_closedBall_zero_iff.2 hi,fun h ↦ (not_lt_of_ge hlo) (mem_ball_zero_iff.1 h)⟩
  refine ⟨_,⟨w,hWm,?_⟩,rfl⟩
  have hnz : (d n:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hd n).ne'
  simp only [hSign,Complex.ofReal_mul,w,v,mul_add]
  rw [mul_comm (d n:ℂ) ((c' n-c n)/(d n:ℂ)),div_mul_cancel₀ _ hnz]
  ring

/-- In a true empty gap, the actual signed boundary ring is disjoint
from each fixed old core, on one common refinement. The finite family
and selected old centres are unchanged, and the drift is that of the
physical projected centre, not an arbitrary new anchor. -/
theorem signed_mixed_boundary_ring_avoids_packed_old_cores
    {J : Type*} [Fintype J] (top : Bool)
    (c : J → ℕ → ℂ) (r : J → ℕ → ℝ) (S : J → Set ℂ) (Z : J → Finset ℂ)
    (inner : J) {d floor : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hNZ : ∀ j, ∀ᶠ n in atTop, r j n ≠ 0) (hS : ∀ j, IsClosed (S j))
    (hInner : Tendsto (fun n ↦ r inner n/d n) atTop (𝓝 0))
    (hPair : ∀ j, inner ≠ j → BubbleChartPair c r Z inner j)
    (hAd : ∀ j, NativeAffineParent c r Z inner j →
      Tendsto (fun n ↦ d n/r j n) atTop (𝓝 0))
    (hFloor : RadialBelow floor d)
    (hGap : ∀ j, RadialBelow (nativeRadialDistance c inner j floor) d ∨
      RadialBelow d (nativeRadialDistance c inner j floor))
    {c' : ℕ → ℂ}
    (hDrift : Tendsto (fun n ↦ (c' n-c inner n)/(d n:ℂ)) atTop (𝓝 0)) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ m : ℕ, ∀ᶠ n in atTop,
      Disjoint (physicalBubbleFootprint (c' (τ n)) (if top then -d (τ n) else d (τ n)) nativeBoundaryProbeRing)
        (⋃ j, physicalBubbleFootprint (c j (τ n)) (r j (τ n)) (trimmedBubbleDomain (S j) (Z j) m)) := by
  obtain ⟨τ,hτ,hAvoid⟩ :=
    native_empty_gap_old_trim_avoidance_of_eventual_width c r S Z inner hd hNZ hS hInner
      hPair hAd hFloor hGap
  refine ⟨τ,hτ,fun m ↦ ?_⟩
  filter_upwards [hτ.tendsto_atTop.eventually
    (signed_mixed_outer_footprint_subset_enlarged top hd hDrift),
    hAvoid _ mixedOuterEnlargedProbeRing_compact mixedOuterEnlargedProbeRing_off_zero m]
    with n hs ha
  exact ha.mono_left hs

/-- In the actual outer mixed leg the centre drift is forced by the
literal clearance and goes to zero relative to each larger strict
gap scale. No approximation of the original source equation is used. -/
theorem signed_mixed_projected_centre_negligible
    (top : Bool) (shift : ℕ → ℝ) {c : ℕ → ℂ} {d r : ℕ → ℝ}
    (hd : ∀ n, 0 < d n)
    (hClear : ∀ᶠ n in atTop, d n = cylindricalSphereClearance top (c n))
    (hRatio : Tendsto (fun n ↦ d n/r n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (cylindricalComparableCentre top shift c n -
      ((shift n : ℂ)+c n))/(r n:ℂ)) atTop (𝓝 0) := by
  have h := cylindrical_comparable_disc_offset top shift hd hClear
  have hR : Tendsto (fun n ↦ (d n:ℂ)/(r n:ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero, Complex.ofReal_div] using
      (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hRatio
  have hM := h.mul hR
  rw [mul_zero] at hM
  refine hM.congr fun n ↦ ?_
  rw [div_mul_div_comm,mul_comm (d n:ℂ) (r n:ℂ),
    mul_div_mul_right _ _ (Complex.ofReal_ne_zero.2 (hd n).ne')]

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.signed_mixed_boundary_ring_eq_original_footprint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.signed_mixed_boundary_ring_eq_original_footprint

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.signed_mixed_outer_footprint_subset_enlarged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.signed_mixed_outer_footprint_subset_enlarged

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.signed_mixed_boundary_ring_avoids_packed_old_cores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.signed_mixed_boundary_ring_avoids_packed_old_cores

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.signed_mixed_projected_centre_negligible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.signed_mixed_projected_centre_negligible
