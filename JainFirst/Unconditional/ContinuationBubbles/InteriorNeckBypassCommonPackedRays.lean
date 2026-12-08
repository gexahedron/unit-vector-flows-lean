module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassCommonParentRay
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassCommonParentClock
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassCommonPackedChildRay
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassPackedRays
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleOrderedGhostDiscClearance

/-! Opposite ends of an actual packed interior neck, with the original
filled parent value and the original sphere point at infinity. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ}
  {D' : ContinuationData form} {p : ℝ × ℝ} {lo hi K : Set M}
  {v : ℂ → M} {c d : ℕ → ℂ} {ρ r : ℕ → ℝ} {Z : Finset ℂ}

local notation "L" => Complex.equivRealProdCLM

/-- The selected physical outer ray really converges to the filled
parent at its exact attachment coordinate: continuity is supplied by
the already packed sphere or disc, not by convergence at a puncture. -/
theorem packed_interior_parent_fractional_ray_to_filled_mark {S : Set ℂ}
    (T : FrozenPayloadOnChart D' p lo hi K v S)
    (h : NativePhysicalAffineMapReadback u σ d r v S Z)
    (hr : ∀ᶠ n in atTop,r n ≠ 0) (s : ℕ → ℝ) {z : ℂ} {a : ℝ}
    (ha : a ≠ 0) (hz : z ∈ interior S)
    (hCenter : Tendsto (fun n ↦ (c n-d n)/(r n : ℂ)) atTop (𝓝 z))
    (hRatio : Tendsto (fun n ↦ ρ n/r n) atTop (𝓝 a)) :
    Tendsto (fun t : ℝ ↦ v (z+((a*t : ℝ) : ℂ))) (𝓝[>] 0) (𝓝 (v z)) ∧
    ∃ b > 0, ∀ t ∈ Ioo (0 : ℝ) b,
      Tendsto (fun n ↦ selectedBubbleWindowMap u σ s n
        (L (c n-(s n : ℂ)+((ρ n*t : ℝ) : ℂ))))
        atTop (𝓝 (v (z+((a*t : ℝ) : ℂ)))) := by
  obtain ⟨hAt,b,hb,hRay⟩ := h.exists_original_fractional_parent_ray_at_interior hr ha hz
    (T.continuousOn_affine z (interior_subset hz)) hCenter hRatio
  exact ⟨hAt,b,hb,fun t ht ↦ native_original_width_ray_read_at_selected_clock s (hRay t ht)⟩

/-- For a sphere attached strictly inside an actual retained disc, any
positive fraction no larger than half the height of the disc mark
gives both true open-strip clearance and the literal packed parent
ray. Upper-edge orientations really use the negative fraction. -/
theorem packed_interior_parent_disc_fixed_fraction_readback {S : Set ℂ}
    (T : FrozenPayloadOnChart D' p lo hi K v S)
    (h : NativePhysicalAffineMapReadback u σ d r v S Z)
    (hShape : NativePhysicalChartShape d r S) {top : Bool} (he : hShape.edge = some top)
    (hr₀ : Tendsto r atTop (𝓝 0)) (s : ℕ → ℝ) {z : ℂ}
    (hz : 0 < z.im) (hCenter : Tendsto (fun n ↦ (c n-d n)/(r n : ℂ)) atTop (𝓝 z))
    {b : ℝ} (hb : 0 < b) (hbH : b ≤ z.im/2) :
    let ρ (n : ℕ) := b*|r n|
    let a := if top then -b else b
    (∀ᶠ n in atTop, ball (c n-(s n:ℂ)) (ρ n) ⊆ (Complex.im ⁻¹' Ioo (0:ℝ) 1)) ∧
    Tendsto (fun t : ℝ ↦ v (z+((a*t:ℝ):ℂ))) (𝓝[>] 0) (𝓝 (v z)) ∧
    ∃ rParent > 0, ∀ t ∈ Ioo (0:ℝ) rParent,
      Tendsto (fun n ↦ selectedBubbleWindowMap u σ s n
        (L (c n-(s n:ℂ)+((ρ n*t:ℝ):ℂ)))) atTop (𝓝 (v (z+((a*t:ℝ):ℂ)))) := by
  let ρ (n : ℕ) := b*|r n|
  let a := if top then -b else b
  have hNZ : ∀ᶠ n in atTop, r n ≠ 0 := by
    filter_upwards [hShape.signedEdge top he] with n hn
    cases top
    · exact ne_of_gt hn
    · exact ne_of_lt hn
  have ha : a ≠ 0 := by
    cases top
    · exact hb.ne'
    · exact neg_ne_zero.2 hb.ne'
  have hRatio : Tendsto (fun n ↦ ρ n/r n) atTop (𝓝 a) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hShape.signedEdge top he] with n hn
    cases top
    · change b = b*|r n|/r n
      rw [abs_of_pos hn,mul_div_cancel_right₀ _ (ne_of_gt hn)]
    · change -b = b*|r n|/r n
      rw [abs_of_neg hn, mul_neg,neg_div,mul_div_cancel_right₀ _ (ne_of_lt hn)]
  have hDom : S = boundaryHalfPlane := by
    simpa only [he,compactRootDomain] using hShape.domain_eq
  have hzi : z ∈ interior S := by
    rw [hDom,mem_interior_iff_mem_nhds]
    have hN : (Complex.im ⁻¹' Ioi 0) ∈ 𝓝 z :=
      (isOpen_Ioi.preimage Complex.continuous_im).mem_nhds hz
    exact Filter.mem_of_superset hN (fun _ hx ↦ le_of_lt hx)
  have hClear := compact_interior_ghost_shifted_outer_clearance_of_disc_parent
    hShape he hCenter hz hr₀ s (ρ := ρ)
    (Eventually.of_forall fun n ↦ mul_le_mul_of_nonneg_right hbH (abs_nonneg _))
  exact ⟨hClear,packed_interior_parent_fractional_ray_to_filled_mark T h hNZ s ha hzi hCenter hRatio⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.packed_interior_parent_fractional_ray_to_filled_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.packed_interior_parent_fractional_ray_to_filled_mark

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.packed_interior_parent_disc_fixed_fraction_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.packed_interior_parent_disc_fixed_fraction_readback
