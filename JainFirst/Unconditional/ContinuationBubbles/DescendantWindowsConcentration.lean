module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantWindows
public import JainFirst.Unconditional.ContinuationBubbles.FootprintBudget
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNativeReadout
import all JainFirst.StripBubble2Separation

/-! Positive parent-coordinate concentration at a finite attaching point
gives a shrinking child seed carrying the very same mass on the original
sequence. This does not assert a normalized bubble, convergence near
infinity, or vanishing energy on the intervening neck. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StableExtraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

private theorem affineFootprint_ball_one (p : ℂ) {r : ℝ} (hr : 0 < r) :
    affineFootprint p r (ball 0 1) = ball p r := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  ext q
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [mem_ball,dist_zero_right] at hz
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hr]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hz hr
  · intro hq
    refine ⟨(q-p)/(r : ℂ),?_,?_⟩
    · rw [mem_ball,dist_zero_right,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hr,
        div_lt_iff₀ hr,one_mul]
      rwa [mem_ball,dist_eq_norm] at hq
    · change p + (r : ℂ) * ((q-p)/(r : ℂ)) = q
      field_simp
      ring

/-- An actual mass concentration in the parent coordinate at a finite
point yields a strict further subsequence and shrinking relative radii.
The positively charged child seed is lifted to the original source,
including the original shift, and is separated from the trimmed parent. -/
theorem descendant_seed_of_parent_concentration
    {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (e : ℕ → ℂ → ℝ) (shift : ℕ → ℝ) (c : ℕ → ℂ) {r : ℕ → ℝ}
    (hr : ∀ n, r n ≠ 0) (p : ℂ) {η : ℝ}
    (hMass : ∀ d > 0, ∀ᶠ n in atTop,
      η ≤ ∫ z in ball p d, affineDensityPullback ((shift n : ℂ) + c n) (r n) (e (σ n)) z) :
    ∃ (τ : ℕ → ℕ) (s : ℕ → ℝ), StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
      (∀ n, 0 < s n) ∧ Tendsto s atTop (𝓝 0) ∧
      (∀ n, η ≤ ∫ z in
        affineFootprint (descendantCentre (shift (τ n)) (c (τ n)) (r (τ n)) p)
          (r (τ n) * s n) (ball 0 1), e (σ (τ n)) z) ∧
      ∀ {A : Set ℂ} {d : ℝ}, 0 < d → Disjoint A (ball p d) →
        ∀ᶠ n in atTop, Disjoint
          (affineFootprint ((shift (τ n) : ℂ) + c (τ n)) (r (τ n)) A)
          (affineFootprint (descendantCentre (shift (τ n)) (c (τ n)) (r (τ n)) p)
            (r (τ n) * s n) (ball 0 1)) := by
  let s (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hs (n : ℕ) : 0 < s n := by dsimp [s]; positivity
  have hs₀ : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨τ,hτ,h⟩ := extraction_forall_of_eventually (fun n ↦ hMass (s n) (hs n))
  refine ⟨τ,s,hτ,hσ.comp hτ,hs,hs₀,?_,?_⟩
  · intro n
    rw [descendant_affine_mass (shift (τ n)) (c (τ n)) p (hr (τ n))
      (hs n).ne' isOpen_ball.measurableSet]
    have hm := StripCompactness.integral_affineFootprint
      (K := ball (0 : ℂ) 1) isOpen_ball.measurableSet p (hs n).ne'
      (affineDensityPullback ((shift (τ n) : ℂ) + c (τ n)) (r (τ n)) (e (σ (τ n))))
    have heq : (∫ z in affineFootprint p (s n) (ball 0 1),
        affineDensityPullback ((shift (τ n) : ℂ) + c (τ n)) (r (τ n)) (e (σ (τ n))) z) =
        ∫ z in ball 0 1, affineDensityPullback p (s n)
          (affineDensityPullback ((shift (τ n) : ℂ) + c (τ n)) (r (τ n)) (e (σ (τ n)))) z := by
      simpa only [affineFootprint,StripCompactness.affineFootprint,affineDensityPullback,
        planeRescale,Complex.real_smul] using hm
    rw [← heq,affineFootprint_ball_one p (hs n)]
    exact h n
  · intro A d hd hA
    exact descendant_affine_footprints_separated hτ (Eventually.of_forall hr)
      tendsto_const_nhds hs₀ hd hA isBounded_ball

variable {X H M : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

/-- Read exactly the original native energy on a descendant's physical
source footprint. The zero extension in the complex chart simply clips
back to the original open strip, including when the parent was boundary. -/
theorem descendant_native_window_energy
    (u : ContinuationStrip D lower upper input output)
    (shift : ℝ) (c b : ℂ) {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0)
    {B : Set ℂ} (hB : MeasurableSet B) :
    (∫ q in physicalBubbleFootprint (descendantCentre shift c r b) (r*s) B ∩ openStrip,
      continuationDensity D u.map q) =
      ∫ z in B, affineDensityPullback b s
        (affineDensityPullback ((shift : ℂ) + c) r (continuationBubbleComplexDensity u)) z := by
  rw [← continuationBubbleComplexDensity_integral u]
  rw [physicalBubbleFootprint,Set.preimage_image_eq _ equivRealProdCLM.injective]
  exact descendant_affine_mass shift c b hr hs hB (continuationBubbleComplexDensity u)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.descendant_seed_of_parent_concentration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.descendant_seed_of_parent_concentration

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.descendant_native_window_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.descendant_native_window_energy
