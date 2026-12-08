module

public import JainFirst.Unconditional.ContinuationBubbles.FootprintSeparation
public import JainFirst.StableExtraction3PlaneRescaling
public import JainFirst.StripBubble4Area
import all JainFirst.StripBubble2Separation

/-! A child normalized inside a parent bubble chart is still an affine
chart of the original sequence. The original horizontal shift occurs once;
the signed scales compose, and a finite attachment is separated from each
trimmed parent test window. Nothing here identifies an attaching point at
infinity with a parent value. -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open StableExtraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

/-- A parent-local centre in the starting original source, including the
already specified horizontal shift of that sequence level. -/
def descendantCentre (shift : ℝ) (c : ℂ) (r : ℝ) (b : ℂ) : ℂ :=
  planeRescale ((shift : ℂ) + c) r b

/-- Exact pointwise affine composition, including the one original shift. -/
theorem descendant_affine_comp (shift : ℝ) (c b : ℂ) (r s : ℝ) (z : ℂ) :
    planeRescale ((shift : ℂ) + c) r (planeRescale b s z) =
      planeRescale (descendantCentre shift c r b) (r * s) z := by
  simp only [descendantCentre,planeRescale,Complex.real_smul,Complex.ofReal_mul]
  ring

/-- In the original parent coordinate, the lifted centre is exactly the
specified child centre, with no limiting error. -/
theorem descendant_centre_readback (shift : ℝ) (c b : ℂ) {r : ℝ} (hr : r ≠ 0) :
    (descendantCentre shift c r b - ((shift : ℂ) + c)) / (r : ℂ) = b := by
  have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  simp only [descendantCentre,planeRescale,Complex.real_smul]
  field_simp
  ring

/-- A real attachment on a boundary chart retains the same original
boundary. The upper rotation remains negative, not an absolute scale. -/
theorem descendant_boundary_affine_comp (upper : Bool) (shift base localCentre r s : ℝ)
    (z : ℂ) :
    StripCompactness.boundaryAffine upper (shift + base) r (planeRescale (localCentre : ℂ) s z) =
      StripCompactness.boundaryAffine upper
        (shift + base + (if upper then -r else r) * localCentre) (r * s) z := by
  cases upper <;>
    simp only [StripCompactness.boundaryAffine, Bool.false_eq_true, ↓reduceIte,
      planeRescale,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_neg] <;>
    ring

/-- The square is the actual real Jacobian, for either orientation of a
signed real complex-affine dilation. This uses the original density. -/
def affineDensityPullback (c : ℂ) (r : ℝ) (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  r ^ 2 * f (planeRescale c r z)

theorem descendant_affine_density (shift : ℝ) (c b : ℂ) (r s : ℝ) (f : ℂ → ℝ) :
    affineDensityPullback b s (affineDensityPullback ((shift : ℂ) + c) r f) =
      affineDensityPullback (descendantCentre shift c r b) (r * s) f := by
  funext z
  rw [affineDensityPullback,affineDensityPullback,affineDensityPullback,
    descendant_affine_comp]
  ring

/-- Exact energy measure on the original child footprint. Pulling back
twice yields one Jacobian for the product scale, not an extra charge. -/
theorem descendant_affine_mass (shift : ℝ) (c b : ℂ) {r s : ℝ}
    (hr : r ≠ 0) (hs : s ≠ 0) {B : Set ℂ} (hB : MeasurableSet B) (f : ℂ → ℝ) :
    (∫ z in affineFootprint (descendantCentre shift c r b) (r * s) B, f z) =
      ∫ z in B, affineDensityPullback b s (affineDensityPullback ((shift : ℂ) + c) r f) z := by
  rw [descendant_affine_density]
  exact (by
    simpa only [affineFootprint,StripCompactness.affineFootprint,affineDensityPullback,
      planeRescale,Complex.real_smul] using
      StripCompactness.integral_affineFootprint hB (descendantCentre shift c r b)
        (mul_ne_zero hr hs) f)

/-- The parent's subsequence is refined, never restarted. The prescribed
finite child attach coordinate and vanishing relative scale give disjoint
actual supports for any bounded child test and trimmed parent test. -/
theorem descendant_affine_footprints_separated
    {σ : ℕ → ℕ} (hσ : StrictMono σ)
    {shift : ℕ → ℝ} {c b : ℕ → ℂ} {r s : ℕ → ℝ}
    (hr : ∀ᶠ n in atTop, r n ≠ 0) {p : ℂ} (hb : Tendsto b atTop (𝓝 p))
    (hs : Tendsto s atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ)
    {A B : Set ℂ} (hA : Disjoint A (ball p δ)) (hB : Bornology.IsBounded B) :
    ∀ᶠ n in atTop, Disjoint
      (affineFootprint ((shift (σ n) : ℂ) + c (σ n)) (r (σ n)) A)
      (affineFootprint (descendantCentre (shift (σ n)) (c (σ n)) (r (σ n)) (b n))
        (r (σ n) * s n) B) := by
  have hr' : ∀ᶠ n in atTop, r (σ n) ≠ 0 := hσ.tendsto_atTop.eventually hr
  apply affineFootprint_disjoint_child_eventually hδ hA hB hr'
  · apply hb.congr'
    filter_upwards [hr'] with n hn
    exact (descendant_centre_readback (shift (σ n)) (c (σ n)) (b n) hn).symm
  · apply hs.congr'
    filter_upwards [hr'] with n hn
    exact (mul_div_cancel_left₀ (s n) hn).symm

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.descendant_affine_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.descendant_affine_comp

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.descendant_centre_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.descendant_centre_readback

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.descendant_boundary_affine_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.descendant_boundary_affine_comp

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.descendant_affine_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.descendant_affine_density

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.descendant_affine_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.descendant_affine_mass

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.descendant_affine_footprints_separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.descendant_affine_footprints_separated
