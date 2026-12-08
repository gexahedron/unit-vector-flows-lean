module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckWindowsAncestor
import all JainFirst.StripBubble2Separation
import all JainFirst.StripCompactnessRescaling

/-! A finite attachment kicked out of an intermediate neck is a true
concentration of the same native density in its ancestor chart. The
ancestor disk is measured using its literal signed original affine map,
and the child charge is never duplicated. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StableExtraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000

private theorem signed_affine_readback_dist (a x q : ℂ) {r : ℝ} (hr : r ≠ 0) :
    dist ((x-a)/(r : ℂ)) q = dist x (planeRescale a r q) / |r| := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  rw [dist_eq_norm,dist_eq_norm,← Real.norm_eq_abs,← Complex.norm_real,← norm_div]
  congr 1
  simp only [planeRescale,Complex.real_smul]
  field_simp
  ring

private theorem signed_native_affineFootprint_ball (a q : ℂ) {r : ℝ} (hr : r ≠ 0) (s : ℝ) :
    affineFootprint a r (ball q s) = ball (planeRescale a r q) (|r| *s) := by
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hread (x : ℂ) : planeRescale a r ((x-a)/(r : ℂ)) = x := by
    simp only [planeRescale,Complex.real_smul]
    field_simp
    ring
  have hret (z : ℂ) : (planeRescale a r z-a)/(r : ℂ) = z := by
    simpa only [descendantCentre,Complex.ofReal_zero,zero_add] using descendant_centre_readback 0 a z hr
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    change planeRescale a r z ∈ ball (planeRescale a r q) (|r| *s)
    rw [mem_ball, mul_comm |r|, ← div_lt_iff₀ (abs_pos.2 hr),
      ← signed_affine_readback_dist a _ q hr, hret]
    exact mem_ball.1 hz
  · intro hx
    refine ⟨(x-a)/(r : ℂ),?_,?_⟩
    · rw [mem_ball,signed_affine_readback_dist a x q hr,div_lt_iff₀ (abs_pos.2 hr)]
      simpa only [mem_ball,mul_comm |r|] using hx
    · simpa only [planeRescale,Complex.real_smul] using hread x

variable {X H M : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

/-- Finite ancestor incidence of a genuinely charged neck seed supplies
positive original mass in every fixed ancestor-coordinate neighborhood
of that exact point. Signed upper rotations need no change of measure. -/
theorem native_neck_finite_ancestor_is_concentration
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ)
    {a x : ℕ → ℂ} {r ρ : ℕ → ℝ} (hr : ∀ n, r n ≠ 0)
    {q : ℂ} (hx : Tendsto (fun n ↦ (x n-a n)/(r n : ℂ)) atTop (𝓝 q))
    (hρ : Tendsto (fun n ↦ ρ n / |r n|) atTop (𝓝 0))
    {η : ℝ}
    (hMass : ∀ n, η ≤ ∫ z in ball (x n) (ρ n), continuationBubbleComplexDensity (u (σ n)) z) :
    ∀ s > 0, ∀ᶠ n in atTop, η ≤ ∫ z in ball q s,
      affineDensityPullback (a n) (r n) (continuationBubbleComplexDensity (u (σ n))) z := by
  intro s hs
  filter_upwards [hρ.eventually (gt_mem_nhds (by positivity : 0 < s/2)),
    hx.eventually (ball_mem_nhds q (by positivity : 0 < s/2))] with n hρn hxn
  have hρn' := (div_lt_iff₀ (abs_pos.2 (hr n))).1 hρn
  have hxn' : dist (x n) (planeRescale (a n) (r n) q) < (s/2) * |r n| := by
    apply (div_lt_iff₀ (abs_pos.2 (hr n))).1
    rwa [← signed_affine_readback_dist (a n) (x n) q (hr n)]
  have hBall : ball (x n) (ρ n) ⊆ ball (planeRescale (a n) (r n) q) (|r n| *s) :=
    ball_subset_ball' (by linarith [mul_comm |r n| s])
  let f := continuationBubbleComplexDensity (u (σ n))
  have hM : (∫ z in ball (x n) (ρ n), f z) ≤
      ∫ z in ball (planeRescale (a n) (r n) q) (|r n| *s), f z :=
    setIntegral_mono_set (continuationBubbleComplexDensity_integrable (u (σ n))).integrableOn
      (ae_restrict_of_forall_mem isOpen_ball.measurableSet
        (fun z _ ↦ continuationBubbleComplexDensity_nonneg (u (σ n)) z)) hBall.eventuallySubset
  have hEq : (∫ z in ball (planeRescale (a n) (r n) q) (|r n| *s), f z) =
      ∫ z in ball q s, affineDensityPullback (a n) (r n) f z := by
    rw [← signed_native_affineFootprint_ball (a n) q (hr n)]
    simpa only [affineFootprint,StripCompactness.affineFootprint,
      affineDensityPullback,planeRescale,Complex.real_smul] using
      StripCompactness.integral_affineFootprint (K := ball q s) isOpen_ball.measurableSet
        (a n) (hr n) f
  exact (hMass n).trans (hM.trans_eq hEq)

/-- When the ancestor's declared finite exceptional set already has the
threshold small-energy property, this positively charged finite
attachment is actually one of those declared points. -/
theorem native_neck_finite_ancestor_mem_declared_concentrations
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ)
    {a x : ℕ → ℂ} {r ρ : ℕ → ℝ} (hr : ∀ n, r n ≠ 0)
    {q : ℂ} (hx : Tendsto (fun n ↦ (x n-a n)/(r n : ℂ)) atTop (𝓝 q))
    (hρ : Tendsto (fun n ↦ ρ n / |r n|) atTop (𝓝 0)) {η : ℝ}
    (hMass : ∀ n, η ≤ ∫ z in ball (x n) (ρ n), continuationBubbleComplexDensity (u (σ n)) z)
    {Z : Finset ℂ}
    (hExclude : ∀ p ∉ Z, ∃ s > 0, ∀ᶠ n in atTop, (∫ z in ball p s,
      affineDensityPullback (a n) (r n) (continuationBubbleComplexDensity (u (σ n))) z) < η) :
    q ∈ Z := by
  by_contra h
  obtain ⟨s,hs,hLow⟩ := hExclude q h
  obtain ⟨n,hn,hn'⟩ := (hLow.and
    (native_neck_finite_ancestor_is_concentration u σ hr hx hρ hMass s hs)).exists
  exact (not_lt_of_ge hn') hn

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_neck_finite_ancestor_is_concentration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_neck_finite_ancestor_is_concentration

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_neck_finite_ancestor_mem_declared_concentrations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_neck_finite_ancestor_mem_declared_concentrations
