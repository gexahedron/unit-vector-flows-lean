module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckRefinementNoRepeat

/-! Practical ways to certify the localized original charge needed by
the no-repeat theorem. One may retain an actual charged probe inside
the candidate's compact residual test, or prove that the charge
outside the residual is smaller than the measured new area margin. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationCentralEquationPassage Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000

variable {X H M : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

/-- A localized charged probe is enough when it actually lies inside
the compact new signed footprint *and* the true original residual.
This does not convert total annular mass into residual charge. -/
theorem NativeCompactFootprintReadback.residual_charge_of_captured_probe
    {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ}
    {c : ℕ → ℂ} {r : ℕ → ℝ} {v : ℂ → M} {S : Set ℂ}
    (h : NativeCompactFootprintReadback u σ c r v S)
    {B : Set ℂ} (hB : IsCompact B) (hBS : B ⊆ S)
    (residual : ℕ → Set (ℝ × ℝ)) (hRes : ∀ n, MeasurableSet (residual n))
    (probe : ℕ → Set (ℝ × ℝ)) {η : ℝ}
    (hCapture : ∀ᶠ n in atTop, probe n ⊆ physicalBubbleFootprint (c n) (r n) B ∩ residual n)
    (hCharge : ∀ᶠ n in atTop, η ≤ ∫ z in probe n, continuationDensity D (u (σ n)).map z) :
    ∀ᶠ n in atTop, η ≤ ∫ z in physicalBubbleFootprint (c n) (r n) B ∩ residual n,
      continuationDensity D (u (σ n)).map z := by
  obtain ⟨hStrip,_⟩ := h B hB hBS
  filter_upwards [hStrip,hCapture,hCharge] with n hn hSub hη
  let Q := physicalBubbleFootprint (c n) (r n) B ∩ residual n
  have hQ : Q ⊆ closedStrip := inter_subset_left.trans hn
  have hQm : MeasurableSet Q :=
    (physicalBubbleFootprint_isCompact hB (c n) (r n)).measurableSet.inter (hRes n)
  have hNN : ∀ᵐ z ∂volume.restrict Q, 0 ≤ continuationDensity D (u (σ n)).map z := by
    filter_upwards [ae_restrict_mem hQm,ae_restrict_of_ae (closedStrip_ae_le_openStrip hQ)]
      with z hz hO
    exact (u (σ n)).density_nonneg (hO hz)
  exact hη.trans (setIntegral_mono_set ((continuationDensity_integrable_closed (u (σ n))).mono_set hQ)
    hNN hSub.eventuallySubset)

/-- A quantitative bound on leakage controls the actual residual charge.
The whole candidate's native footprint area is compared to the energy
outside the residual rather than silently treating it all as new. -/
theorem NativeCompactFootprintReadback.residual_charge_of_small_leakage
    {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ}
    {c : ℕ → ℂ} {r : ℕ → ℝ} {v : ℂ → M} {S : Set ℂ}
    (h : NativeCompactFootprintReadback u σ c r v S)
    {B : Set ℂ} (hB : IsCompact B) (hBS : B ⊆ S)
    (residual : ℕ → Set (ℝ × ℝ)) (hRes : ∀ n, MeasurableSet (residual n))
    {η loss : ℝ} (hMargin : η + loss < ∫ z in B, JainFirst.boundaryAreaDensity form v S z)
    (hLoss : ∀ᶠ n in atTop, (∫ z in physicalBubbleFootprint (c n) (r n) B \ residual n,
      continuationDensity D (u (σ n)).map z) ≤ loss) :
    ∀ᶠ n in atTop, η ≤ ∫ z in physicalBubbleFootprint (c n) (r n) B ∩ residual n,
      continuationDensity D (u (σ n)).map z := by
  obtain ⟨hStrip,hMass⟩ := h B hB hBS
  filter_upwards [hStrip,hMass.eventually (lt_mem_nhds hMargin),hLoss] with n hn hm hL
  let Q := physicalBubbleFootprint (c n) (r n) B
  let f := continuationDensity D (u (σ n)).map
  have hQ : IntegrableOn f Q := (continuationDensity_integrable_closed (u (σ n))).mono_set hn
  have hQm : MeasurableSet (Q ∩ residual n) :=
    (physicalBubbleFootprint_isCompact hB (c n) (r n)).measurableSet.inter (hRes n)
  have hDiff : Q \ (Q ∩ residual n) = Q \ residual n := by
    ext z
    simp only [Set.mem_sdiff,mem_inter_iff]
    tauto
  have hEq := setIntegral_sdiff hQm hQ (inter_subset_left : Q ∩ residual n ⊆ Q)
  rw [hDiff] at hEq
  change (∫ z in Q \ residual n,f z) ≤ loss at hL
  change η + loss < ∫ z in Q,f z at hm
  change η ≤ ∫ z in Q ∩ residual n,f z
  linarith

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeCompactFootprintReadback.residual_charge_of_captured_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeCompactFootprintReadback.residual_charge_of_captured_probe

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeCompactFootprintReadback.residual_charge_of_small_leakage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeCompactFootprintReadback.residual_charge_of_small_leakage
