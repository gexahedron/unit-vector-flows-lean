module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.AutonomousTailMass
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.ConcentrationSelection
public import JainFirst.Unconditional.ContinuationEndWindowPassage.PaperInterface
public import JainFirst.Floer.StripOrbitEnergy

/-! Finite concentration selection on fixed windows around moving centres.
The input is always the original continuation strip and its original energy.
An autonomous density is read only after the actual translated window lies
in an exact endpoint collar. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer Extraction.SmallEnergy ContinuationEndWindowPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form} {P : StripData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "R2" => (ℝ × ℝ)
local notation "W" => relativeBall

theorem measurePreserving_closed_native_translate (a : ℝ) :
    MeasurePreserving (fun z : R2 ↦ z + (a, 0))
      ((volume : Measure R2).restrict closedStrip) (volume.restrict closedStrip) := by
  have hm : (volume : Measure R2).restrict closedStrip = volume.restrict openStrip := by
    apply Measure.restrict_congr_set
    filter_upwards [closedStrip_ae_le_openStrip (S := closedStrip) Subset.rfl] with z hz
    exact ⟨hz,fun hs ↦ Ioo_subset_Icc_self hs⟩
  rw [hm]
  exact measurePreserving_stripTranslate a

private theorem measurePreserving_native_translate (a : ℝ) :
    MeasurePreserving (fun z : R2 ↦ z + (a, 0)) volume volume := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) a).prod
    (MeasurePreserving.id (volume : Measure ℝ))
  rw [← Measure.volume_eq_prod] at h
  convert h using 1
  ext z <;> simp

/-- Translation of the full auxiliary source leaves the original total
continuation energy unchanged. Autonomy off the chosen window is not needed. -/
theorem shifted_continuation_integral_closed_eq_energy
    (u : ContinuationStrip D lower upper input output) (a : ℝ) :
    (∫ z in closedStrip, continuationDensity D u.map (z + (a, 0))) = u.energy := by
  calc
    _ = ∫ z in closedStrip, continuationDensity D u.map z :=
      (measurePreserving_closed_native_translate a).integral_comp
        (Homeomorph.addRight (a, 0)).measurableEmbedding (continuationDensity D u.map)
    _ = _ := continuation_integral_closed_eq_energy u

/-- Finite concentration selection on the fixed closed source after any
horizontal shifts, using precisely the original continuation energy budget. -/
theorem shifted_continuation_finite_concentration_selection
    (u : ℕ → ContinuationStrip D lower upper input output) (a : ℕ → ℝ)
    {A δ : ℝ} (hδ : 0 < δ) (hA : ∀ n, (u n).energy ≤ A) :
    ∃ (σ : ℕ → ℕ) (Z : Finset R2), StrictMono σ ∧ (↑Z : Set R2) ⊆ closedStrip ∧
      (Z.card : ℝ) * δ ≤ A ∧
      (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
        δ ≤ ∫ q in W z r, continuationDensity D (u (σ n)).map (q + (a (σ n), 0))) ∧
      (∀ z ∈ realUnpunctured Z, ∃ r > 0, ∀ᶠ n in atTop,
        ∫ q in W z r, continuationDensity D (u (σ n)).map (q + (a (σ n), 0)) < δ) := by
  let d (n : ℕ) (z : R2) := continuationDensity D (u n).map (z + (a n, 0))
  let e (n : ℕ) (z : R2) := if z ∈ openStrip then d n z else 0
  have hΩ : MeasurableSet (closedStrip : Set R2) := (isClosed_Icc.preimage continuous_snd).measurableSet
  have he (n : ℕ) (z : R2) (_ : z ∈ closedStrip) : 0 ≤ e n z := by
    dsimp [e]
    split_ifs with hz
    · apply (u n).density_nonneg
      change z.2 + 0 ∈ Ioo (0 : ℝ) 1
      rwa [add_zero]
    · exact le_rfl
  have heq (n : ℕ) : e n =ᵐ[volume.restrict closedStrip] d n := by
    apply (ae_restrict_iff' hΩ).2
    filter_upwards [closedStrip_ae_le_openStrip (S := closedStrip) Subset.rfl] with z hz hzs
    exact ite_eq_left (hz hzs)
  have hInt (n : ℕ) : IntegrableOn (e n) closedStrip :=
    ((measurePreserving_closed_native_translate (a n)).integrable_comp_of_integrable
      (continuationDensity_integrable_closed (u n))).congr (heq n).symm
  have hMass (n : ℕ) : (∫ q in closedStrip, e n q) ≤ A := by
    rw [integral_congr_ae (heq n)]
    exact (shifted_continuation_integral_closed_eq_energy (u n) (a n)).le.trans (hA n)
  have hBall (n : ℕ) (z : R2) (r : ℝ) :
      (∫ q in ball z r ∩ closedStrip, e n q) = ∫ q in W z r, d n q :=
    integral_congr_ae (ae_mono (Measure.restrict_mono inter_subset_right le_rfl) (heq n))
  obtain ⟨σ,Z,hσ,hZS,hCard,hConc,hSmall⟩ := exists_finite_concentration_selection
    hΩ hδ he hInt hMass
  refine ⟨σ,Z,hσ,hZS,hCard,?_,?_⟩
  · intro z hz r hr
    simpa only [hBall,d] using hConc z hz r hr
  · intro z hz
    obtain ⟨r,hr,hSmall⟩ := hSmall z hz
    exact ⟨r,hr,by simpa only [hBall,d] using hSmall⟩

/-- When all compact source windows eventually enter the exact collar,
they read the same smallness threshold in the unchanged autonomous endpoint. -/
theorem shifted_endpoint_local_threshold
    (u : ℕ → ContinuationStrip D lower upper input output) (a : ℕ → ℝ)
    {L₀ L₁ : Set M} {δ : ℝ} (Z : Finset R2)
    (hExact : ∀ Q : Set R2, IsCompact Q → Q ⊆ closedStrip → ∀ᶠ n in atTop, ∀ z ∈ Q,
      z.1 + a n ∈ exactEndpointLocus D P lower upper L₀ L₁)
    (hSmall : ∀ z ∈ realUnpunctured Z, ∃ r > 0, ∀ᶠ n in atTop,
      (∫ q in W z r, continuationDensity D (u n).map (q + (a n, 0))) < δ) :
    ∀ z ∈ realUnpunctured Z, ∃ r > 0, ∀ᶠ n in atTop,
      (∫ q in W z r, stripDensity P (compactStripShift (a n) (u n).map) q) < δ := by
  intro z hz
  obtain ⟨r,hr,hE⟩ := hSmall z hz
  let Q := closedBall z r ∩ closedStrip
  have hS : IsClosed (closedStrip : Set R2) := isClosed_Icc.preimage continuous_snd
  have hQ : IsCompact Q := (isCompact_closedBall _ _).inter_right hS
  have hW : MeasurableSet (W z r) := measurableSet_ball.inter hS.measurableSet
  refine ⟨r,hr,?_⟩
  filter_upwards [hExact Q hQ inter_subset_right,hE] with n hn hEn
  have hMass := shifted_autonomous_tail_mass (u n)
    (exactEndpointLocus_coefficients D P lower upper L₀ L₁) (a n) hW inter_subset_right
    (fun q hq ↦ hn q ⟨ball_subset_closedBall hq.1.1,hq.1.2⟩)
  rw [hMass, (measurePreserving_native_translate (a n)).setIntegral_image_emb
    (Homeomorph.addRight (a n, 0)).measurableEmbedding]
  exact hEn

/-- Escape in either longitudinal direction places each fixed compact
window in the full exact endpoint locus, provided the actual ray carries
the same two coefficients and two literal labels. -/
theorem eventually_exact_endpoint_windows_of_escape
    {L₀ L₁ : Set M} (positive : Bool) {c : ℝ} {a : ℕ → ℝ}
    (hRay : (if positive then Ici c else Iic c) ⊆ exactEndpointLocus D P lower upper L₀ L₁)
    (ha : Tendsto a atTop (if positive then atTop else atBot)) :
    ∀ Q : Set R2, IsCompact Q → Q ⊆ closedStrip → ∀ᶠ n in atTop, ∀ z ∈ Q,
      z.1 + a n ∈ exactEndpointLocus D P lower upper L₀ L₁ := by
  intro Q hQ _
  obtain ⟨B,hB⟩ := hQ.exists_bound_of_continuousOn
    (continuous_fst : Continuous (Prod.fst : R2 → ℝ)).continuousOn
  cases positive with
  | false =>
    change Tendsto a atTop atBot at ha
    filter_upwards [ha.eventually (eventually_le_atBot (c - B))] with n hn z hz
    apply hRay
    change z.1 + a n ≤ c
    have hh := (le_abs_self z.1).trans (by simpa only [Real.norm_eq_abs] using hB z hz)
    linarith
  | true =>
    change Tendsto a atTop atTop at ha
    filter_upwards [ha.eventually (eventually_ge_atTop (c + B))] with n hn z hz
    apply hRay
    change c ≤ z.1 + a n
    have hh := (neg_abs_le z.1)
    have h := hB z hz
    simp only [Real.norm_eq_abs] at h
    linarith

/-- The selected finite concentration set and the autonomous limit occur on
one refinement of the same original shifted sequence. Every chosen puncture
still carries the stipulated mass on all original translated windows. -/
theorem escaping_concentration_and_endpoint_limit
    {L₀ L₁ K : Set M} {δ A : ℝ} (hδ : 0 < δ)
    (hEnd : EscapingEndpointPassageAt P L₀ L₁ K δ)
    (u : ℕ → ContinuationStrip D lower upper input output) (a : ℕ → ℝ)
    (hA : ∀ n, (u n).energy ≤ A)
    (hConf : ∀ n, MapsTo (stripMap (compactStripShift (a n) (u n).map)) closedStrip K)
    (hExact : ∀ Q : Set R2, IsCompact Q → Q ⊆ closedStrip → ∀ᶠ n in atTop, ∀ z ∈ Q,
      z.1 + a n ∈ exactEndpointLocus D P lower upper L₀ L₁) :
    ∃ (σ : ℕ → ℕ) (Z : Finset R2) (v : ℂ → M),
      StrictMono σ ∧ (↑Z : Set R2) ⊆ closedStrip ∧ (Z.card : ℝ) * δ ≤ A ∧
      (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
        δ ≤ ∫ q in W z r, continuationDensity D (u (σ n)).map (q + (a (σ n), 0))) ∧
      NativeEscapingLimit P L₀ L₁ K (fun n ↦ shiftedComplexMap (u (σ n)) (a (σ n))) Z v := by
  obtain ⟨σ,Z,hσ,hZS,hCard,hConc,hSmall⟩ :=
    shifted_continuation_finite_concentration_selection u a hδ hA
  have hExact' (Q : Set R2) (hQ : IsCompact Q) (hQS : Q ⊆ closedStrip) :
      ∀ᶠ n in atTop, ∀ z ∈ Q, z.1 + a (σ n) ∈ exactEndpointLocus D P lower upper L₀ L₁ :=
    hσ.tendsto_atTop.eventually (hExact Q hQ hQS)
  have hSmall' := shifted_endpoint_local_threshold
    (fun n ↦ u (σ n)) (fun n ↦ a (σ n)) Z hExact' hSmall
  obtain ⟨τ,v,hτ,hlim⟩ := hEnd
    (fun n ↦ u (σ n)) (fun n ↦ a (σ n)) Z (fun n ↦ hConf (σ n)) hExact' hSmall'
  exact ⟨σ ∘ τ,Z,v,hσ.comp hτ,hZS,hCard,
    fun z hz r hr ↦ hτ.tendsto_atTop.eventually (hConc z hz r hr),hlim⟩

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.measurePreserving_closed_native_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.measurePreserving_closed_native_translate

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.shifted_continuation_integral_closed_eq_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.shifted_continuation_integral_closed_eq_energy

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.shifted_continuation_finite_concentration_selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.shifted_continuation_finite_concentration_selection

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.shifted_endpoint_local_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.shifted_endpoint_local_threshold

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.eventually_exact_endpoint_windows_of_escape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.eventually_exact_endpoint_windows_of_escape

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.escaping_concentration_and_endpoint_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.escaping_concentration_and_endpoint_limit
