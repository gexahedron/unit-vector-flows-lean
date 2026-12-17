module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.LocalGradient
public import JainFirst.Floer.ContinuationEnergy

/-! Fatou on the original, unshifted continuation energy. On each fixed
measurable window, lower semicontinuity comes from convergence of the actual
density; the increased norm used in the graph never enters these integrals. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal Manifold ContDiff Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer Extraction.SmallEnergy

set_option autoImplicit false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "R2" => (ℝ × ℝ)

private theorem continuation_density_ae_nonneg_on
    (u : ContinuationStrip D lower upper input output)
    {W : Set R2} (hW : MeasurableSet W) (hWS : W ⊆ closedStrip) :
    0 ≤ᵐ[volume.restrict W] continuationDensity D u.map := by
  apply (ae_restrict_iff' hW).2
  filter_upwards [closedStrip_ae_le_openStrip hWS] with z hz hzW
  exact u.density_nonneg (hz hzW)

/-- A fixed native window may retain its boundary. Its energy cannot exceed
the whole unshifted strip's energy, since that boundary has zero measure. -/
theorem continuation_window_energy_le
    (u : ContinuationStrip D lower upper input output)
    {W : Set R2} (hWS : W ⊆ closedStrip) :
    (∫ q in W, continuationDensity D u.map q) ≤ u.energy := by
  exact setIntegral_mono_set u.finiteEnergy
    (continuation_density_ae_nonneg_on u (isOpen_Ioo.preimage continuous_snd).measurableSet
      (fun _ hz ↦ Ioo_subset_Icc_self hz))
    (closedStrip_ae_le_openStrip hWS)

/-- Fatou's lower semicontinuity on a fixed native window. The right-hand side
uses the actual real continuation energies on the same window and takes
their liminf in the extended nonnegative reals. -/
theorem continuation_energy_liminf_on
    (u : ℕ → ContinuationStrip D lower upper input output)
    {W : Set R2} (hW : MeasurableSet W) (hWS : W ⊆ closedStrip) {e : R2 → ℝ}
    (hlim : ∀ᵐ q ∂volume.restrict W,
      Tendsto (fun n ↦ continuationDensity D (u n).map q) atTop (𝓝 (e q))) :
    (∫⁻ q in W, ENNReal.ofReal (e q)) ≤
      liminf (fun n ↦ ENNReal.ofReal (∫ q in W, continuationDensity D (u n).map q)) atTop := by
  let f (n : ℕ) (q : R2) := ENNReal.ofReal (continuationDensity D (u n).map q)
  have hi (n : ℕ) : IntegrableOn (continuationDensity D (u n).map) W :=
    (continuationDensity_integrable_closed (u n)).mono_set hWS
  have hm (n : ℕ) : AEMeasurable (f n) (volume.restrict W) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hi n).aemeasurable
  calc
    _ = ∫⁻ q in W, liminf (fun n ↦ f n q) atTop := lintegral_congr_ae (by
      filter_upwards [hlim] with q hq
      exact (ENNReal.tendsto_ofReal hq).liminf_eq.symm)
    _ ≤ liminf (fun n ↦ ∫⁻ q in W, f n q) atTop := lintegral_liminf_le' hm
    _ = _ := congrArg (fun g : ℕ → ℝ≥0∞ ↦ liminf g atTop) (funext fun n ↦
      (ofReal_integral_eq_lintegral_ofReal (hi n)
        (continuation_density_ae_nonneg_on (u n) hW hWS)).symm)

/-- An eventual bound on the full native energy gives finite energy of the
limit on the window, with the same bound and no choice of a further subsequence. -/
theorem continuation_limit_energy_le_on
    (u : ℕ → ContinuationStrip D lower upper input output)
    {W : Set R2} (hW : MeasurableSet W) (hWS : W ⊆ closedStrip) {e : R2 → ℝ}
    (hlim : ∀ᵐ q ∂volume.restrict W,
      Tendsto (fun n ↦ continuationDensity D (u n).map q) atTop (𝓝 (e q)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u n).energy ≤ B) :
    IntegrableOn e W ∧ 0 ≤ (∫ q in W, e q) ∧ (∫ q in W, e q) ≤ B := by
  have hi (n : ℕ) : IntegrableOn (continuationDensity D (u n).map) W :=
    (continuationDensity_integrable_closed (u n)).mono_set hWS
  have hm : AEStronglyMeasurable e (volume.restrict W) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hi n).aestronglyMeasurable) hlim
  have hn : 0 ≤ᵐ[volume.restrict W] e := by
    apply (ae_restrict_iff' hW).2
    filter_upwards [(ae_restrict_iff' hW).1 hlim,closedStrip_ae_le_openStrip hWS]
      with q hq ho hqW
    exact ge_of_tendsto (hq hqW) (Eventually.of_forall fun n ↦ (u n).density_nonneg (ho hqW))
  have hliminf : (∫⁻ q in W, ENNReal.ofReal (e q)) ≤ ENNReal.ofReal B := by
    refine (continuation_energy_liminf_on u hW hWS hlim).trans
      (liminf_le_of_frequently_le' ?_)
    exact (hB.mono fun n hnB ↦
      ENNReal.ofReal_le_ofReal ((continuation_window_energy_le (u n) hWS).trans hnB)).frequently
  have he : IntegrableOn e W := (lintegral_ofReal_ne_top_iff_integrable hm hn).1
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hliminf)
  obtain ⟨n, hnB⟩ := hB.exists
  have hB₀ : 0 ≤ B := (u n).energy_nonneg.trans hnB
  refine ⟨he,integral_nonneg_of_ae hn,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal he hn] at hliminf
  exact (ENNReal.ofReal_le_ofReal_iff hB₀).1 hliminf

/-- Finite interior punctures and the two boundary lines carry zero source
measure. The native limit has finite energy on the whole closed strip when
its density is assigned arbitrary real values at those excluded points. -/
theorem continuation_limit_energy_le_ignoring_finset
    (u : ℕ → ContinuationStrip D lower upper input output) (Z : Finset R2)
    {e : R2 → ℝ}
    (hlim : ∀ q ∈ openStrip \ (Z : Set R2),
      Tendsto (fun n ↦ continuationDensity D (u n).map q) atTop (𝓝 (e q)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u n).energy ≤ B) :
    IntegrableOn e closedStrip ∧ 0 ≤ (∫ q in closedStrip, e q) ∧
      (∫ q in closedStrip, e q) ≤ B := by
  have hW : MeasurableSet (closedStrip : Set R2) :=
    (isClosed_Icc.preimage continuous_snd).measurableSet
  let _ : NullSingletonClass (volume : Measure R2) := ⟨fun q ↦
    measure_mono_null (singleton_subset_iff.2 (by simp)) (volume_setOf_snd_eq q.2)⟩
  have hz : ∀ᵐ q : R2, q ∉ (Z : Set R2) := by
    apply ae_iff.2
    have H : {q : R2 | ¬ q ∉ (Z : Set R2)} = (Z : Set R2) := by
      ext q
      simp only [mem_ofPred_eq, not_not]
    rw [H]
    exact Z.finite_toSet.measure_zero volume
  refine continuation_limit_energy_le_on u hW subset_rfl ((ae_restrict_iff' hW).2 ?_) hB
  filter_upwards [hz,closedStrip_ae_le_openStrip (S := closedStrip) subset_rfl]
    with q hq ho hqs
  exact hlim q ⟨ho hqs,hq⟩

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_energy_liminf_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_energy_liminf_on

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_limit_energy_le_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_limit_energy_le_on

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_limit_energy_le_ignoring_finset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_limit_energy_le_ignoring_finset
