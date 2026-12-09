module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.NativeLevelDensityBudget
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.EscapingProfileRefinement
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.AutonomousWindowMassConvergence

/-! A charged unpunctured native escaping level has positive original
endpoint energy. A stationary zero-energy level cannot be retained merely
by choosing a misleading charge window or an artificial norm. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Enlarging a physical source window increases its original native
continuation mass. Both windows may include either source boundary. -/
theorem continuationNativeWindowMass_mono
    (u : ℕ → ContinuationStrip D lower upper input output)
    {Q W : Set R2} (hW : MeasurableSet W) (hWS : W ⊆ closedStrip) (hQW : Q ⊆ W)
    (n : ℕ) (a : ℝ) :
    continuationNativeWindowMass u Q n a ≤ continuationNativeWindowMass u W n a := by
  let T := shiftedContinuationWindow a W
  have hTS : T ⊆ closedStrip := shiftedContinuationWindow_subset_closedStrip a hWS
  have hPos : 0 ≤ᵐ[volume.restrict T] continuationDensity D (u n).map := by
    refine (ae_restrict_iff' (shiftedContinuationWindow_measurable a hW)).2 ?_
    filter_upwards [closedStrip_ae_le_openStrip hTS] with q hq hqT
    exact (u n).density_nonneg (hq hqT)
  have hInt : IntegrableOn (continuationDensity D (u n).map) T :=
    (continuationDensity_integrable_closed (u n)).mono_set hTS
  have hSub : shiftedContinuationWindow a Q ⊆ T := image_mono hQW
  exact setIntegral_mono_set hInt hPos (Eventually.of_forall hSub)

/-- For an unpunctured charged profile, the original fixed endpoint
density is integrable and its entire energy is at least the retained
physical charge. In particular it is strictly positive. -/
theorem charged_unpunctured_native_profile_energy_pos (hf : form.IsNondegenerate)
    (u : ℕ → ContinuationStrip D lower upper input output)
    {P : StripData form} {L₀ L₁ K : Set M}
    {σ : ℕ → ℕ} {a : ℕ → ℝ} {positive : Bool}
    {δ B χ : ℝ} {v : ℂ → M} {Q : Set R2} {R : ℝ}
    (h : NativeEscapingProfile P L₀ L₁ K u σ a positive δ B χ ∅ v Q R)
    (hχ : 0 < χ) (hB : ∀ᶠ n in atTop, (u n).energy ≤ B) :
    IntegrableOn (continuationLimitDensity (ContinuationData.ofStripData P)
      (v ∘ Complex.equivRealProdCLM.symm)) closedStrip ∧
    χ ≤ (∫ q in closedStrip, continuationLimitDensity (ContinuationData.ofStripData P)
      (v ∘ Complex.equivRealProdCLM.symm) q) ∧
    0 < (∫ q in closedStrip, continuationLimitDensity (ContinuationData.ofStripData P)
      (v ∘ Complex.equivRealProdCLM.symm) q) := by
  let w := u ∘ σ
  let W : Set R2 := Icc (-max R 0) (max R 0) ×ˢ Icc (0 : ℝ) 1
  have hW : IsCompact W := isCompact_Icc.prod isCompact_Icc
  have hWS : W ⊆ closedStrip := fun _ hq ↦ hq.2
  have hQW : Q ⊆ W := by
    intro q hq
    have hr : |q.1| ≤ max R 0 := (h.window_charge.bounded_longitudinal q hq).trans (le_max_left _ _)
    exact ⟨abs_le.1 hr,h.window_charge.closed_strip hq⟩
  have hCharge : ∀ᶠ n in atTop, χ ≤ continuationNativeWindowMass w W n (a n) := by
    filter_upwards [h.window_charge.charge] with n hn
    exact hn.trans (continuationNativeWindowMass_mono w hW.measurableSet hWS hQW n (a n))
  let A := exactEndpointLocus D P lower upper L₀ L₁
  have hExact : D.ExactOnStripData P A := exactEndpointLocus_coefficients D P lower upper L₀ L₁
  let e := continuationLimitDensity (ContinuationData.ofStripData P) (v ∘ Complex.equivRealProdCLM.symm)
  have hDensity (q : R2) (hq : q ∈ openStrip) :
      Tendsto (fun n ↦ continuationDensity D (w n).map (q + (a n,0))) atTop (𝓝 (e q)) :=
    native_escaping_density_readout hf w a h.limit h.exact_windows ⟨hq,by simp⟩
  have hClosed : MeasurableSet (closedStrip : Set R2) :=
    (isClosed_Icc.preimage continuous_snd).measurableSet
  have hAe : ∀ᵐ q ∂volume.restrict closedStrip,
      Tendsto (fun n ↦ continuationDensity D (w n).map (q + (a n,0))) atTop (𝓝 (e q)) := by
    refine (ae_restrict_iff' hClosed).2 ?_
    filter_upwards [closedStrip_ae_le_openStrip (S := closedStrip) Subset.rfl] with q hq hqS
    exact hDensity q (hq hqS)
  have hPos : 0 ≤ᵐ[volume.restrict closedStrip] e := by
    refine (ae_restrict_iff' hClosed).2 ?_
    filter_upwards [closedStrip_ae_le_openStrip (S := closedStrip) Subset.rfl] with q hq hqS
    have hqO := hq hqS
    apply ge_of_tendsto (hDensity q hqO)
    exact Eventually.of_forall fun n ↦ (w n).density_nonneg (by
      change q.2 + 0 ∈ Ioo (0 : ℝ) 1
      simpa only [add_zero] using hqO)
  have hInt := (shiftedContinuationWindow_limit_fatou w a hClosed Subset.rfl hAe
    (h.strict_subsequence.tendsto_atTop.eventually hB)).1
  obtain ⟨hv,_,hval,_,_,_,hj⟩ := h.limit
  have hExactW : ∀ᶠ n in atTop, ∀ q ∈ W ∩ openStrip, q.1 + a n ∈ A :=
    (h.exact_windows W hW hWS).mono fun n hn q hq ↦ hn q hq.1
  have hMass := shifted_autonomous_complex_window_mass_tendsto hf w a hExact ∅ v hv hval hj hW
    (fun q hq ↦ ⟨hWS hq,by simp⟩) hExactW
  have hχW : χ ≤ ∫ q in W, e q := ge_of_tendsto hMass hCharge
  have hTotal : (∫ q in W, e q) ≤ ∫ q in closedStrip, e q :=
    setIntegral_mono_set hInt hPos (Eventually.of_forall hWS)
  exact ⟨hInt,hχW.trans hTotal,hχ.trans_le (hχW.trans hTotal)⟩

/-- A zero-energy autonomous map cannot be the unpunctured level of a
strictly charged native escaping packet. -/
theorem charged_unpunctured_native_profile_energy_ne_zero (hf : form.IsNondegenerate)
    (u : ℕ → ContinuationStrip D lower upper input output)
    {P : StripData form} {L₀ L₁ K : Set M}
    {σ : ℕ → ℕ} {a : ℕ → ℝ} {positive : Bool}
    {δ B χ : ℝ} {v : ℂ → M} {Q : Set R2} {R : ℝ}
    (h : NativeEscapingProfile P L₀ L₁ K u σ a positive δ B χ ∅ v Q R)
    (hχ : 0 < χ) (hB : ∀ᶠ n in atTop, (u n).energy ≤ B) :
    (∫ q in closedStrip, continuationLimitDensity (ContinuationData.ofStripData P)
      (v ∘ Complex.equivRealProdCLM.symm) q) ≠ 0 :=
  ne_of_gt (charged_unpunctured_native_profile_energy_pos hf u h hχ hB).2.2

/-- A positive charged unpunctured level has a genuinely nonzero length
derivative somewhere in the original interior source. Thus it cannot be
a stationary chord viewed as an escaping autonomous level. -/
theorem charged_unpunctured_native_profile_nonstationary (hf : form.IsNondegenerate)
    (u : ℕ → ContinuationStrip D lower upper input output)
    {P : StripData form} {L₀ L₁ K : Set M}
    {σ : ℕ → ℕ} {a : ℕ → ℝ} {positive : Bool}
    {δ B χ : ℝ} {v : ℂ → M} {Q : Set R2} {R : ℝ}
    (h : NativeEscapingProfile P L₀ L₁ K u σ a positive δ B χ ∅ v Q R)
    (hχ : 0 < χ) (hB : ∀ᶠ n in atTop, (u n).energy ≤ B) :
    ∃ q ∈ openStrip, mfderiv 𝓘(ℝ, R2) I (v ∘ Complex.equivRealProdCLM.symm) q (1,0) ≠ 0 := by
  classical
  by_contra hNo
  push Not at hNo
  have hClosed : MeasurableSet (closedStrip : Set R2) :=
    (isClosed_Icc.preimage continuous_snd).measurableSet
  have hZero : continuationLimitDensity (ContinuationData.ofStripData P)
      (v ∘ Complex.equivRealProdCLM.symm) =ᵐ[volume.restrict closedStrip] 0 := by
    refine (ae_restrict_iff' hClosed).2 ?_
    filter_upwards [closedStrip_ae_le_openStrip (S := closedStrip) Subset.rfl] with q hq hqS
    rw [continuationLimitDensity_eq_native,hNo q (hq hqS),← SmoothForm.bilinFormAt_apply,map_zero]
    rfl
  have hE : (∫ q in closedStrip, continuationLimitDensity (ContinuationData.ofStripData P)
      (v ∘ Complex.equivRealProdCLM.symm) q) = 0 := by
    rw [integral_congr_ae hZero]
    exact integral_zero _ _
  exact charged_unpunctured_native_profile_energy_ne_zero hf u h hχ hB hE

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.continuationNativeWindowMass_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.continuationNativeWindowMass_mono

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.charged_unpunctured_native_profile_energy_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.charged_unpunctured_native_profile_energy_pos

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.charged_unpunctured_native_profile_energy_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.charged_unpunctured_native_profile_energy_ne_zero


/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.charged_unpunctured_native_profile_nonstationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.charged_unpunctured_native_profile_nonstationary
