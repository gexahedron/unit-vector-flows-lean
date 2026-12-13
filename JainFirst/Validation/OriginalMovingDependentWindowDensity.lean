module

public import JainFirst.Unconditional.ContinuationEndWindowPassage.PaperInterface
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.RealJets
public import JainFirst.Unconditional.ContinuationChordMatching.Neck

import all JainFirst.Unconditional.ContinuationCentralEquationPassage.NativeLevelDensityBudget
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.AutonomousWindowMassConvergence
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.SeparatedWindowEnergy
import all JainFirst.StripCompactnessRescaling

/-!
# Exact original varying-data density and zero-mass readback

PRIVATE SOURCE ONLY. Compiler and all three literal Std3 guards are UNRUN.
Pinned public source: 987f220b4b91eb3f6b2aa2e629ee999781914e74.

This is the narrow first-three-declaration revision of the earlier
dependent exact-window adapter. The current public NativeLevelDensityBudget
and AutonomousWindowMassConvergence owners were reread verbatim. The
dependent quantifiers remain original D n, both rails, and both full paths.
No source map is replaced by a fixed-data native strip.

The actual endpoint packet's physical first jets give the original
density limit. Nonnegative original density and its original physical
Lebesgue integrals then give the zero-energy readback. There is no global
energy-budget assumption in the zero-mass Fatou leaf.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Private.OriginalMovingDependentWindowDensity

open JainFirst.Floer JainFirst.StripCompactness
  JainFirst.Unconditional.ContinuationCentralEquationPassage
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.ContinuationChordEnds
  JainFirst.Unconditional.ContinuationChordMatching
  JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 500000

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  {D : ℕ → ContinuationData form}
  {lower upper : ℕ → ChordInterval → Set M}
  {input output : ℕ → C(ChordInterval, M)}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM

/-- The original dependent native packet read in the identical real source.
The conversion preserves both closed-strip edges and every actual jet. -/
omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem dependent_native_escaping_real_readout
    (u : ∀ n, ContinuationStrip (D n) (lower n) (upper n) (input n) (output n)) (a : ℕ → ℝ)
    {P : StripData form} {L₀ L₁ K : Set M} {Z : Finset R2} {v : ℂ → M}
    (h : NativeEscapingLimit P L₀ L₁ K (fun n ↦ shiftedComplexMap (u n) (a n)) Z v) :
    ContMDiffOn IR I ∞ (v ∘ Complex.equivRealProdCLM.symm) (realUnpunctured Z) ∧
    TendstoLocallyUniformlyOn
      (fun n ↦ stripMap (compactStripShift (a n) (u n).map))
      (v ∘ Complex.equivRealProdCLM.symm) atTop (realUnpunctured Z) ∧
    ∀ p k, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k
        (extChartAt I p ∘ stripMap (compactStripShift (a n) (u n).map)) closedStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v ∘ Complex.equivRealProdCLM.symm) closedStrip) atTop
      (realUnpunctured Z ∩ (v ∘ Complex.equivRealProdCLM.symm) ⁻¹' (extChartAt I p).source) := by
  obtain ⟨hs,_,hval,_,_,_,hj⟩ := h
  have hMap : MapsTo Complex.equivRealProdCLM.symm (realUnpunctured Z) (complexUnpunctured Z) := by
    intro q hq
    refine ⟨?_,?_⟩
    · change (Complex.equivRealProdCLM.symm q).im ∈ Icc (0 : ℝ) 1
      rw [Complex.equivRealProdCLM_symm_apply_im]
      exact hq.1
    · change L (Complex.equivRealProdCLM.symm q) ∉ (Z : Set R2)
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact hq.2
  have hLin : ContMDiff IR IC ∞ Complex.equivRealProdCLM.symm := Complex.equivRealProdCLM.symm.contDiff.contMDiff
  refine ⟨hs.comp hLin.contMDiffOn hMap,?_,?_⟩
  · have hh := hval.comp Complex.equivRealProdCLM.symm hMap Complex.equivRealProdCLM.symm.continuous.continuousOn
    simpa only [shiftedComplexMap,Function.comp_def,ContinuousLinearEquiv.apply_symm_apply] using hh
  · intro p k
    let W := realUnpunctured Z ∩ (v ∘ Complex.equivRealProdCLM.symm) ⁻¹' (extChartAt I p).source
    have hW : W ⊆ closedStrip := fun _ hz ↦ hz.1.1
    apply real_strip_jets_of_complex hW k
    have hWpre : L ⁻¹' W = complexUnpunctured Z ∩ v ⁻¹' (extChartAt I p).source := by
      ext z
      change ((z.im ∈ Icc (0 : ℝ) 1 ∧ L z ∉ (Z : Set R2)) ∧
        v (Complex.equivRealProdCLM.symm (L z)) ∈ (extChartAt I p).source) ↔ _
      simp only [ContinuousLinearEquiv.symm_apply_apply]
      rfl
    rw [hWpre]
    simpa only [shiftedComplexMap,Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using hj p k

/-- Exact autonomization on singleton windows and the packet's canonical
first jets give convergence of the original shifted continuation density. -/
theorem dependent_native_escaping_density_readout (hf : form.IsNondegenerate)
    (u : ∀ n, ContinuationStrip (D n) (lower n) (upper n) (input n) (output n)) (a : ℕ → ℝ)
    {P : StripData form} {L₀ L₁ K : Set M} {Z : Finset R2} {v : ℂ → M}
    (h : NativeEscapingLimit P L₀ L₁ K (fun n ↦ shiftedComplexMap (u n) (a n)) Z v)
    (hExact : ∀ Q : Set R2, IsCompact Q → Q ⊆ closedStrip →
      ∀ᶠ n in atTop, ∀ z ∈ Q, z.1 + a n ∈ exactEndpointLocus (D n) P (lower n) (upper n) L₀ L₁)
    {q : R2} (hq : q ∈ openStrip \ (Z : Set R2)) :
    Tendsto (fun n ↦ continuationDensity (D n) (u n).map (q + (a n,0))) atTop
      (𝓝 (continuationLimitDensity (ContinuationData.ofStripData P) (v ∘ Complex.equivRealProdCLM.symm) q)) := by
  obtain ⟨hs,hval,hj⟩ := dependent_native_escaping_real_readout u a h
  let V : Set R2 := (Z : Set R2)ᶜ
  have hV : IsOpen V := Z.finite_toSet.isClosed.isOpen_compl
  have hqS : q ∈ closedStrip ∩ V := ⟨Ioo_subset_Icc_self hq.1,hq.2⟩
  have hj₁ (p : M) := real_fderivWithin_of_first_jets
    (D := closedStrip) (U := realUnpunctured Z ∩ (v ∘ Complex.equivRealProdCLM.symm) ⁻¹' (extChartAt I p).source)
    (fun z hz ↦ uniqueDiffOn_closedStrip z hz.1.1) (hj p 1)
  obtain ⟨B,hB,hBeq⟩ := window_density_joint (D := ContinuationData.ofStripData P) hf hV
    (fun n ↦ ((u n).compactStripShift_smooth (a n)).of_le (by simp))
    (hs.of_le (by simp)) hval hj₁ hqS
  have hp := hB.comp
    (tendsto_id.prodMk (tendsto_const_nhdsWithin (show q ∈ (closedStrip ∩ V) ∩ openStrip from
      ⟨hqS,hq.1⟩)))
  rw [hBeq hq.1] at hp
  have he := hExact {q} isCompact_singleton (singleton_subset_iff.2 (Ioo_subset_Icc_self hq.1))
  refine hp.congr' ?_
  filter_upwards [he] with n hn
  exact (continuationLimitDensity_ofStripData_eq P (compactStripShift (a n) (u n).map) q).trans
    ((u n).compactStripShift_density_onEnd (exactEndpointLocus_coefficients (D n) P (lower n) (upper n) L₀ L₁)
      (a n) q hq.1 (hn q (mem_singleton _)))


/-- Fatou for genuinely varying original native data. Only the actual compact
window mass tends to zero. No uniform whole-strip source or energy bound is
needed. The measure remains literal physical Lebesgue restricted to W. -/
omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem dependent_original_window_mass_zero_of_density_limit
    (u : ∀ n, ContinuationStrip (D n) (lower n) (upper n) (input n) (output n))
    (a : ℕ → ℝ)
    {W : Set R2} (hW : MeasurableSet W) (hWS : W ⊆ closedStrip)
    {e : R2 → ℝ}
    (hlim : ∀ᵐ q ∂volume.restrict W,
      Tendsto (fun n ↦ continuationDensity (D n) (u n).map (q + (a n,0)))
        atTop (𝓝 (e q)))
    (hMass : Tendsto (fun n ↦ ∫ q in W,
      continuationDensity (D n) (u n).map (q + (a n,0))) atTop (𝓝 0)) :
    IntegrableOn e W ∧ (∫ q in W, e q) = 0 ∧
      (∀ᵐ q ∂volume.restrict W, e q = 0) := by
  let f (n : ℕ) (q : R2) := continuationDensity (D n) (u n).map (q + (a n,0))
  have hi (n : ℕ) : IntegrableOn (f n) W :=
    ((continuationShift_measurePreserving (a n)).integrableOn_image
      (Homeomorph.addRight (a n,0)).measurableEmbedding).1
      ((continuationDensity_integrable_closed (u n)).mono_set
        (shiftedContinuationWindow_subset_closedStrip (a n) hWS))
  have hpos (n : ℕ) : 0 ≤ᵐ[volume.restrict W] f n := by
    refine (ae_restrict_iff' hW).2 ?_
    filter_upwards [closedStrip_ae_le_openStrip hWS] with q hq hqW
    have hh : q.2 ∈ Ioo (0 : ℝ) 1 := hq hqW
    apply (u n).density_nonneg
    change q.2 + 0 ∈ Ioo (0 : ℝ) 1
    simpa only [add_zero] using hh
  have hePos : 0 ≤ᵐ[volume.restrict W] e := by
    filter_upwards [hlim, ae_all_iff.2 hpos] with q hq hn
    exact ge_of_tendsto hq (Eventually.of_forall hn)
  have hFatou : (∫⁻ q in W, ENNReal.ofReal (e q)) ≤
      liminf (fun n ↦ ∫⁻ q in W, ENNReal.ofReal (f n q)) atTop := by
    calc
      _ = ∫⁻ q in W, liminf (fun n ↦ ENNReal.ofReal (f n q)) atTop :=
        lintegral_congr_ae (by
          filter_upwards [hlim] with q hq
          exact (ENNReal.tendsto_ofReal hq).liminf_eq.symm)
      _ ≤ _ := lintegral_liminf_le' (fun n ↦
        ENNReal.measurable_ofReal.comp_aemeasurable (hi n).aemeasurable)
  have hRealMass : Tendsto (fun n ↦ ENNReal.ofReal (∫ q in W, f n q))
      atTop (𝓝 0) := by
    have h := (ENNReal.continuous_ofReal.tendsto 0).comp hMass
    rw [ENNReal.ofReal_zero] at h
    exact h
  have hMassL : Tendsto (fun n ↦ ∫⁻ q in W, ENNReal.ofReal (f n q))
      atTop (𝓝 0) :=
    hRealMass.congr fun n ↦ ofReal_integral_eq_lintegral_ofReal (hi n) (hpos n)
  have hZero : (∫⁻ q in W, ENNReal.ofReal (e q)) = 0 :=
    le_antisymm (hFatou.trans_eq hMassL.liminf_eq) bot_le
  have he : IntegrableOn e W :=
    (lintegral_ofReal_ne_top_iff_integrable
      (aestronglyMeasurable_of_tendsto_ae atTop
        (fun n ↦ (hi n).aestronglyMeasurable) hlim) hePos).1
      (by rw [hZero]; exact zero_ne_top)
  have hI0 : (∫ q in W, e q) = 0 := by
    have hOf : ENNReal.ofReal (∫ q in W, e q) = 0 := by
      rw [ofReal_integral_eq_lintegral_ofReal he hePos, hZero]
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hOf) (integral_nonneg_of_ae hePos)
  exact ⟨he,hI0,(integral_eq_zero_iff_of_nonneg_ae hePos he).1 hI0⟩

end JainFirst.Private.OriginalMovingDependentWindowDensity

/-- info: 'JainFirst.Private.OriginalMovingDependentWindowDensity.dependent_native_escaping_real_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Private.OriginalMovingDependentWindowDensity.dependent_native_escaping_real_readout

/-- info: 'JainFirst.Private.OriginalMovingDependentWindowDensity.dependent_native_escaping_density_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Private.OriginalMovingDependentWindowDensity.dependent_native_escaping_density_readout

/-- info: 'JainFirst.Private.OriginalMovingDependentWindowDensity.dependent_original_window_mass_zero_of_density_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Private.OriginalMovingDependentWindowDensity.dependent_original_window_mass_zero_of_density_limit

