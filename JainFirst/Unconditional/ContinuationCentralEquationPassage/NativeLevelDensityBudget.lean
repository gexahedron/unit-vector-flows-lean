module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.TotalLevelEnergy
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.BoundedCentralLevel
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.DensityReadback
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.RealJets
public import JainFirst.Unconditional.ContinuationEndWindowPassage.PaperInterface
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.AutonomousWindowMassConvergence
import all JainFirst.StripCompactnessRescaling

/-! The original total-energy budget read directly from the actual
central and escaping native packets on one retained sequence. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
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
local notation "IR" => 𝓘(ℝ, R2)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM

private theorem real_fderivWithin_of_first_jets
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℕ → R2 → F} {v : R2 → F} {D U : Set R2}
    (hD : ∀ z ∈ U, UniqueDiffWithinAt ℝ D z)
    (h : TendstoLocallyUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ 1 (u n) D)
      (iteratedFDerivWithin ℝ 1 v D) atTop U) :
    TendstoLocallyUniformlyOn (fun n ↦ fderivWithin ℝ (u n) D)
      (fderivWithin ℝ v D) atTop U := by
  let C := continuousMultilinearCurryFin1 ℝ R2 F
  have heq (f : R2 → F) (z : R2) (hz : z ∈ U) :
      C (iteratedFDerivWithin ℝ 1 f D z) = fderivWithin ℝ f D z := by
    apply ContinuousLinearMap.ext
    intro a
    simp [C,iteratedFDerivWithin_one_apply (hD z hz)]
  exact ((C.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn h).congr
    (fun n z hz ↦ heq (u n) z hz)).congr_right (fun z hz ↦ heq v z hz)

omit [I.Boundaryless] in
/-- The native central packet yields convergence of the original density
at every unchanged interior source point away from its actual punctures. -/
theorem native_central_density_readout (hf : form.IsNondegenerate)
    (u : ℕ → ContinuationStrip D lower upper input output)
    {Z : Finset ℂ} {v : R2 → M}
    (hCentral : CentralContinuationLimits u Z)
    (hval : TendstoLocallyUniformlyOn (fun n ↦ stripMap (u n).map) v atTop
      (closedStrip ∩ (physicalPunctures Z : Set R2)ᶜ))
    {q : R2} (hq : q ∈ openStrip \ (physicalPunctures Z : Set R2)) :
    Tendsto (fun n ↦ continuationDensity D (u n).map q) atTop
      (𝓝 (continuationLimitDensity D v q)) := by
  obtain ⟨hs,_,_,_,hj⟩ := hCentral.2 id v strictMono_id hval
  have hN : closedStrip ∈ 𝓝 q := Filter.mem_of_superset
    ((isOpen_Ioo.preimage continuous_snd).mem_nhds hq.1)
    (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hV : IsOpen ((physicalPunctures Z : Set R2)ᶜ) :=
    (physicalPunctures Z).finite_toSet.isClosed.isOpen_compl
  have hqS : q ∈ closedStrip ∩ (physicalPunctures Z : Set R2)ᶜ :=
    ⟨Ioo_subset_Icc_self hq.1,hq.2⟩
  have hfirst := real_fderivWithin_of_first_jets
    (D := closedStrip)
    (U := (closedStrip ∩ (physicalPunctures Z : Set R2)ᶜ) ∩ v ⁻¹' (extChartAt I (v q)).source)
    (fun z hz ↦ uniqueDiffOn_closedStrip z hz.1.1) (hj (v q) 1)
  have hder := hfirst.tendsto_at ⟨hqS,mem_extChartAt_source (v q)⟩
  simp only [fderivWithin_of_mem_nhds hN] at hder
  exact continuation_density_of_pointwise_first_jet hf u hq.1
    ((hs.contMDiffAt (inter_mem hN (hV.mem_nhds hq.2))).mdifferentiableAt (by simp))
    (hval.tendsto_at hqS) hder

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The same native escaping packet in the original real source coordinates.
No global autonomous equation is asserted for the approximating strips. -/
theorem native_escaping_real_readout
    (u : ℕ → ContinuationStrip D lower upper input output) (a : ℕ → ℝ)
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
theorem native_escaping_density_readout (hf : form.IsNondegenerate)
    (u : ℕ → ContinuationStrip D lower upper input output) (a : ℕ → ℝ)
    {P : StripData form} {L₀ L₁ K : Set M} {Z : Finset R2} {v : ℂ → M}
    (h : NativeEscapingLimit P L₀ L₁ K (fun n ↦ shiftedComplexMap (u n) (a n)) Z v)
    (hExact : ∀ Q : Set R2, IsCompact Q → Q ⊆ closedStrip →
      ∀ᶠ n in atTop, ∀ z ∈ Q, z.1 + a n ∈ exactEndpointLocus D P lower upper L₀ L₁)
    {q : R2} (hq : q ∈ openStrip \ (Z : Set R2)) :
    Tendsto (fun n ↦ continuationDensity D (u n).map (q + (a n,0))) atTop
      (𝓝 (continuationLimitDensity (ContinuationData.ofStripData P) (v ∘ Complex.equivRealProdCLM.symm) q)) := by
  obtain ⟨hs,hval,hj⟩ := native_escaping_real_readout u a h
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
    ((u n).compactStripShift_density_onEnd (exactEndpointLocus_coefficients D P lower upper L₀ L₁)
      (a n) q hq.1 (hn q (mem_singleton _)))

/-- The actual central limit and all actual autonomous escaping packets
on this same retained sequence share the one original total energy budget.
Their density convergence is derived from canonical jets and exact
autonomization, not supplied as an abstract lower-semicontinuity premise. -/
theorem native_central_and_escaping_density_budget (hf : form.IsNondegenerate)
    {ι : Type} [Fintype ι]
    (u : ℕ → ContinuationStrip D lower upper input output)
    {Zc : Finset ℂ} {vc : R2 → M}
    (hCentral : CentralContinuationLimits u Zc)
    (hvalCentral : TendstoLocallyUniformlyOn (fun n ↦ stripMap (u n).map) vc atTop
      (closedStrip ∩ (physicalPunctures Zc : Set R2)ᶜ))
    (c : ι → ℕ → ℝ)
    (hsep : ∀ i j, i ≠ j → Tendsto (fun n ↦ |c i n - c j n|) atTop atTop)
    (hesc : ∀ i, Tendsto (fun n ↦ |c i n|) atTop atTop)
    (P : ι → StripData form) (L₀ L₁ K : ι → Set M) (Z : ι → Finset R2) (v : ι → ℂ → M)
    (hLevel : ∀ i, NativeEscapingLimit (P i) (L₀ i) (L₁ i) (K i)
      (fun n ↦ shiftedComplexMap (u n) (c i n)) (Z i) (v i))
    (hExact : ∀ i Q, IsCompact Q → Q ⊆ closedStrip → ∀ᶠ n in atTop,
      ∀ z ∈ Q, z.1 + c i n ∈ exactEndpointLocus D (P i) lower upper (L₀ i) (L₁ i))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u n).energy ≤ B) :
    IntegrableOn (continuationLimitDensity D vc) closedStrip ∧
    (∀ i, IntegrableOn (continuationLimitDensity (ContinuationData.ofStripData (P i))
      (v i ∘ Complex.equivRealProdCLM.symm)) closedStrip) ∧
    (∫ q in closedStrip, continuationLimitDensity D vc q) +
      (∑ i, ∫ q in closedStrip, continuationLimitDensity (ContinuationData.ofStripData (P i))
        (v i ∘ Complex.equivRealProdCLM.symm) q) ≤ B := by
  let eAll : Option ι → R2 → ℝ := fun i ↦
    match i with
    | none => continuationLimitDensity D vc
    | some i => continuationLimitDensity (ContinuationData.ofStripData (P i))
        (v i ∘ Complex.equivRealProdCLM.symm)
  let ZAll : Option ι → Finset R2 := fun i ↦
    match i with
    | none => physicalPunctures Zc
    | some i => Z i
  have hsepAll (i j : Option ι) (hne : i ≠ j) :
      Tendsto (fun n ↦ |centreWithZero c i n - centreWithZero c j n|) atTop atTop := by
    cases i with
    | none =>
      cases j with
      | none => exact (hne rfl).elim
      | some j => simpa [centreWithZero,abs_neg] using hesc j
    | some i =>
      cases j with
      | none => simpa [centreWithZero] using hesc i
      | some j => exact hsep i j (fun h ↦ hne (congrArg some h))
  have hDensity (i : Option ι) (q : R2) (hq : q ∈ openStrip \ (ZAll i : Set R2)) :
      Tendsto (fun n ↦ continuationDensity D (u n).map
        (q + (centreWithZero c i n,0))) atTop (𝓝 (eAll i q)) := by
    cases i with
    | none =>
      simpa only [eAll,centreWithZero,Prod.mk_zero_zero,add_zero] using
        native_central_density_readout hf u hCentral hvalCentral hq
    | some i =>
      exact native_escaping_density_readout hf u (c i) (hLevel i) (hExact i) hq
  obtain ⟨hI,_,hSum⟩ := sum_entire_continuation_level_energy_le_off_finsets u
    (centreWithZero c) hsepAll ZAll hDensity hB
  refine ⟨hI none,fun i ↦ hI (some i),?_⟩
  simpa only [Fintype.sum_option,eAll] using hSum

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.native_central_density_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.native_central_density_readout

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.native_escaping_real_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.native_escaping_real_readout

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.native_escaping_density_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.native_escaping_density_readout


/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.native_central_and_escaping_density_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.native_central_and_escaping_density_budget
