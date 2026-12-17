module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.Equation
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.Values
public import JainFirst.StripBubble4Regularity
public import JainFirst.Unconditional.EquationPassage.Straightened
import all JainFirst.StripCompactnessRescaling

/-! Assembly on the unchanged native continuation equation. The actual compact
and moving graph callers supply the all-order upgrade on the same extracted
subsequence, which this file consumes to recover the native real equation. -/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM

/-- All canonical complex-strip jets pass the original real continuation
equation without changing the source point, Hamiltonian, or structure. -/
theorem continuation_equation_of_complex_window_jets
    (hω : form.IsNondegenerate)
    (u : ℕ → ContinuationStrip D lower upper input output)
    {v : R2 → M} {V : Set ℂ} (hV : IsOpen V)
    (hv : ContMDiffOn IC I ∞ (v ∘ L) (complexStrip ∩ V))
    (hval : TendstoLocallyUniformlyOn (fun n ↦ stripMap (u n).map ∘ L)
      (v ∘ L) atTop (complexStrip ∩ V))
    (hjet : ∀ p : M, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ 1 (extChartAt I p ∘ stripMap (u n).map ∘ L) complexStrip)
      (iteratedFDerivWithin ℝ 1 (extChartAt I p ∘ v ∘ L) complexStrip) atTop
      ((complexStrip ∩ V) ∩ (v ∘ L) ⁻¹' (extChartAt I p).source)) :
    ∀ z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∩ V,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((D.complexStructure.freezeSmooth (L z)).almostComplexStructureAt (v (L z)))
        (form.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ D.hamiltonian (w, x)) v (L z)).toLinearMap := by
  intro z hz
  have ho : IsOpen {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} := isOpen_Ioo.preimage continuous_im
  have hzS : z ∈ complexStrip ∩ V := ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hnh : complexStrip ∈ 𝓝 z := mem_of_superset (ho.mem_nhds hz.1) (fun _ hw ↦ Ioo_subset_Icc_self hw)
  have hvc : MDifferentiableAt IC I (v ∘ L) z :=
    (hv.contMDiffAt (inter_mem hnh (hV.mem_nhds hz.2))).mdifferentiableAt (by simp)
  have hLinv : MDifferentiableAt IR IC (Complex.equivRealProdCLM.symm) (L z) :=
    (Complex.equivRealProdCLM.symm.contDiff.contMDiff :
      ContMDiff IR IC ∞ Complex.equivRealProdCLM.symm).mdifferentiableAt (by simp)
  have hvr : MDifferentiableAt IR I v (L z) := by
    have hc := (show MDifferentiableAt IC I (v ∘ L) (Complex.equivRealProdCLM.symm (L z)) by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hvc).comp (L z) hLinv
    simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using hc
  let χ := extChartAt I (v (L z))
  have hmem : z ∈ (complexStrip ∩ V) ∩ (v ∘ L) ⁻¹' χ.source :=
    ⟨hzS,mem_extChartAt_source _⟩
  have hfirst := HigherConvergence.tendstoLocallyUniformlyOn_fderivWithin_of_first_jets
    (D := complexStrip) (U := (complexStrip ∩ V) ∩ (v ∘ L) ⁻¹' χ.source)
    (fun w hw ↦ Extraction.uniqueDiffOn_complexStrip w hw.1.1) (hjet (v (L z)))
  have hjd := hfirst.tendsto_at hmem
  simp only [fderivWithin_of_mem_nhds hnh] at hjd
  have hread (f : R2 → M) :
      fderiv ℝ (χ ∘ f) (L z) =
        (fderiv ℝ (χ ∘ f ∘ L) z).comp (Complex.equivRealProdCLM.symm : R2 →L[ℝ] ℂ) := by
    have hh := Complex.equivRealProdCLM.symm.comp_right_fderiv
      (f := χ ∘ f ∘ L) (x := L z)
    simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.symm_apply_apply] using hh
  have hjr : Tendsto (fun n ↦ fderiv ℝ (χ ∘ stripMap (u n).map) (L z)) atTop
      (𝓝 (fderiv ℝ (χ ∘ v) (L z))) := by
    simp_rw [hread]
    have hc : Continuous (fun A : ℂ →L[ℝ] E ↦
        A.comp (Complex.equivRealProdCLM.symm : R2 →L[ℝ] ℂ)) :=
      continuous_id.clm_comp continuous_const
    exact (hc.tendsto _).comp hjd
  exact continuation_equation_of_pointwise_first_jet hω u hz.1 hvr
    (hval.tendsto_at hzS) hjr

/-- Consume the checked complex graph upgrade and recover the original
real-source continuation equation and both literal moving traces. -/
theorem continuation_native_limit_from_complex_upgrade
    (hω : form.IsNondegenerate)
    (u : ℕ → ContinuationStrip D lower upper input output)
    {v : R2 → M} {V : Set R2} (hV : IsOpen V)
    (hClosed₀ : ∀ s, IsClosed (lower s)) (hClosed₁ : ∀ s, IsClosed (upper s))
    (hval : TendstoLocallyUniformlyOn (fun n ↦ stripMap (u n).map) v atTop (closedStrip ∩ V))
    (hv : ContMDiffOn IC I ∞ (v ∘ L) (complexStrip ∩ L ⁻¹' V))
    (hjet : ∀ (p : M) (k : ℕ), TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ stripMap (u n).map ∘ L) complexStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v ∘ L) complexStrip) atTop
      ((complexStrip ∩ L ⁻¹' V) ∩ (v ∘ L) ⁻¹' (extChartAt I p).source)) :
    ContMDiffOn IR I ∞ v (closedStrip ∩ V) ∧
    (∀ z ∈ openStrip ∩ V,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((D.complexStructure.freezeSmooth z).almostComplexStructureAt (v z))
        (form.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ D.hamiltonian (w, x)) v z).toLinearMap) ∧
    (∀ z ∈ closedStrip ∩ V, z.2 = 0 → v z ∈ lower (stripParameter z.1)) ∧
    (∀ z ∈ closedStrip ∩ V, z.2 = 1 → v z ∈ upper (stripParameter z.1)) := by
  have hMap : MapsTo L (complexStrip ∩ L ⁻¹' V) (closedStrip ∩ V) := fun _ hz ↦ ⟨hz.1,hz.2⟩
  have hc := hval.comp L hMap Complex.equivRealProdCLM.continuous.continuousOn
  have heq := continuation_equation_of_complex_window_jets hω u
    (hV.preimage Complex.equivRealProdCLM.continuous) hv hc (fun p ↦ hjet p 1)
  have heL : ContMDiff IR IC ∞ Complex.equivRealProdCLM.symm :=
    Complex.equivRealProdCLM.symm.contDiff.contMDiff
  have hs : ContMDiffOn IR I ∞ v (closedStrip ∩ V) := by
    have hh := hv.comp heL.contMDiffOn (show MapsTo Complex.equivRealProdCLM.symm
        (closedStrip ∩ V) (complexStrip ∩ L ⁻¹' V) from fun z hz ↦ by
      exact ⟨hz.1,by simpa only [Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hz.2⟩)
    simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using hh
  obtain ⟨ht₀,ht₁⟩ := continuation_limit_original_traces hClosed₀ hClosed₁ hval
  refine ⟨hs,?_,ht₀,ht₁⟩
  intro z hz
  have hzc : Complex.equivRealProdCLM.symm z ∈
      {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∩ L ⁻¹' V :=
    ⟨hz.1,by simpa only [Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hz.2⟩
  exact (ContinuousLinearEquiv.apply_symm_apply L z) ▸ heq _ hzc

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_equation_of_complex_window_jets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_equation_of_complex_window_jets


/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_native_limit_from_complex_upgrade' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_native_limit_from_complex_upgrade
