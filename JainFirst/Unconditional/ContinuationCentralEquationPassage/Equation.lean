module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.LocalReading
public import JainFirst.StripBubble3Tangent

/-! The original Hamiltonian and complex structure survive a canonical-chart
first-jet limit at unchanged source points. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology TauCeti

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer StripCompactness ContinuationCentralSmallEnergy

set_option autoImplicit false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)

theorem continuation_equation_of_pointwise_first_jet (hω : form.IsNondegenerate)
    (u : ℕ → ContinuationStrip D lower upper input output)
    {v : R2 → M} {z : R2} (hz : z ∈ openStrip)
    (hv : MDifferentiableAt IR I v z)
    (hval : Tendsto (fun n ↦ stripMap (u n).map z) atTop (𝓝 (v z)))
    (hj : Tendsto (fun n ↦ fderiv ℝ (extChartAt I (v z) ∘ stripMap (u n).map) z)
      atTop (𝓝 (fderiv ℝ (extChartAt I (v z) ∘ v) z))) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((D.complexStructure.freezeSmooth z).almostComplexStructureAt (v z))
      (form.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ D.hamiltonian (w, x)) v z).toLinearMap := by
  let f : ℕ → R2 → M := fun n ↦ stripMap (u n).map
  let J := D.complexStructure.freezeSmooth z
  let K : R2 → M → ℝ := fun w x ↦ D.hamiltonian (w,x)
  let R : TangentBundle I M → TangentBundle I M :=
    fun p ↦ TotalSpace.mk' E p.proj (J p.proj p.2)
  have hR : ContMDiff I.tangent I.tangent ∞ R :=
    (J.toEndomorphism.contMDiff.comp (contMDiff_proj (TangentSpace I))).clm_bundle_apply contMDiff_id
  have hn : (closedStrip : Set R2) ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
      (fun _ hw ↦ Ioo_subset_Icc_self hw)
  have hL (a : R2) := tendsto_tangent_of_chart_derivatives (u := f) (x := z)
    (Eventually.of_forall fun n ↦ ((u n).smooth.contMDiffAt hn).mdifferentiableAt (by simp))
    hv hval hj a
  have hXt : Continuous (fun p : R2 × M ↦
      (⟨p.2, form.hamiltonianVectorField (K p.1) p.2⟩ : TangentBundle I M)) := by
    have hc : ContMDiff ((IR).prod I) 𝓘(ℝ) 1 (Function.uncurry K) :=
      D.hamiltonian.contMDiff.of_le (by simp)
    exact (hω.contMDiff_hamiltonianVectorField_uncurry (n := 0) (by simp) hc).continuous
  have hXs : Continuous (fun p : R2 × M ↦
      (⟨p.2, form.hamiltonianVectorField (fun _ ↦ 0) p.2⟩ : TangentBundle I M)) := by
    have h : Continuous (fun p : R2 × M ↦ (⟨p.2, (0 : TangentSpace I p.2)⟩ : TangentBundle I M)) :=
      (Bundle.Trivialization.continuous_zeroSection ℝ (F := E) (E := TangentSpace I)).comp continuous_snd
    simpa only [SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply] using h
  have hP (a : R2) :
      Tendsto (fun n ↦ (⟨f n z, form.perturbedMFDeriv (fun _ _ ↦ 0) K (f n) z a⟩ :
        TangentBundle I M)) atTop
        (𝓝 ⟨v z, form.perturbedMFDeriv (fun _ _ ↦ 0) K v z a⟩) := by
    rw [SmoothTwoForm.perturbedMFDeriv_apply]
    exact form.tendsto_perturbedMFDeriv (u := f) (z := fun _ ↦ z) tendsto_const_nhds
      hL hXs.continuousAt hXt.continuousAt a
  have him := hP (0,1)
  have hre : Tendsto (fun n ↦ (⟨f n z, form.perturbedMFDeriv (fun _ _ ↦ 0) K (f n) z (0,1)⟩ :
      TangentBundle I M)) atTop
      (𝓝 (R (⟨v z, form.perturbedMFDeriv (fun _ _ ↦ 0) K v z (1,0)⟩ : TangentBundle I M))) := by
    refine ((hR.continuous.continuousAt.tendsto).comp (hP (1,0))).congr' ?_
    apply Eventually.of_forall
    intro n
    have he := continuation_intrinsic_equation (u n) hz
    rw [isComplexLinearMap_stdComplexLine_iff] at he
    simp only [ContinuousLinearMap.coe_coe, stdComplexLineReal_eq, stdComplexLineImag_eq,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at he
    exact congrArg (fun w : TangentSpace I (f n z) ↦
      (⟨f n z, w⟩ : TangentBundle I M)) he.symm
  rw [isComplexLinearMap_stdComplexLine_iff]
  simp only [ContinuousLinearMap.coe_coe, stdComplexLineReal_eq, stdComplexLineImag_eq,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
  let T := trivializationAt E (TangentSpace I) (v z)
  have hzT : v z ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt E _ (v z)
  have hre' : Tendsto (fun n ↦ (⟨f n z, form.perturbedMFDeriv (fun _ _ ↦ 0) K (f n) z (0,1)⟩ :
      TangentBundle I M)) atTop
      (𝓝 ⟨v z, J (v z) (form.perturbedMFDeriv (fun _ _ ↦ 0) K v z (1,0))⟩) := hre
  apply (T.continuousLinearEquivAt ℝ (v z) hzT).injective
  simp only [Trivialization.coe_continuousLinearEquivAt_eq _ hzT]
  exact tendsto_nhds_unique ((T.tendsto_mk_nhds_mk_iff ℝ hzT).1 him).2
    ((T.tendsto_mk_nhds_mk_iff ℝ hzT).1 hre').2

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_equation_of_pointwise_first_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.continuation_equation_of_pointwise_first_jet
