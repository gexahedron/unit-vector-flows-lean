module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.LocalReading
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! Local energy statements for the original continuation equation at a
punctured limit. No full compactified ContinuationStrip is assumed for v. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)

/-- The density of the local limiting continuation equation is exactly the
original symplectic pairing of its length derivative and perturbed time derivative. -/
theorem limiting_continuation_density_eq_literal (v : R2 → M) (z : R2) :
    form.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ D.hamiltonian (w,x)) v z =
      form.eval₂ (v z) (mfderiv IR I v z (1,0))
        (mfderiv IR I v z (0,1) -
          form.hamiltonianVectorField (fun x ↦ D.hamiltonian (z,x)) (v z)) := by
  rw [SmoothTwoForm.floerEnergyDensity_def,
    SmoothTwoForm.perturbedMFDeriv_apply_stdComplexLineReal,
    SmoothTwoForm.perturbedMFDeriv_apply_stdComplexLineImag]
  simp only [SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero,
    stdComplexLineReal_eq,stdComplexLineImag_eq]

/-- Every solution point of the exact fixed continuation problem has
nonnegative native density, even when the map is only a punctured local limit. -/
theorem limiting_continuation_density_nonneg (hf : form.IsNondegenerate)
    {v : R2 → M} {z : R2}
    (hEq : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((D.complexStructure.freezeSmooth z).almostComplexStructureAt (v z))
      (form.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ D.hamiltonian (w,x)) v z).toLinearMap) :
    0 ≤ form.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ D.hamiltonian (w,x)) v z := by
  refine SmoothTwoForm.floerEnergyDensity_nonneg hf ?_ hEq
  intro a ha
  simpa only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
    ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply,
    ContMDiffAlmostComplexStructureFamily.tangentEndomorphism]
    using D.tame z (v z) a ha

/-- The native local Floer equation itself gives nonnegative original
density. This formulation needs neither a full strip nor nondegeneracy
separate from the tame continuation datum. -/
theorem limiting_continuation_literal_density_nonneg_of_equation
    {v : R2 → M} {z : R2}
    (hEq : mfderiv IR I v z (1,0) +
      D.complexStructure.tangentEndomorphism (z,v z)
        (mfderiv IR I v z (0,1) -
          form.hamiltonianVectorField (fun x ↦ D.hamiltonian (z,x)) (v z)) = 0) :
    0 ≤ form.eval₂ (v z) (mfderiv IR I v z (1,0))
      (mfderiv IR I v z (0,1) -
        form.hamiltonianVectorField (fun x ↦ D.hamiltonian (z,x)) (v z)) := by
  have ht := eq_neg_of_add_eq_zero_left hEq
  have htime : mfderiv IR I v z (0,1) -
      form.hamiltonianVectorField (fun x ↦ D.hamiltonian (z,x)) (v z) =
      D.complexStructure.tangentEndomorphism (z,v z) (mfderiv IR I v z (1,0)) := by
    rw [ht,map_neg,ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply,neg_neg]
  rw [htime]
  by_cases h : mfderiv IR I v z (1,0) = 0
  · simp [h]
  · exact (D.tame z (v z) _ h).le

/-- The intrinsic and native local formulations have the same nonnegative
continuation density at every point satisfying the original equation. -/
theorem limiting_continuation_density_nonneg_of_equation
    {v : R2 → M} {z : R2}
    (hEq : mfderiv IR I v z (1,0) +
      D.complexStructure.tangentEndomorphism (z,v z)
        (mfderiv IR I v z (0,1) -
          form.hamiltonianVectorField (fun x ↦ D.hamiltonian (z,x)) (v z)) = 0) :
    0 ≤ form.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ D.hamiltonian (w,x)) v z := by
  rw [limiting_continuation_density_eq_literal]
  exact limiting_continuation_literal_density_nonneg_of_equation hEq

/-- Original continuation energy is nonnegative on every measurable local
source region carrying the exact equation of the punctured limit. -/
theorem limiting_continuation_local_energy_nonneg (hf : form.IsNondegenerate)
    {v : R2 → M} {S : Set R2} (hS : MeasurableSet S)
    (hEq : ∀ z ∈ S, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((D.complexStructure.freezeSmooth z).almostComplexStructureAt (v z))
      (form.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ D.hamiltonian (w,x)) v z).toLinearMap) :
    0 ≤ ∫ z in S, form.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w x ↦ D.hamiltonian (w,x)) v z :=
  integral_nonneg_of_ae (ae_restrict_of_forall_mem hS fun z hz ↦
    limiting_continuation_density_nonneg hf (hEq z hz))

variable [FiniteDimensional ℝ E]

/-- On an open window where the original local limit is C¹, its actual
nonautonomous continuation density is continuous. -/
theorem limiting_continuation_density_continuousOn (hf : form.IsNondegenerate)
    {v : R2 → M} {U : Set R2} (hU : IsOpen U) (hv : ContMDiffOn IR I 1 v U) :
    ContinuousOn (form.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ D.hamiltonian (w,x)) v) U := by
  have hXt : Continuous (fun p : R2 × M ↦
      (⟨p.2, form.hamiltonianVectorField (fun x ↦ D.hamiltonian (p.1,x)) p.2⟩ :
        TangentBundle I M)) := by
    have hc : ContMDiff ((IR).prod I) 𝓘(ℝ) 1
        (Function.uncurry (fun w x ↦ D.hamiltonian (w,x))) :=
      D.hamiltonian.contMDiff.of_le (by simp)
    exact (hf.contMDiff_hamiltonianVectorField_uncurry (n := 0) (by simp) hc).continuous
  have hXs : Continuous (fun p : R2 × M ↦
      (⟨p.2, form.hamiltonianVectorField (fun _ ↦ 0) p.2⟩ : TangentBundle I M)) := by
    have h : Continuous (fun p : R2 × M ↦ (⟨p.2,(0 : TangentSpace I p.2)⟩ : TangentBundle I M)) :=
      (Bundle.Trivialization.continuous_zeroSection ℝ (F := E) (E := TangentSpace I)).comp continuous_snd
    simpa only [SmoothTwoForm.hamiltonianVectorField_const,Pi.zero_apply] using h
  exact form.continuousOn_floerEnergyDensity hU hv hXs.continuousOn hXt.continuousOn

/-- All compact subsets of the smooth punctured source have finite
original continuation energy. No global limit strip or end data is needed. -/
theorem limiting_continuation_density_integrableOn_compact (hf : form.IsNondegenerate)
    {v : R2 → M} {U Q : Set R2} (hU : IsOpen U) (hv : ContMDiffOn IR I 1 v U)
    (hQ : IsCompact Q) (hQU : Q ⊆ U) :
    IntegrableOn (form.floerEnergyDensity (fun _ _ ↦ 0) (fun w x ↦ D.hamiltonian (w,x)) v) Q :=
  ((limiting_continuation_density_continuousOn hf hU hv).mono hQU).integrableOn_compact hQ

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.limiting_continuation_density_eq_literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.limiting_continuation_density_eq_literal

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.limiting_continuation_density_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.limiting_continuation_density_nonneg

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.limiting_continuation_density_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.limiting_continuation_density_continuousOn

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.limiting_continuation_density_integrableOn_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.limiting_continuation_density_integrableOn_compact


/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.limiting_continuation_literal_density_nonneg_of_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.limiting_continuation_literal_density_nonneg_of_equation

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.limiting_continuation_density_nonneg_of_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.limiting_continuation_density_nonneg_of_equation


/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.limiting_continuation_local_energy_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.limiting_continuation_local_energy_nonneg
