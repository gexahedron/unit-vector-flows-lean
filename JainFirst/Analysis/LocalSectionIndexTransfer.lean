module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-! A local commuting equation diagram transports the index of the actual
Fréchet derivative. The source change is differentiable with invertible
derivative, and the target change is a bounded linear isomorphism. -/

@[expose] public noncomputable section

open Filter Function Set
open scoped Topology

namespace JainFirst.Analysis

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- Prove index equality from an actual local change of section
coordinates, not from an assumed numerical index comparison. -/
theorem index_eq_of_local_section_morphism
    {W W' Y Y' : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W']
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    (f : W → Y) (g : W' → Y') (b : W) (c : W')
    (D : W' →L[ℝ] Y') (hD : HasFDerivAt g D c)
    (source : W ≃L[ℝ] W') (target : Y' ≃L[ℝ] Y)
    (change : W → W') (hChange : HasFDerivAt change source.toContinuousLinearMap b)
    (hCentre : change b = c)
    (hSection : f =ᶠ[𝓝 b] fun x ↦ target (g (change x))) :
    (fderiv ℝ f b).index = D.index := by
  have hD' : HasFDerivAt g D (change b) := by rwa [hCentre]
  have hDer : HasFDerivAt f
      ((target.toContinuousLinearMap.comp D).comp source.toContinuousLinearMap) b := by
    exact ((target.toContinuousLinearMap.hasFDerivAt).comp b
      (hD'.comp b hChange)).congr_of_eventuallyEq hSection
  rw [hDer.fderiv]
  simp only [ContinuousLinearMap.index_comp_equiv, ContinuousLinearMap.index_equiv_comp]

end JainFirst.Analysis

/-- info: 'JainFirst.Analysis.index_eq_of_local_section_morphism' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.index_eq_of_local_section_morphism
