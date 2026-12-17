module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.SmoothGraph
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.LocalReading
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! The physical graph of the original continuation strip is holomorphic for
the smooth graph structure defined by its original Hamiltonian. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "Ib" => 𝓘(ℝ, R2)
local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, R2) I

/-- Use the actual Hamiltonian on both source coordinates, without
dropping the moving-boundary source term or freezing a coefficient. -/
def continuationPhysicalGraphACS (hform : form.IsNondegenerate) (D : ContinuationData form) :
    SmoothAlmostComplexStructure Ig (R2 × M) :=
  physicalGraphACS ((AlmostComplexStructure.product ℝ).constSmooth) D.complexStructure
    (fun p ↦ form.hamiltonianVectorField (fun x ↦ D.hamiltonian (p.1, x)) p.2)
    (hform.contMDiff_hamiltonianVectorField_uncurry (J := Ib) (n := ∞)
      (by simp) (show ContMDiff Ig 𝓘(ℝ) ∞ (Function.uncurry
        (fun (z : R2) (x : M) ↦ D.hamiltonian (z, x))) from D.hamiltonian.contMDiff))

theorem continuation_physical_graph_equation (hform : form.IsNondegenerate)
    {D : ContinuationData form} {lower upper : ChordInterval → Set M}
    {input output : C(ChordInterval, M)} (u : ContinuationStrip D lower upper input output)
    {z : R2} (hz : z ∈ openStrip) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((continuationPhysicalGraphACS hform D).almostComplexStructureAt (z, stripMap u.map z))
      (mfderiv Ib Ig (fun p ↦ (p, stripMap u.map p)) z).toLinearMap := by
  have hO : IsOpen (openStrip : Set R2) := isOpen_Ioo.preimage continuous_snd
  have hsub : (openStrip : Set R2) ⊆ closedStrip := fun _ h ↦ ⟨h.1.le, h.2.le⟩
  have hu : MDifferentiableAt Ib I (stripMap u.map) z :=
    (u.smooth z (hsub hz)).mdifferentiableWithinAt (by simp) |>.mdifferentiableAt
      (Filter.mem_of_superset (hO.mem_nhds hz) hsub)
  have hg (v : R2) :
      (mfderiv Ib Ig (fun p ↦ (p, stripMap u.map p)) z v : R2 × E) =
        (v, (mfderiv Ib I (stripMap u.map) z v : E)) := by
    change (mfderiv Ib Ig (fun p ↦ (id p, stripMap u.map p)) z v : R2 × E) = _
    rw [mfderiv_prodMk mdifferentiableAt_id hu, mfderiv_id]
    rfl
  rw [isComplexLinearMap_stdComplexLine_iff]
  simp only [ContinuousLinearMap.coe_coe, stdComplexLineReal_eq, stdComplexLineImag_eq,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
  let B := (continuationPhysicalGraphACS hform D).toEndomorphism (z, stripMap u.map z)
  refine (hg (0,1)).trans (?_ : _ = B _)
  refine Eq.trans ?_ (congrArg B (hg (1,0)).symm)
  change _ = physicalGraphEndomorphism ((AlmostComplexStructure.product ℝ).constSmooth)
    D.complexStructure _ (z, stripMap u.map z) _
  rw [physicalGraphEndomorphism_apply]
  simp only [AlmostComplexStructure.constSmooth_apply, AlmostComplexStructure.product_apply,
    neg_zero, zero_smul, sub_zero, one_smul]
  refine Prod.ext rfl ?_
  have h := u.timeDerivative_eq_complexStructure hz
  rw [← sub_eq_iff_eq_add]
  exact h

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.continuation_physical_graph_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.continuation_physical_graph_equation
