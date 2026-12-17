module

public import JainFirst.Unconditional.CompactHomotopySmallEnergy.Family
public import JainFirst.Unconditional.CompactHomotopySmallEnergy.Models

import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff

/-!
# An exact graph for a translated parameter family

The auxiliary plane has constant value (a,0). The next plane records
the actual source displaced by b. The derivative in that plane is still
the identity. The graph equation is equivalent to the physical equation
with precisely these two parameters.
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CompactHomotopyEquationPassage

open ContinuationHomotopySmallEnergy Floer Floer.V4 _root_.JainFirst.Pairwise Pairwise.GraphTrace
  Pairwise.NativeCylindricalSelectedComparison Pairwise.NativeRelativeContinuation
  ContinuationCentralSmallEnergy ContinuationChordEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "Ib" => 𝓘(ℝ, R2)
local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, R2) I

local notation "Ip" => ModelWithCorners.prod 𝓘(ℝ, R2) Ig

/-- Keep the physical curve as the last component. -/
def lifted (a b : ℝ) (w : R2 → M) : R2 → R2 × (R2 × M) :=
  frozenFamilyLift a (fun z ↦ (z+(b,0),w z))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem lifted_smooth (a b : ℝ) {w : R2 → M} {U : Set R2}
    (hw : ContMDiffOn Ib I ∞ w U) :
    ContMDiffOn Ib Ip ∞ (lifted a b w) U := by
  have hs : ContMDiff Ib Ib ∞ (fun z : R2 ↦ z+(b,0)) :=
    (contDiff_id.add contDiff_const).contMDiff
  exact frozenFamilyLift_smooth_on (hs.contMDiffOn.prodMk hw) a

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem lifted_derivative (a b : ℝ) {w : R2 → M} {z : R2}
    (hw : MDifferentiableAt Ib I w z) (v : R2) :
    mfderiv Ib Ip (lifted a b w) z v = (0,v,mfderiv Ib I w z v) := by
  let f := fun q : R2 ↦ q+(b,0)
  have hd : MDifferentiableAt Ib Ib f z :=
    mdifferentiableAt_iff_differentiableAt.mpr (differentiableAt_id.add_const _)
  have hdf : mfderiv Ib Ib f z = ContinuousLinearMap.id ℝ R2 := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (fun q ↦ id q+(b,0)) z = _
    exact ((hasFDerivAt_id (𝕜 := ℝ) z).add_const (b,0)).fderiv
  unfold lifted
  erw [frozenFamilyLift_mfderiv (hd.prodMk hw),mfderiv_prodMk hd hw,hdf]
  rfl

omit [FiniteDimensional ℝ E] in
theorem physical_equation_iff (D : ContinuationData form) {w : R2 → M} {z : R2} :
    ContinuationEquationAt D w z ↔
      mfderiv Ib I w z (0,1) =
        D.complexStructure.tangentEndomorphism (z,w z) (mfderiv Ib I w z (1,0)) +
          form.hamiltonianVectorField (fun x ↦ D.hamiltonian (z,x)) (w z) := by
  rw [continuationEquationAt_iff]
  let X := form.hamiltonianVectorField (fun x ↦ D.hamiltonian (z,x)) (w z)
  let J := D.complexStructure.tangentEndomorphism (z,w z)
  constructor
  · intro he
    have h := congrArg J he
    rw [map_add, ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply,
      map_zero] at h
    have hs : J (mfderiv Ib I w z (1,0)) = mfderiv Ib I w z (0,1) - X :=
      sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h)
    exact (sub_eq_iff_eq_add).1 hs.symm
  · intro h
    rw [h,add_sub_cancel_right,
      ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply,add_neg_cancel]

theorem lifted_equation_iff (hf : form.IsNondegenerate) (F : SmoothFamily form)
    (a b : ℝ) {w : R2 → M} {z : R2} (hw : MDifferentiableAt Ib I w z) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((frozenFamilyStructure (physicalGraphFamily hf F)).almostComplexStructureAt
        (lifted a b w z)) (mfderiv Ib Ip (lifted a b w) z).toLinearMap ↔
      ContinuationEquationAt ((sourceShiftSmoothFamily F b).data a) w z := by
  rw [isComplexLinearMap_stdComplexLine_iff,physical_equation_iff]
  simp only [ContinuousLinearMap.coe_coe, stdComplexLineReal_eq, stdComplexLineImag_eq,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
  erw [lifted_derivative a b hw,lifted_derivative a b hw]
  let t : R2 := z+(b,0)
  let D := F.data a
  let X := form.hamiltonianVectorField (fun x ↦ D.hamiltonian (t,x)) (w z)
  let J := D.complexStructure.tangentEndomorphism (t,w z)
  have hread : AgreesAt ((sourceShiftSmoothFamily F b).data a) D z t := by
    rw [show t = (z.1+b,z.2) by ext <;> simp [t]]
    exact sourceShiftSmoothFamily_agrees F b a z
  have hH := funext (hread.1)
  have hJ := hread.2 (w z)
  erw [hH,hJ]
  have hG : continuationPhysicalGraphACS hf D (t,w z)
      ((1,0),mfderiv Ib I w z (1,0)) =
      ((0,1),J (mfderiv Ib I w z (1,0))+X) := by
    change physicalGraphEndomorphism ((AlmostComplexStructure.product ℝ).constSmooth)
      D.complexStructure _ (t,w z) _ = _
    rw [physicalGraphEndomorphism_apply]
    simp only [AlmostComplexStructure.constSmooth_apply, AlmostComplexStructure.product_apply,
      neg_zero,zero_smul,sub_zero,one_smul]
    rfl
  have hstep :
      (frozenFamilyStructure (physicalGraphFamily hf F)).toEndomorphism (lifted a b w z)
        (0,(1,0),mfderiv Ib I w z (1,0)) =
      (0,(0,1),J (mfderiv Ib I w z (1,0))+X) := by
    refine (frozenFamilyStructure_apply (physicalGraphFamily hf F)
      ((a,0),t,w z) (0 : R2) ((1,0),mfderiv Ib I w z (1,0))).trans ?_
    exact Prod.ext (Prod.ext neg_zero rfl)
      ((physicalGraphFamily_apply hf F ((a,0),t,w z)
        ((1,0),mfderiv Ib I w z (1,0))).trans hG)
  rw [hstep]
  constructor
  · exact fun h ↦ congrArg (fun p : R2 × (R2 × E) ↦ p.2.2) h
  · exact fun h ↦ Prod.ext rfl (Prod.ext rfl h)

end JainFirst.Unconditional.CompactHomotopyEquationPassage
