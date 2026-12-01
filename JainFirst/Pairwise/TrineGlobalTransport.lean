module

public import JainFirst.Pairwise.TrineGlobalData
public import JainFirst.Pairwise.TrineAmbientNativeStrips

/-! Transport of the balanced equation to the single global datum near either
of the two clean circles. The maps and Hamiltonian fields are the concrete
sphere-valued ones. -/

@[expose] public noncomputable section

open Set TopologicalSpace TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.TrineAmbient

open Floer
set_option backward.isDefEq.respectTransparency false

local notation "IS" => 𝓘(ℝ, Space)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The two product charts, indexed by whether the last sphere factors are swapped. -/
def circleMap (other : Bool) : ambientDomain → TrineProduct :=
  if other then otherAmbientMap else ambientMap

theorem contMDiff_circleMap (other : Bool) : ContMDiff IS I₃ ∞ (circleMap other) := by
  cases other
  · exact contMDiff_ambientMap
  · exact contMDiff_otherAmbientMap

theorem circleMap_area (other : Bool) (z : ambientDomain) (v w : TangentSpace IS z) :
    (show ℝ from trineProductForm.eval₂ (circleMap other z)
      (mfderiv IS I₃ (circleMap other) z v)
      (mfderiv IS I₃ (circleMap other) z w)) = area v w := by
  cases other
  · exact ambientMap_area z v w
  · exact otherAmbientMap_area z v w

theorem globalHamiltonian_vectorField_swapLast (ε : ℝ) (x : TrineProduct) :
    trineProductForm.hamiltonianVectorField (globalHamiltonian ε) (swapLast x) =
      mfderiv I₃ I₃ swapLast x
        (trineProductForm.hamiltonianVectorField (globalHamiltonian ε) x) := by
  have h := ambientForm_nondegenerate.mfderiv_hamiltonianVectorField_comp (x := x)
    ambientForm_nondegenerate swapLast.contMDiff swapLast_pullback_form
    ((swapLast.isInvertible_mfderiv (by simp)).surjective)
    ((contMDiff_globalHamiltonian ε).mdifferentiableAt (by simp))
  have he : globalHamiltonian ε ∘ swapLast = globalHamiltonian ε :=
    funext (globalHamiltonian_swapLast ε)
  rw [he] at h
  exact h.symm

theorem globalHamiltonian_circleMap_vectorField (other : Bool) (ε : ℝ)
    (z : ambientDomain) (hz : |sphereCoordinate 2 (ambientMap z).1| < 1/2) :
    trineProductForm.hamiltonianVectorField (globalHamiltonian ε) (circleMap other z) =
      mfderiv IS I₃ (circleMap other) z (balancedVector ε z) := by
  cases other
  · exact globalHamiltonian_vectorField ε z hz
  · change trineProductForm.hamiltonianVectorField (globalHamiltonian ε)
      (swapLast (ambientMap z)) = mfderiv IS I₃ (swapLast ∘ ambientMap) z _
    rw [globalHamiltonian_vectorField_swapLast,globalHamiltonian_vectorField ε z hz]
    exact (mfderiv_comp_apply z (swapLast.mdifferentiable (by simp) _)
      (contMDiff_ambientMap.mdifferentiableAt (by simp)) _).symm

theorem globalStructure_circleMap_transport (other : Bool) (z : ambientDomain)
    (hz : ambientMap z ∈ globalTube) (v : TangentSpace IS z) :
    globalStructure (circleMap other z) (mfderiv IS I₃ (circleMap other) z v) =
      mfderiv IS I₃ (circleMap other) z (fullLinearJ v) := by
  cases other
  · exact globalStructure_transport z hz v
  · exact globalStructure_other_transport z hz v

/-- The global Floer residual is the transported balanced residual. -/
theorem globalData_circleMap_residual (other : Bool) (ε t : ℝ) (z : ambientDomain)
    (hz : ambientMap z ∈ globalTube) (hh : |sphereCoordinate 2 (ambientMap z).1| < 1/2)
    (a b : Space) :
    mfderiv IS I₃ (circleMap other) z a +
      (globalData ε).complexStructure.tangentEndomorphism (t,circleMap other z)
        (mfderiv IS I₃ (circleMap other) z b -
          trineProductForm.hamiltonianVectorField
            (fun x ↦ (globalData ε).hamiltonian (t,x)) (circleMap other z)) =
      mfderiv IS I₃ (circleMap other) z
        (a + fullLinearJ (b-balancedVector ε z)) := by
  erw [globalData_structure]
  simp only [globalData_hamiltonian]
  rw [globalHamiltonian_circleMap_vectorField other ε z hh,← map_sub]
  rw [map_add]
  congr 1
  exact globalStructure_circleMap_transport other z hz _

/-- The actual perturbed symplectic area density is preserved. -/
theorem globalData_circleMap_density (other : Bool) (ε t : ℝ) (z : ambientDomain)
    (hh : |sphereCoordinate 2 (ambientMap z).1| < 1/2) (a b : Space) :
    (show ℝ from trineProductForm.eval₂ (circleMap other z)
      (mfderiv IS I₃ (circleMap other) z a)
      (mfderiv IS I₃ (circleMap other) z b -
        trineProductForm.hamiltonianVectorField
          (fun x ↦ (globalData ε).hamiltonian (t,x)) (circleMap other z))) =
      area a (b-balancedVector ε z) := by
  simp only [globalData_hamiltonian]
  rw [globalHamiltonian_circleMap_vectorField other ε z hh,← map_sub]
  exact circleMap_area other z a (b-balancedVector ε z)

theorem axisPoint_mem_globalTube (q : ℝ) : ambientMap (axisPoint q) ∈ globalTube := by
  apply cleanCircle_subset_globalTube
  rw [cleanCircle_eq_axis_range]
  exact ⟨q,rfl⟩

theorem axisPoint_firstHeight (q : ℝ) :
    |sphereCoordinate 2 (ambientMap (axisPoint q)).1| < 1/2 := by
  have h := (axisPoint_boundaries q).2.1
  change sphereCoordinate 2 (ambientMap (axisPoint q)).1=0 at h
  rw [h]
  norm_num

theorem circleMap_axisPoint_boundaries (other : Bool) (q : ℝ) :
    trineMoment (circleMap other (axisPoint q))=0 ∧
      (((circleMap other (axisPoint q)).1 : Vec3) 2=0 ∧
       ((circleMap other (axisPoint q)).2.1 : Vec3) 2=0 ∧
       ((circleMap other (axisPoint q)).2.2 : Vec3) 2=0) := by
  cases other
  · exact axisPoint_boundaries q
  · exact swapLast_boundaries _ (axisPoint_boundaries q)

end JainFirst.Pairwise.TrineAmbient
