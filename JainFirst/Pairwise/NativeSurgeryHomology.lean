module

public import JainFirst.Pairwise.OpenCoverHomology
public import JainFirst.Pairwise.CollaredSurgeryEnd
public import JainFirst.Pairwise.NativeSurgeryAnnulus
public import TauCeti.AlgebraicTopology.Singular.Sphere

/-! # Integral first homology of the collared surgery handle

The maps and open subsets below are those of the constructed quotient,
with the complete torus and sphere collars and the actual attaching annuli.
No fundamental-group or loop-compression theorem is used.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Set Topology
open scoped unitInterval ContinuousMap

namespace JainFirst.Pairwise.DoubleMappingCylinder

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {X Y A : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace A] (f : C(A, X)) (g : C(A, Y))

/-- The actual external left end generates the first homology of the collared
handle whenever the attaching space is path connected and the right end has H₁=0. -/
theorem externalLeft_homologyOne_surjective [PathConnectedSpace A]
    (hY : IsZero ((TopCat.toSSet.obj (TopCat.of Y)).homology Zₘ 1)) :
    Function.Surjective (ContinuousMap.singularHomologyMap ℤ 1 (externalLeft f g)) := by
  let U := leftOpen (collarAttach f) (collarAttach g)
  let V := rightOpen (collarAttach f) (collarAttach g)
  let e : V ≃ₕ Y :=
    (rightEquiv (collarAttach f) (collarAttach g)).trans (productIntervalEquiv Y)
  have hV : IsZero ((TopCat.toSSet.obj (TopCat.of V)).homology Zₘ 1) :=
    hY.of_iso (e.singularHomologyIso Zₘ 1)
  let : PathConnectedSpace ↥(V ∩ U) := by
    apply isPathConnected_iff_pathConnectedSpace.mp
    simpa [U, V, Set.inter_comm] using
      (isPathConnected_overlap (f := collarAttach f) (g := collarAttach g))
  have hUV : U ∪ V = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    exact open_cover q
  have hU := OpenCoverHomology.inclusion_homologyOne_surjective
    (X := TopCat.of (Collared f g)) isOpen_leftOpen isOpen_rightOpen hUV hV
  let r : C(U, X) := ContinuousMap.fst.comp (leftCollarCoordinates f g)
  have hfac : (ContinuousMap.subtypeVal U).comp (externalRetraction f g) =
      (externalLeft f g).comp r := by
    apply ContinuousMap.ext
    intro q
    change left (collarAttach f) (collarAttach g)
      ((leftCollarCoordinates f g q).1, externalTime (1, (leftCollarCoordinates f g q).2)) =
        left (collarAttach f) (collarAttach g) ((leftCollarCoordinates f g q).1, 0)
    rw [externalTime_finish]
  have H := (ContinuousMap.Homotopy.refl (ContinuousMap.subtypeVal U)).comp
    (externalDeformation f g).toHomotopy
  have hhom := ContinuousMap.singularHomologyMap_eq_of_homotopic ℤ 1 ⟨H⟩
  simp only [ContinuousMap.comp_id] at hhom
  rw [hfac] at hhom
  intro z
  obtain ⟨a, ha⟩ := hU z
  refine ⟨ContinuousMap.singularHomologyMap ℤ 1 r a, ?_⟩
  rw [← ContinuousMap.singularHomologyMap_comp, ← hhom]
  exact ha

end JainFirst.Pairwise.DoubleMappingCylinder

namespace JainFirst.Pairwise.NativeSurgeryHomology

open DoubleMappingCylinder NativeSurgeryHandle
local notation "Zₘ" => ModuleCat.of ℤ ℤ

local instance : PathConnectedSpace I :=
  isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by norm_num⟩)

/-- Vanishing of H₁ for the actual sphere end, using sphere homology. -/
theorem sphere_homologyOne_zero :
    IsZero ((TopCat.toSSet.obj (TopCat.of UnitSphere)).homology Zₘ 1) := by
  exact (ContinuousMap.HomotopyEquiv.refl UnitSphere).isZero_singularHomology_of_sphere_of_ne Zₘ (n := 2)
      (by simp [Vec3]) (by decide) (by decide)

/-- The complete incoming torus generates H₁ of the actual collared quotient
with the native torus and antidiagonal annular attaching maps. -/
theorem torusEnd_homologyOne_surjective :
    Function.Surjective (ContinuousMap.singularHomologyMap ℤ 1
      (externalLeft torusAttach sphereAttach)) :=
  externalLeft_homologyOne_surjective torusAttach sphereAttach sphere_homologyOne_zero

end JainFirst.Pairwise.NativeSurgeryHomology
