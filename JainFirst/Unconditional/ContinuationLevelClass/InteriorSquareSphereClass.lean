module

public import JainFirst.Unconditional.ContinuationLevelClass.InteriorSphereOrientation
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorSquareExteriorClass
import all JainFirst.Unconditional.ContinuationLevelClass.InteriorSquareExteriorClass
import all JainFirst.SquareRelativeClass
import all TauCeti.Topology.Category.TopPair

/-!
# Absolute class of the actual interior spherical piece

The same original continuous cap is evaluated on the compact square
and on the standard oriented sphere. The square's two signed triangles
have exactly the absolute sphere class, not only its area or degree.
The only auxiliary relative point is the actual attaching value.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory HomologicalComplex Metric Set TauCeti Topology
open scoped unitInterval

namespace JainFirst.Unconditional.ContinuationLevelClass

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of X)) Zₘ
local notation "Cᵣ" P => TopPair.singularChainComplex P Zₘ
abbrev nativePointPair (M : Type) [TopologicalSpace M] (p : M) : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of M) {p}

variable {M : Type} [TopologicalSpace M]

/-- The genuine closed sphere's class projected to its attaching
point agrees with the actual positive square on the same map. -/
theorem supportedSphere_relativeClass_eq_square
    (f : C(OnePoint ℂ,M)) (p : M)
    (hInf : f OnePoint.infty = p) (hExt : ∀ z : ℂ, 1 ≤ ‖z‖ → f z = p) :
    ∃ j : squareBoundaryPair ⟶ nativePointPair M p,
      (∀ z : unitInterval × unitInterval,
        TopPair.Hom.fst j z = f (centeredInteriorSquare z)) ∧
      (nativePointPair M p).singularHomologyπ Zₘ 2
        (ContinuousMap.singularHomologyMap ℤ 2 f equatorRiemannSphereClass) =
        TopPair.singularHomologyMap j Zₘ 2 orientedSquareRelativeClass := by
  let e : C(ℂ,OnePoint ℂ) := ⟨fun z ↦ z,OnePoint.continuous_coe⟩
  let F : nativeDiskExteriorPair ⟶ nativePointPair M p :=
    TopPair.ofSubsetMap (TopCat.ofHom (f.comp e)) (fun z hz ↦ mem_singleton_iff.2 (hExt z hz))
  obtain ⟨d,hd,hS⟩ := affineSphere_relativeClass_eq_inner_disk_of_constant_exterior f p hInf hExt
  have hD : orientedDiskExteriorPair ≫ F = d := by
    apply TopPair.hom_ext_of_fst
    exact TopCat.ext fun x ↦ (hd x).symm
  refine ⟨centeredInteriorSquareExteriorPair ≫ F,fun _ ↦ rfl,?_⟩
  have he (A : TopPair.{0}) (g : A ⟶ nativeDiskExteriorPair)
      (v : ↥(A.singularHomology Zₘ 2)) :
      TopPair.singularHomologyMap F Zₘ 2 (TopPair.singularHomologyMap g Zₘ 2 v) =
        TopPair.singularHomologyMap (g ≫ F) Zₘ 2 v := by
    rw [TopPair.singularHomologyMap_comp]
    rfl
  have H := congrArg (TopPair.singularHomologyMap F Zₘ 2) centeredInteriorSquare_exteriorClass_eq_disk
  rw [he,he,hD] at H
  exact hS.trans H.symm

/-- The actual ambient singular cycle with these two oriented triangles
is exactly the positive absolute class of the same compactly supported
sphere. This is the cycle to use as the excised term in the original
labelled polygon group. -/
theorem supportedSphere_absoluteClass_eq_square_cycle
    (f : C(OnePoint ℂ,M)) (p : M)
    (hInf : f OnePoint.infty = p) (hExt : ∀ z : ℂ, 1 ≤ ‖z‖ → f z = p)
    (F : C(unitInterval × unitInterval,M))
    (hF : ∀ x, F x = f (centeredInteriorSquare x))
    (z : (Cₛ M).cycles 2) (hz : (Cₛ M).iCycles 2 z = squareTwoChain F) :
    (Cₛ M).homologyπ 2 z =
      ContinuousMap.singularHomologyMap ℤ 2 f equatorRiemannSphereClass := by
  obtain ⟨j,hj,hcls⟩ := supportedSphere_relativeClass_eq_square f p hInf hExt
  let P := nativePointPair M p
  let E := singularHomologyIsoOfSubsetSingleton Zₘ 1 p
  have hE : E.hom = P.singularHomologyπ Zₘ 2 :=
    singularHomologyIsoOfSubsetSingleton_hom Zₘ 1 p
  have hInj : Function.Injective (P.singularHomologyπ Zₘ 2) := by
    rw [← hE]
    exact (ModuleCat.mono_iff_injective _).1 (show Mono E.hom from inferInstance)
  apply hInj
  rw [hcls]
  apply (ModuleCat.mono_iff_injective _).1
    (show Mono ((Cᵣ P).homologyι 2) from inferInstance)
  rw [map_orientedSquareRelativeClass_rep j]
  have hEq : (TopPair.Hom.fst j).hom = F := ContinuousMap.ext fun x ↦ (hj x).trans (hF x).symm
  rw [hEq]
  have hp : (Cᵣ P).homologyι 2
      (P.singularHomologyπ Zₘ 2 ((Cₛ M).homologyπ 2 z)) =
      (Cᵣ P).pOpcycles 2 ((P.singularChainComplexπ Zₘ).f 2 ((Cₛ M).iCycles 2 z)) := by
    let C := (TopPair.toSSetPair.obj P).right.chainComplex Zₘ
    change (Cᵣ P).homologyι 2
      (homologyMap (P.singularChainComplexπ Zₘ) 2 (C.homologyπ 2 z)) =
        (Cᵣ P).pOpcycles 2 ((P.singularChainComplexπ Zₘ).f 2 (C.iCycles 2 z))
    rw [← ModuleCat.comp_apply,← ModuleCat.comp_apply,homologyπ_naturality_assoc,
      homology_π_ι,cyclesMap_i_assoc,ModuleCat.comp_apply]
    rfl
  rw [hp,hz]

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.supportedSphere_absoluteClass_eq_square_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.supportedSphere_absoluteClass_eq_square_cycle
