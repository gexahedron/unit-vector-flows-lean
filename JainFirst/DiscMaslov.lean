module

public import JainFirst.DiscLocalHomology
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Naturality
public import TauCeti.LinearAlgebra.TotallyReal.Maslov.Disc
import TauCeti.AlgebraicTopology.Singular.Circle

/-!
# Winding on relative disc homology

The degree-one Hurewicz isomorphism makes counterclockwise winding a homomorphism on
circle homology. Composing with the connecting map gives the winding homomorphism on
the complex plane relative to its punctured plane.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Metric Set TauCeti TauCeti.HurewiczOne
open scoped unitInterval

namespace JainFirst

local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- The integral singular homology class of a based loop, with its forward parametrization. -/
@[expose]
def loopSingularHomologyClass {X : TopCat.{0}} {x : X} (γ : Path x x) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj Zₘ).obj X :=
  H₁AddEquivHomology X (loopClass γ)

/-- The forward class is the class of the singular chain of the loop. -/
theorem loopSingularHomologyClass_def {X : TopCat.{0}} {x : X} (γ : Path x x) :
    loopSingularHomologyClass γ = H₁AddEquivHomology X (loopClass γ) :=
  rfl

private def degreeAtOne :
    Additive (Group.Abelianization (FundamentalGroup Circle 1)) →+ ℤ :=
  (Group.Abelianization.lift (Circle.fundamentalGroupMulEquiv 1).toMonoidHom).toAdditive

/-- Winding on the first integral homology of the complex circle. -/
def circleHomologyWinding :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj Zₘ).obj (TopCat.of Circle) ⟶ Zₘ := by
  change ((singularChains ℤ).obj (TopCat.of Circle)).homology 1 ⟶ Zₘ
  let f := degreeAtOne.comp
    (hurewiczHomologyAddEquiv (X := TopCat.of Circle) 1).symm.toAddMonoidHom
  exact ModuleCat.ofHom
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun n x ↦ by
        rw [RingHom.id_apply]
        exact (congrArg f (int_smul_eq_zsmul _ n x)).trans
          ((f.map_zsmul n x).trans (int_smul_eq_zsmul _ n (f x)).symm) }

/-- Evaluating winding on the forward class of a loop gives its angle-lift degree. -/
theorem circleHomologyWinding_loopSingularHomologyClass {x : Circle} (γ : Path x x) :
    circleHomologyWinding (loopSingularHomologyClass (X := TopCat.of Circle) γ) =
      Circle.degree γ := by
  let p : Path x 1 := (PathConnectedSpace.joined x 1).somePath
  let δ := p.symm.trans (γ.trans p)
  have hp := hurewiczHomologyAddEquiv_fundamentalGroupMulEquivOfPath (X := TopCat.of Circle) p
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply] at hp
  dsimp only at hp
  rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_trans] at hp
  change hurewiczHomologyAddEquiv (X := TopCat.of Circle) 1
      (Additive.ofMul (Group.Abelianization.of (FundamentalGroup.fromPath (.mk δ)))) =
    hurewiczHomologyAddEquiv (X := TopCat.of Circle) x
      (Additive.ofMul (Group.Abelianization.of (FundamentalGroup.fromPath (.mk γ)))) at hp
  have h : loopSingularHomologyClass (X := TopCat.of Circle) δ =
      loopSingularHomologyClass (X := TopCat.of Circle) γ := by
    exact (hurewiczHomologyAddEquiv_ofMul_of_mk (X := TopCat.of Circle) δ).symm.trans
      (hp.trans (hurewiczHomologyAddEquiv_ofMul_of_mk (X := TopCat.of Circle) γ))
  rw [← h, ← Circle.degree_symm_trans_trans γ p]
  change degreeAtOne
    ((hurewiczHomologyAddEquiv (X := TopCat.of Circle) 1).symm
      (H₁AddEquivHomology (TopCat.of Circle) (loopClass δ))) = _
  rw [← hurewiczHomologyAddEquiv_ofMul_of_mk (X := TopCat.of Circle) δ, AddEquiv.symm_apply_apply]
  change (Group.Abelianization.lift (Circle.fundamentalGroupMulEquiv 1).toMonoidHom
    (Group.Abelianization.of (FundamentalGroup.fromPath (.mk δ)))).toAdd = _
  rw [Group.Abelianization.lift_apply_of]
  exact congrArg Multiplicative.toAdd (Circle.fundamentalGroupMulEquiv_fromPath δ)

/-- A continuous circle map pushes a loop class to the class of its image. -/
theorem map_loopSingularHomologyClass {X Y : TopCat.{0}} (f : X ⟶ Y) {x : X}
    (γ : Path x x) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj Zₘ).map f
        (loopSingularHomologyClass γ) =
      loopSingularHomologyClass (γ.map f.hom.continuous) :=
  homologyMap_H₁AddEquivHomology_loopClass f γ

/-- The complex plane relative to the complement of its origin. -/
abbrev complexPuncturedPair : TopPair.{0} :=
  TopPair.ofSubset ({(0 : ℂ)}ᶜ : Set (TopCat.of ℂ))

/-- The radial retraction of the punctured complex plane onto the unit circle. -/
def puncturedComplexDirection : C(complexPuncturedPair.snd, Circle) :=
  (complSingletonHomotopyEquivSphere (0 : ℂ)).toFun

/-- The radial retraction fixes complex numbers of modulus one. -/
theorem puncturedComplexDirection_of_norm_eq_one (z : ↥({(0 : ℂ)}ᶜ : Set ℂ))
    (hz : ‖(z : ℂ)‖ = 1) : (puncturedComplexDirection z : ℂ) = (z : ℂ) := by
  unfold puncturedComplexDirection
  change (complSingletonHomotopyEquivSphere (0 : ℂ) z : ℂ) = (z : ℂ)
  rw [coe_complSingletonHomotopyEquivSphere_apply, sub_zero, hz, inv_one, one_smul]

/-- The homomorphism given by winding of the boundary in the punctured plane. -/
def complexRelativeWinding : complexPuncturedPair.singularHomology Zₘ 2 ⟶ Zₘ :=
  complexPuncturedPair.singularHomologyδ Zₘ 2 1 ≫
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj Zₘ).map
      (TopCat.ofHom puncturedComplexDirection) ≫ circleHomologyWinding

/-- The counterclockwise generator of the circle, transported to the disk boundary. -/
def diskBoundaryCircuit :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj Zₘ).obj (TopCat.diskBoundary 2) :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj Zₘ).map sphereOneIsoCircleUnlifted.inv
    (loopSingularHomologyClass (X := TopCat.of Circle) Circle.expLoop)

/-- The boundary circuit is the transported forward loop class. -/
theorem diskBoundaryCircuit_def :
    diskBoundaryCircuit =
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj Zₘ).map sphereOneIsoCircleUnlifted.inv
        (loopSingularHomologyClass (X := TopCat.of Circle) Circle.expLoop) := by
  rw [diskBoundaryCircuit]

/-- The ordinary connecting morphism in degree two is an isomorphism for the disk pair. -/
theorem isIso_diskBoundaryConnectingTwo :
    IsIso ((diskBoundaryPair.{0} 2).singularHomologyδ Zₘ 2 1) := by
  let f := (singularHomologyDiskBoundaryPairIso Zₘ 2).inv
  have hf : IsIso (f ≫ (diskBoundaryPair.{0} 2).singularHomologyδ Zₘ 2 1) := by
    rw [show f = (singularHomologyDiskBoundaryPairIso Zₘ 2).inv from rfl,
      singularHomologyDiskBoundaryPairIso_inv_comp_singularHomologyδ Zₘ 1]
    rw [← reducedSingularHomologySuccIso_hom Zₘ 0, ← Iso.app_hom]
    let e := (reducedSingularHomologySuccIso Zₘ 0).app (TopCat.diskBoundary.{0} 2)
    exact IsIso.comp_isIso' (reducedSingularHomologyTopCatSphereIso Zₘ 1).isIso_inv
      e.isIso_hom
  exact IsIso.of_isIso_comp_left f _

/-- The class of the disk with its complex orientation, specified by the forward boundary
circuit in the ordered real coordinates `1, I`. -/
def complexOrientedDiskClass : ↥((diskBoundaryPair.{0} 2).singularHomology Zₘ 2) := by
  letI := isIso_diskBoundaryConnectingTwo
  exact (inv ((diskBoundaryPair.{0} 2).singularHomologyδ Zₘ 2 1 rfl)).hom diskBoundaryCircuit

/-- The complex-oriented disk has counterclockwise boundary. -/
@[simp]
theorem singularHomologyδ_complexOrientedDiskClass :
    ((diskBoundaryPair.{0} 2).singularHomologyδ Zₘ 2 1).hom complexOrientedDiskClass =
      diskBoundaryCircuit := by
  let := isIso_diskBoundaryConnectingTwo
  unfold complexOrientedDiskClass
  exact ConcreteCategory.congr_hom (IsIso.inv_hom_id
    ((diskBoundaryPair.{0} 2).singularHomologyδ Zₘ 2 1 rfl)) diskBoundaryCircuit

/-- The winding of a relative disk in the complex plane is the degree of its direction map
along the counterclockwise boundary. -/
theorem complexRelativeWinding_disk (u : diskBoundaryPair.{0} 2 ⟶ complexPuncturedPair) :
    complexRelativeWinding (TopPair.singularHomologyMap u Zₘ 2 complexOrientedDiskClass) =
      Circle.degree
        ((puncturedComplexDirection.comp (TopPair.Hom.snd u).hom).comp
          sphereOneIsoCircleUnlifted.inv.hom).toBasedLoop := by
  let H := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj Zₘ
  let boundaryIso : TopCat.of Circle ⟶ (diskBoundaryPair.{0} 2).snd :=
    sphereOneIsoCircleUnlifted.inv
  let δ : (diskBoundaryPair.{0} 2).singularHomology Zₘ 2 ⟶
      H.obj (diskBoundaryPair.{0} 2).snd := (diskBoundaryPair.{0} 2).singularHomologyδ Zₘ 2 1
  let f := TopPair.Hom.snd u
  let g := TopCat.ofHom puncturedComplexDirection
  let φ := boundaryIso ≫ f ≫ g
  have h : (TopPair.singularHomologyMap u Zₘ 2 ≫ complexRelativeWinding) =
      δ ≫ H.map f ≫ H.map g ≫ circleHomologyWinding := by
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ H.map g ≫ circleHomologyWinding)
      (TopPair.singularHomologyδ_naturality Zₘ u 2 1 rfl).symm).trans (Category.assoc _ _ _)
  have hφ : H.map φ = H.map boundaryIso ≫ H.map f ≫ H.map g := by
    rw [show φ = boundaryIso ≫ f ≫ g from rfl, Functor.map_comp, Functor.map_comp]
  have he : complexRelativeWinding
      (TopPair.singularHomologyMap u Zₘ 2 complexOrientedDiskClass) =
      circleHomologyWinding (H.map φ (loopSingularHomologyClass Circle.expLoop)) := by
    refine (ConcreteCategory.congr_hom h complexOrientedDiskClass).trans ?_
    refine (ModuleCat.comp_apply δ _ _).trans ?_
    have hδ : δ complexOrientedDiskClass = diskBoundaryCircuit :=
      singularHomologyδ_complexOrientedDiskClass
    rw [hδ, hφ]
    simp only [ModuleCat.comp_apply]
    rfl
  rw [he]
  rw [map_loopSingularHomologyClass, circleHomologyWinding_loopSingularHomologyClass]
  apply Circle.degree_congr
  intro t
  rw [Path.map_coe, Function.comp_apply, ContinuousMap.toBasedLoop_apply, unitToCircle_apply]
  rw [Circle.expLoop_apply]
  rfl

/-- If the direction of a disc's boundary section reads as the determinant phase of a loop of
maximal totally real planes, relative winding computes the Maslov index of that loop. -/
theorem complexRelativeWinding_disk_eq_maslovIndex
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : diskBoundaryPair.{0} 2 ⟶ complexPuncturedPair) (Λ : TotallyRealLoop E)
    {L₀ : Submodule ℝ E}
    (hL₀ : IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀)
    (hphase : ∀ t : I,
      (puncturedComplexDirection (TopPair.Hom.snd u
        (sphereOneIsoCircleUnlifted.inv (Circle.expLoop t))) : ℂ) =
      hL₀.maslovPhase (Λ.isMaximalTotallyReal t)) :
    complexRelativeWinding (TopPair.singularHomologyMap u Zₘ 2 complexOrientedDiskClass) =
      Λ.maslovIndex := by
  rw [complexRelativeWinding_disk]
  apply (Λ.maslovIndex_eq_degree hL₀ _ ?_).symm
  intro t
  rw [ContinuousMap.toBasedLoop_apply, unitToCircle_apply, ← Circle.expLoop_apply]
  exact hphase t

/-- The positive disc in the complex plane pairs to one with relative winding. -/
theorem complexRelativeWinding_diskToComplexLocalPair :
    complexRelativeWinding (TopPair.singularHomologyMap diskToComplexLocalPair Zₘ 2
      complexOrientedDiskClass) = 1 := by
  rw [complexRelativeWinding_disk, ← Circle.degree_expLoop]
  apply Circle.degree_congr
  intro t
  apply Circle.ext
  rw [ContinuousMap.toBasedLoop_apply, unitToCircle_apply, ← Circle.expLoop_apply]
  let w : TopCat.diskBoundary.{0} 2 := sphereOneIsoCircleUnlifted.inv (Circle.expLoop t)
  let z : ↥({(0 : ℂ)}ᶜ : Set ℂ) := TopPair.Hom.snd diskToComplexLocalPair w
  have he : (z : ℂ) = (Circle.expLoop t : ℂ) := by
    change diskComplexParameter (TopCat.diskBoundaryInclusion 2 w) = _
    rw [diskComplexParameter_boundary_eq_circle]
    exact congrArg (fun x : Circle ↦ (x : ℂ))
      (sphereOneIsoCircleUnlifted.inv_hom_id_apply (Circle.expLoop t))
  change (puncturedComplexDirection z : ℂ) = _
  have hz : ‖(z : ℂ)‖ = 1 := by rw [he, Circle.norm_coe]
  rw [puncturedComplexDirection_of_norm_eq_one z hz, he]

end JainFirst
