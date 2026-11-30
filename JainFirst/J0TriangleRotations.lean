module

public import JainFirst.TriangleFactorSymmetryComplex
public import JainFirst.TrineTopology
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
public import TauCeti.Geometry.Manifold.Instances.OnePoint.ContinuousSMul
public import TauCeti.Topology.Algebra.Matrix.ProjectiveSpecialLinearGroup.RotationGroup
public import TauCeti.Topology.Algebra.OrthogonalGroup
import all JainFirst.Floer.Triangle
import all JainFirst.TrineHolomorphicDisc
import all TauCeti.Topology.Category.TopPair

/-!
# Geometric rotations of the triangle at the product complex structure

The projective unitary group acts by diagonal Möbius transformations on the three
Riemann spheres. The round-sphere equivariance identifies this with physical
rotations. The action preserves the triangle and `J₀`, acts transitively on the
triangle, and induces the identity on relative homology by a homotopy of pairs.
-/

public noncomputable section

open CategoryTheory Function Matrix Metric Set TauCeti Topology WithLp
open scoped ContDiff Manifold TauCeti.ComplexManifold unitInterval

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1500000

/-- The physical rotation subgroup of the Möbius group, identified upstream with `SO(3)`. -/
abbrev TriangleRotationGroup :=
  (Matrix.specialUnitaryGroup.toPSL : TauCeti.SU2 →*
    Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ).range

private def tripleMobius (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    RiemannTrineProduct ≃ₘ⟮𝓘(ℝ, TrineComplexCoordinates),
      𝓘(ℝ, TrineComplexCoordinates)⟯ RiemannTrineProduct where
  toEquiv := MulAction.toPerm g
  contMDiff_toFun := by
    rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod (E := ℂ) (F := ℂ)]
    have h : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun x : OnePoint ℂ ↦ g • x) :=
      contMDiff_const_smul g
    exact (h.comp contMDiff_fst).prodMk
      ((h.comp contMDiff_snd.fst).prodMk (h.comp contMDiff_snd.snd))
  contMDiff_invFun := by
    rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod (E := ℂ) (F := ℂ)]
    have h : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun x : OnePoint ℂ ↦ g⁻¹ • x) :=
      contMDiff_const_smul g⁻¹
    exact (h.comp contMDiff_fst).prodMk
      ((h.comp contMDiff_snd.fst).prodMk (h.comp contMDiff_snd.snd))

private theorem holomorphic_tripleMobius
    (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    MDifferentiable 𝓘(ℂ, TrineComplexCoordinates) 𝓘(ℂ, TrineComplexCoordinates)
      (tripleMobius g) := by
  rw [modelWithCornersSelf_prod, modelWithCornersSelf_prod (E := ℂ) (F := ℂ)]
  have h : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun x : OnePoint ℂ ↦ g • x) :=
    (contMDiff_const_smul (n := 1) g).mdifferentiable one_ne_zero
  exact (h.comp mdifferentiable_fst).prodMk
    ((h.comp mdifferentiable_snd.fst).prodMk (h.comp mdifferentiable_snd.snd))

private def rotationCoordinates :
    TrineProduct ≃ₘ⟮triangleModel, 𝓘(ℝ, TrineComplexCoordinates)⟯ RiemannTrineProduct :=
  triangleCoordinates

/-- A physical rotation of all three round spheres, given by its projective unitary lift. -/
def triangleProjectiveRotation (g : TriangleRotationGroup) :
    TrineProduct ≃ₘ⟮triangleModel, triangleModel⟯ TrineProduct :=
  Diffeomorph.trans rotationCoordinates
    (Diffeomorph.trans (tripleMobius g.val) (Diffeomorph.symm rotationCoordinates))

/-- In complex coordinates the rotation is the diagonal Möbius action. -/
private theorem triangleProjectiveRotation_coordinates (g : TriangleRotationGroup)
    (p : TrineProduct) :
    triangleCoordinates (triangleProjectiveRotation g p) = g.val • triangleCoordinates p := by
  exact triangleCoordinates.apply_symm_apply _

private theorem sphereCoords_symm (p : UnitSphere) :
    OnePoint.sphereCoords (OnePoint.homeomorphSphere.symm p) = ofLp (p : Vec3) := by
  have h := congrArg (fun q : UnitSphere ↦ ofLp (q : Vec3))
    (OnePoint.homeomorphSphere.apply_symm_apply p)
  simpa only [OnePoint.coe_homeomorphSphere, ofLp_toLp] using h

private theorem sphereCoords_rotation (g : TriangleRotationGroup) (x : OnePoint ℂ) :
    OnePoint.sphereCoords (g.val • x) =
      (TauCeti.SU2.psuEquivSO3 g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ OnePoint.sphereCoords x := by
  obtain ⟨a, ha⟩ := g.property
  have hg : g = Matrix.specialUnitaryGroup.toPSL.rangeRestrict a := Subtype.ext ha.symm
  rw [hg, TauCeti.SU2.psuEquivSO3_rangeRestrict]
  exact Matrix.specialUnitaryGroup.sphereCoords_toPSL_smul a x

/-- In round vector coordinates these Möbius transformations are precisely `SO(3)` rotations. -/
theorem triangleProjectiveRotation_roundCoordinates (g : TriangleRotationGroup)
    (p : TrineProduct) :
    let R := (TauCeti.SU2.psuEquivSO3 g : Matrix (Fin 3) (Fin 3) ℝ)
    ofLp ((triangleProjectiveRotation g p).1 : Vec3) = R *ᵥ ofLp (p.1 : Vec3) ∧
      ofLp ((triangleProjectiveRotation g p).2.1 : Vec3) = R *ᵥ ofLp (p.2.1 : Vec3) ∧
      ofLp ((triangleProjectiveRotation g p).2.2 : Vec3) = R *ᵥ ofLp (p.2.2 : Vec3) := by
  have h := triangleProjectiveRotation_coordinates g p
  rw [triangleCoordinates_apply, triangleCoordinates_apply] at h
  refine ⟨?_, ?_, ?_⟩
  · have h₁ := congrArg (fun q : RiemannTrineProduct ↦ OnePoint.sphereCoords q.1) h
    change OnePoint.sphereCoords
        (OnePoint.homeomorphSphere.symm (triangleProjectiveRotation g p).1) =
      OnePoint.sphereCoords (g.val • OnePoint.homeomorphSphere.symm p.1) at h₁
    simpa only [sphereCoords_symm, sphereCoords_rotation] using h₁
  · have h₂ := congrArg (fun q : RiemannTrineProduct ↦ OnePoint.sphereCoords q.2.1) h
    change OnePoint.sphereCoords
        (OnePoint.homeomorphSphere.symm (triangleProjectiveRotation g p).2.1) =
      OnePoint.sphereCoords (g.val • OnePoint.homeomorphSphere.symm p.2.1) at h₂
    simpa only [sphereCoords_symm, sphereCoords_rotation] using h₂
  · have h₃ := congrArg (fun q : RiemannTrineProduct ↦ OnePoint.sphereCoords q.2.2) h
    change OnePoint.sphereCoords
        (OnePoint.homeomorphSphere.symm (triangleProjectiveRotation g p).2.2) =
      OnePoint.sphereCoords (g.val • OnePoint.homeomorphSphere.symm p.2.2) at h₃
    simpa only [sphereCoords_symm, sphereCoords_rotation] using h₃

private theorem triangle_coordinates_zero (p : TrineProduct) :
    p ∈ triangle ↔
      OnePoint.sphereCoords (triangleCoordinates p).1 +
        (OnePoint.sphereCoords (triangleCoordinates p).2.1 +
          OnePoint.sphereCoords (triangleCoordinates p).2.2) = 0 := by
  change trineMomentCoordinates p = 0 ↔ _
  rw [trineMomentCoordinates_eq_zero_iff, trineMoment_eq_zero_iff, triangleCoordinates_apply]
  change (p.1 : Vec3) + ((p.2.1 : Vec3) + (p.2.2 : Vec3)) = 0 ↔
    OnePoint.sphereCoords (OnePoint.homeomorphSphere.symm p.1) +
      (OnePoint.sphereCoords (OnePoint.homeomorphSphere.symm p.2.1) +
        OnePoint.sphereCoords (OnePoint.homeomorphSphere.symm p.2.2)) = 0
  rw [sphereCoords_symm, sphereCoords_symm, sphereCoords_symm]
  constructor
  · intro h
    simpa only [ofLp_add, ofLp_zero] using congrArg (ofLp (p := 2)) h
  · intro h
    apply ofLp_injective (p := 2)
    simpa only [ofLp_add, ofLp_zero] using h

/-- Physical rotations preserve the triangle boundary condition. -/
theorem mapsTo_triangleProjectiveRotation (g : TriangleRotationGroup) :
    MapsTo (triangleProjectiveRotation g) triangle triangle := by
  intro p hp
  rw [triangle_coordinates_zero] at hp ⊢
  rw [triangleProjectiveRotation_coordinates]
  obtain ⟨a, ha⟩ := g.property
  rw [← ha]
  change OnePoint.sphereCoords (Matrix.specialUnitaryGroup.toPSL a •
      (triangleCoordinates p).1) +
    (OnePoint.sphereCoords (Matrix.specialUnitaryGroup.toPSL a •
      (triangleCoordinates p).2.1) +
    OnePoint.sphereCoords (Matrix.specialUnitaryGroup.toPSL a •
      (triangleCoordinates p).2.2)) = 0
  rw [Matrix.specialUnitaryGroup.sphereCoords_toPSL_smul,
    Matrix.specialUnitaryGroup.sphereCoords_toPSL_smul,
    Matrix.specialUnitaryGroup.sphereCoords_toPSL_smul, ← mulVec_add, ← mulVec_add,
    hp, mulVec_zero]

/-- The inverse rotation also preserves the triangle. -/
theorem mapsTo_triangleProjectiveRotation_symm (g : TriangleRotationGroup) :
    MapsTo (triangleProjectiveRotation g).symm triangle triangle := by
  exact mapsTo_triangleProjectiveRotation g⁻¹

/-- The rotation restricted to the triangle level. -/
@[expose]
def triangleProjectiveRotationPoint (g : TriangleRotationGroup) (p : triangle) : triangle :=
  ⟨triangleProjectiveRotation g p.val, mapsTo_triangleProjectiveRotation g p.property⟩

/-- The canonical frame of the rotated triangle is obtained by left multiplication in `SO(3)`. -/
theorem trineHomeomorphSO3_triangleProjectiveRotationPoint (g : TriangleRotationGroup)
    (p : triangle) :
    trineHomeomorphSO3 (triangleProjectiveRotationPoint g p) =
      TauCeti.SU2.psuEquivSO3 g * trineHomeomorphSO3 p := by
  obtain ⟨h₁, h₂, -⟩ := triangleProjectiveRotation_roundCoordinates g p.val
  let R := TauCeti.SU2.psuEquivSO3 g
  have hv : ofLp ((Real.sqrt 3)⁻¹ •
      (((triangleProjectiveRotation g p.val).1 : Vec3) +
        (2 : ℝ) • ((triangleProjectiveRotation g p.val).2.1 : Vec3))) =
      (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        ofLp ((Real.sqrt 3)⁻¹ • ((p.val.1 : Vec3) + (2 : ℝ) • (p.val.2.1 : Vec3))) := by
    simp only [R, ofLp_smul, ofLp_add, h₁, h₂, mulVec_smul, mulVec_add]
  apply Subtype.ext
  change (trineHomeomorphSO3 (triangleProjectiveRotationPoint g p) :
    Matrix (Fin 3) (Fin 3) ℝ) = (R : Matrix (Fin 3) (Fin 3) ℝ) *
      (trineHomeomorphSO3 p : Matrix (Fin 3) (Fin 3) ℝ)
  rw [coe_trineHomeomorphSO3_apply, coe_trineHomeomorphSO3_apply]
  change TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame
      (ofLp ((triangleProjectiveRotation g p.val).1 : Vec3))
      (ofLp ((Real.sqrt 3)⁻¹ • (((triangleProjectiveRotation g p.val).1 : Vec3) +
        (2 : ℝ) • ((triangleProjectiveRotation g p.val).2.1 : Vec3)))) = _
  rw [h₁, hv]
  exact TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mulVec_mulVec R.property _ _

/-- Physical rotations carry any ordered triangle to any other one. -/
theorem exists_triangleProjectiveRotationPoint_eq (p q : triangle) :
    ∃ g : TriangleRotationGroup, triangleProjectiveRotationPoint g p = q := by
  let R := trineHomeomorphSO3 q * (trineHomeomorphSO3 p)⁻¹
  let g := TauCeti.SU2.psuEquivSO3.symm R
  refine ⟨g, trineHomeomorphSO3.injective ?_⟩
  rw [trineHomeomorphSO3_triangleProjectiveRotationPoint]
  change TauCeti.SU2.psuEquivSO3 (TauCeti.SU2.psuEquivSO3.symm R) *
    trineHomeomorphSO3 p = trineHomeomorphSO3 q
  rw [ContinuousMulEquiv.apply_symm_apply]
  simp [R, mul_assoc]

/-- Every orbit map is bijective: the physical rotation action on ordered triangles
is free and transitive. -/
theorem triangleProjectiveRotationPoint_bijective (p : triangle) :
    Bijective (fun g : TriangleRotationGroup ↦ triangleProjectiveRotationPoint g p) := by
  refine ⟨?_, fun q ↦ exists_triangleProjectiveRotationPoint_eq p q⟩
  intro g h he
  apply TauCeti.SU2.psuEquivSO3.injective
  have he' := congrArg trineHomeomorphSO3 he
  rw [trineHomeomorphSO3_triangleProjectiveRotationPoint,
    trineHomeomorphSO3_triangleProjectiveRotationPoint] at he'
  exact mul_right_cancel he'

private theorem pullback_tripleMobius
    (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    SmoothAlmostComplexStructure.pullback (tripleMobius g)
      (SmoothAlmostComplexStructure.ofComplexManifold TrineComplexCoordinates
        RiemannTrineProduct) =
      SmoothAlmostComplexStructure.ofComplexManifold TrineComplexCoordinates
        RiemannTrineProduct := by
  symm
  rw [SmoothAlmostComplexStructure.eq_pullback_iff]
  intro x v
  exact (isPseudoholomorphicAt_iff_mfderiv.mp
    (isPseudoholomorphicAt_ofComplexManifold_iff.mpr (holomorphic_tripleMobius g x))).2 v

/-- Every physical rotation preserves the fixed product complex structure. -/
theorem pullback_triangleProjectiveRotation_triangleProductStructure
    (g : TriangleRotationGroup) :
    SmoothAlmostComplexStructure.pullback (triangleProjectiveRotation g)
      triangleProductStructure = triangleProductStructure := by
  have he : (triangleProjectiveRotation g).trans triangleCoordinates =
      triangleCoordinates.trans (tripleMobius g.val) := by
    apply Diffeomorph.ext
    intro p
    exact triangleProjectiveRotation_coordinates g p
  rw [triangleProductStructure, ← SmoothAlmostComplexStructure.pullback_trans, he,
    SmoothAlmostComplexStructure.pullback_trans, pullback_tripleMobius]

private theorem continuous_triangleProjectiveRotation :
    Continuous (fun x : TriangleRotationGroup × TrineProduct ↦
      triangleProjectiveRotation x.1 x.2) := by
  change Continuous (fun x : TriangleRotationGroup × TrineProduct ↦
    triangleCoordinates.symm (x.1.val • triangleCoordinates x.2))
  exact triangleCoordinates.symm.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).smul
      (triangleCoordinates.continuous.comp continuous_snd))

private theorem triangleProjectiveRotation_one (p : TrineProduct) :
    triangleProjectiveRotation 1 p = p := by
  change triangleCoordinates.symm ((1 : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) •
    triangleCoordinates p) = p
  simp

private def triangleProjectiveRotationHomotopy (g : TriangleRotationGroup)
    (γ : Path (1 : TriangleRotationGroup) g) : ContinuousMap.Homotopy
      (⟨id, continuous_id⟩ : C(TrineProduct, TrineProduct))
      ⟨triangleProjectiveRotation g, (triangleProjectiveRotation g).continuous⟩ := by
  have hγ : Continuous (fun x : I × TrineProduct ↦ (γ x.1, x.2)) :=
    (γ.continuous.comp continuous_fst).prodMk continuous_snd
  have hcont : Continuous (fun x : I × TrineProduct ↦
      triangleProjectiveRotation (γ x.1) x.2) :=
    Continuous.comp (f := fun x : I × TrineProduct ↦ (γ x.1, x.2))
      (g := fun x : TriangleRotationGroup × TrineProduct ↦
        triangleProjectiveRotation x.1 x.2) continuous_triangleProjectiveRotation hγ
  exact
    { toFun := fun x ↦ triangleProjectiveRotation (γ x.1) x.2
      continuous_toFun := hcont
      map_zero_left := fun p ↦ by
        change triangleProjectiveRotation (γ 0) p = p
        rw [γ.source]
        exact triangleProjectiveRotation_one p
      map_one_left := fun p ↦ by
        change triangleProjectiveRotation (γ 1) p = triangleProjectiveRotation g p
        rw [γ.target] }

/-- A rotation induces the identity on every relative class: a path of rotations gives
a homotopy of pairs, so no disc regularity or moduli atlas enters this assertion. -/
theorem diffeoClassMap_triangleProjectiveRotation (g : TriangleRotationGroup)
    (B : DiscClass triangle) :
    diffeoClassMap (triangleProjectiveRotation g) (mapsTo_triangleProjectiveRotation g) B = B := by
  have : PathConnectedSpace TriangleRotationGroup :=
    TauCeti.SU2.psuEquivSO3.toHomeomorph.symm.pathConnectedSpace
  let γ := PathConnectedSpace.somePath (1 : TriangleRotationGroup) g
  let H := triangleProjectiveRotationHomotopy g γ
  let HP : TopPair.Homotopy (𝟙 (TopPair.ofSubset (X := TopCat.of TrineProduct) triangle))
      (diffeoPairMap (triangleProjectiveRotation g) (mapsTo_triangleProjectiveRotation g)) :=
    { fst := H
      snd :=
        { toFun := fun x ↦ ⟨H (x.1, x.2.val),
            mapsTo_triangleProjectiveRotation (γ x.1) x.2.property⟩
          continuous_toFun := (H.continuous.comp
            (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
          map_zero_left := fun x ↦ Subtype.ext (H.apply_zero x.val)
          map_one_left := fun x ↦ Subtype.ext (H.apply_one x.val) }
      w := by ext; rfl }
  have h := HP.congr_singularHomologyMap (ModuleCat.of ℤ ℤ) 2
  rw [TopPair.singularHomologyMap_id] at h
  change (TopPair.singularHomologyMap
    (diffeoPairMap (triangleProjectiveRotation g) (mapsTo_triangleProjectiveRotation g))
    (ModuleCat.of ℤ ℤ) 2).hom B = B
  rw [← h]
  rfl

end JainFirst.Floer
