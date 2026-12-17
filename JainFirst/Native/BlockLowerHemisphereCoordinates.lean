module

public import JainFirst.Native.BlockC2LowerArea
public import JainFirst.EquatorTorusHemisphereFrame
import all JainFirst.Native.SliceTorusBubbles
import all JainFirst.Native.BlockC2LowerArea
import all JainFirst.Floer.V4.Cards.PotentialGeometry
import all Mathlib.Topology.Category.TopPair
import all TauCeti.Topology.Category.TopPair

/-!
# The explicit hemisphere coordinates of the native lower support

The actual product rotations identify the complex product-equator pair with
the native lower pair. This identifies the explicit hemisphere generators and
the stored lower Maslov pairing without a new choice of relative class.
-/

public noncomputable section

open Bundle CategoryTheory Function Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus
open scoped ContDiff Manifold TauCeti.ComplexManifold unitInterval

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "D₂" => maslovDiskPair
local notation "F" => (Fin 3 → ℂ)

/-- The forward complex-sphere and rotation map into the literal lower pair. -/
def blockLowerRoundPair (t : ℝ) : equatorTorusPair 3 ⟶
    TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere)) (vertexTorus t) :=
  Torus.roundPair ≫ TopPair.ofSubsetMap (TopCat.ofHom
    ⟨productRotation (Torus.vertexRotations t), (productRotation _).continuous⟩)
    (fun p hp ↦ (Torus.movedSupport_vertexRotations t) ▸ ⟨p, hp, rfl⟩)

/-- The forward pair map uses exactly the native product rotations and fixed
complex-sphere coordinates. -/
theorem blockLowerRoundPair_fst (t : ℝ) (p : Fin 3 → OnePoint ℂ) :
    TopPair.Hom.fst (blockLowerRoundPair t) p =
      productRotation (Torus.vertexRotations t) ((potentialSphereCoordinates (Fin 3)).symm p) := by
  rw [blockLowerRoundPair, TopPair.Hom.fst_comp, TopCat.comp_app,
    TopPair.ofSubsetMap_fst_apply]
  apply congrArg (productRotation (Torus.vertexRotations t))
  funext i
  exact (potentialSphereCoordinates_symm_apply p i).symm

/-- The already used lower complex pair is literally the inverse ambient map. -/
theorem blockLowerComplexPair_fst (t : ℝ) (p : Fin 3 → UnitSphere) :
    TopPair.Hom.fst (blockLowerComplexPair t) p =
      potentialSphereCoordinates (Fin 3) ((productRotation (Torus.vertexRotations t)).symm p) := by
  rw [blockLowerComplexPair, TopPair.Hom.fst_comp, TopCat.comp_app]
  funext i
  exact (potentialSphereCoordinates_apply _ i).symm

/-- Forward rotation followed by the stored complex coordinates is the identity
as a map of the actual pairs. -/
theorem blockLowerRoundPair_comp_complexPair (t : ℝ) :
    blockLowerRoundPair t ≫ blockLowerComplexPair t = 𝟙 (equatorTorusPair 3) := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro p
  rw [TopPair.Hom.fst_comp, TopCat.comp_app, blockLowerRoundPair_fst,
    blockLowerComplexPair_fst, Diffeomorph.symm_apply_apply, Diffeomorph.apply_symm_apply]
  rfl

/-- The reverse composite is also the identity on the native lower pair. -/
theorem blockLowerComplexPair_comp_roundPair (t : ℝ) :
    blockLowerComplexPair t ≫ blockLowerRoundPair t = 𝟙 _ := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro p
  rw [TopPair.Hom.fst_comp, TopCat.comp_app, blockLowerComplexPair_fst,
    blockLowerRoundPair_fst, Diffeomorph.symm_apply_apply, Diffeomorph.apply_symm_apply]
  rfl

/-- The corresponding forward map recovers every actual lower relative class. -/
theorem blockLowerRoundPair_complexClass (t : ℝ) (B : DiscClass (vertexTorus t)) :
    TopPair.singularHomologyMap (blockLowerRoundPair t) Zₘ 2
      (TopPair.singularHomologyMap (blockLowerComplexPair t) Zₘ 2 B) = B := by
  change (TopPair.singularHomologyMap (blockLowerComplexPair t) Zₘ 2 ≫
    TopPair.singularHomologyMap (blockLowerRoundPair t) Zₘ 2) B = B
  rw [← TopPair.singularHomologyMap_comp, blockLowerComplexPair_comp_roundPair,
    TopPair.singularHomologyMap_id]
  rfl

/-- The existing lower Maslov map is the hemisphere-coordinate pairing pushed
forward by the actual rotation. -/
theorem block_lower_maslov_roundClass (t : ℝ) (B : EquatorTorusH₂ 3) :
    Native.BlockG.lowerMaslov t (TopPair.singularHomologyMap (blockLowerRoundPair t) Zₘ 2 B) =
      equatorTorusRelativeMaslov 3 B := by
  rw [block_lower_maslov_eq_equator]
  change equatorTorusRelativeMaslov 3
    ((TopPair.singularHomologyMap (blockLowerRoundPair t) Zₘ 2 ≫
      TopPair.singularHomologyMap (blockLowerComplexPair t) Zₘ 2) B) = _
  rw [← TopPair.singularHomologyMap_comp, blockLowerRoundPair_comp_complexPair,
    TopPair.singularHomologyMap_id]
  rfl

/-- The six native lower hemisphere disks, with the original orientation. -/
def blockLowerHemisphereMap (t : ℝ) (v : Fin 3 × Bool) : D₂ ⟶
    TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere)) (vertexTorus t) :=
  equatorTorusHemisphereMap v ≫ blockLowerRoundPair t

/-- Their relative classes are the actual forward images of the existing
product-hemisphere basis. -/
theorem blockLowerHemisphereMap_class (t : ℝ) (v : Fin 3 × Bool) :
    TopPair.singularHomologyMap (blockLowerHemisphereMap t v) Zₘ 2
      complexOrientedDiskClass =
      TopPair.singularHomologyMap (blockLowerRoundPair t) Zₘ 2 (hemisphereClass v) := by
  rw [blockLowerHemisphereMap, TopPair.singularHomologyMap_comp,
    ConcreteCategory.comp_apply, equatorTorusHemisphereMap_class]

/-- The stored lower Maslov pairing evaluates to two on each literal native
hemisphere disk. -/
theorem block_lower_maslov_hemisphere (t : ℝ) (v : Fin 3 × Bool) :
    Native.BlockG.lowerMaslov t
      (TopPair.singularHomologyMap (blockLowerHemisphereMap t v) Zₘ 2
        complexOrientedDiskClass) = 2 := by
  rw [blockLowerHemisphereMap_class, block_lower_maslov_roundClass,
    equatorTorusRelativeMaslov_hemisphereClass]

/-- The actual squared determinant section has the native lower Maslov value
on every relative class once its tangent planes are read in the six explicit
extending disk frames. The hypotheses contain geometric plane identities only. -/
theorem complexLineSectionWinding_lower_eq_maslov_of_hemispherePlanes
    (t : ℝ) {ι : Type}
    (C : VectorBundleCore ℂ (Fin 3 → UnitSphere) F ι)
    (s : TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere)) (vertexTorus t) ⟶
      thomPair ℂ (squaredDeterminantCore C).Fiber)
    (hproj : ∀ x, (TopPair.Hom.fst s x).proj = x)
    (L : vertexTorus t → Submodule ℝ F) (hL : ∀ p, IsComplexRealForm (L p))
    {L₀ : Submodule ℝ F} (h₀ : IsComplexRealForm L₀)
    (hray : ∀ p : vertexTorus t,
      (TopPair.Hom.fst s p.val).2 ∈ determinantSquareRay h₀ (hL p))
    (φ : (Fin 3 × Bool) → (D₂).fst → F ≃L[ℂ] F)
    (hφ : ∀ v, Continuous (fun q : (D₂).fst × F ↦
      (⟨TopPair.Hom.fst (blockLowerHemisphereMap t v) q.1, φ v q.1 q.2⟩ : C.TotalSpace)))
    (hplanes : ∀ (v : Fin 3 × Bool) (a : I),
      let z := (D₂).map (maslovDiskBoundaryPoint a)
      (Submodule.pi univ (fun j ↦ equatorTangentLine
        (if j = v.1 then Circle.expLoop a else 1))).map
          (((φ v z).toLinearEquiv : F →ₗ[ℂ] F).restrictScalars ℝ) =
        L (TopPair.Hom.snd (blockLowerHemisphereMap t v) (maslovDiskBoundaryPoint a)))
    (B : DiscClass (vertexTorus t)) :
    complexLineSectionWinding s B = Native.BlockG.lowerMaslov t B := by
  have h := complexLineSectionWinding_torus_push_eq_of_hemispherePlanes (n := 3)
    (P := TopPair.ofSubset (X := TopCat.of (Fin 3 → UnitSphere)) (vertexTorus t)) C
    (blockLowerRoundPair t) s hproj L hL h₀ hray φ hφ hplanes
  have hB := ConcreteCategory.congr_hom h
    (TopPair.singularHomologyMap (blockLowerComplexPair t) Zₘ 2 B)
  rw [ConcreteCategory.comp_apply, blockLowerRoundPair_complexClass] at hB
  exact hB.trans (block_lower_maslov_eq_equator t B).symm

end JainFirst.Native.Slice.Block
