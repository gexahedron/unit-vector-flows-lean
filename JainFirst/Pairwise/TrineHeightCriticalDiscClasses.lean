module

public import JainFirst.Pairwise.TrineHeightCriticalDiscIndex
public import JainFirst.Floer.Triangle
public import JainFirst.Native.SliceTorusBubbles
import all JainFirst.Pairwise.TrineNativeDeterminantMaslov
import all JainFirst.Native.BlockGDiscCoordinates
import all JainFirst.Native.SliceTorusBubbles
import all JainFirst.Native.BlockC2LowerArea

/-!
# The original classes of the critical round boundary discs

The prescribed structures on the two complete time boundaries are round.
The actual area-two-pi disc therefore belongs to one of the three trine
classes or six equator hemisphere classes. The equator coordinate change
is an isomorphism of the actual integral pairs; the class is retained,
not inferred from area alone.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Complex Function Manifold Set TauCeti
open scoped BigOperators Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "A" => TopCat.of TrineProduct
local notation "B₃" => TopCat.of (Fin 3 → UnitSphere)
local notation "T₃" => cliffordTorus (Fin 3)
local notation "J₀" => triangleProductStructure
local notation "φ" => Native.BlockG.triangleCoordinates

private theorem trineEquator_round_mapsTo : MapsTo (φ).symm globalEquators T₃ := by
  intro p hp i
  change (p.1 : Vec3) 2 = 0 ∧ (p.2.1 : Vec3) 2 = 0 ∧ (p.2.2 : Vec3) 2 = 0 at hp
  fin_cases i
  · exact hp.1
  · exact hp.2.1
  · exact hp.2.2

private theorem trineEquator_nested_mapsTo : MapsTo φ T₃ globalEquators := by
  intro p hp
  exact ⟨hp 0, hp 1, hp 2⟩

private def trineEquatorRoundPair : TopPair.ofSubset (X := A) globalEquators ⟶
    TopPair.ofSubset (X := B₃) T₃ :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨(φ).symm, (φ).symm.continuous⟩) trineEquator_round_mapsTo

private def trineEquatorNestedPair : TopPair.ofSubset (X := B₃) T₃ ⟶
    TopPair.ofSubset (X := A) globalEquators :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨φ, (φ).continuous⟩) trineEquator_nested_mapsTo

private theorem trineEquator_round_nested :
    trineEquatorRoundPair ≫ trineEquatorNestedPair = 𝟙 _ := by
  apply TopPair.hom_ext_of_fst
  exact TopCat.ext fun p ↦ (φ).apply_symm_apply p

private theorem trineEquator_nested_round :
    trineEquatorNestedPair ≫ trineEquatorRoundPair = 𝟙 _ := by
  apply TopPair.hom_ext_of_fst
  exact TopCat.ext fun p ↦ (φ).symm_apply_apply p

/-- Coordinate regrouping on the actual integral relative class groups. -/
def trineNativeEquatorClassEquiv : DiscClass globalEquators ≃ₗ[ℤ] DiscClass T₃ where
  toFun := TopPair.singularHomologyMap trineEquatorRoundPair Zₘ 2
  invFun := TopPair.singularHomologyMap trineEquatorNestedPair Zₘ 2
  left_inv B := by
    change (TopPair.singularHomologyMap trineEquatorRoundPair Zₘ 2 ≫
      TopPair.singularHomologyMap trineEquatorNestedPair Zₘ 2) B = B
    rw [← TopPair.singularHomologyMap_comp, trineEquator_round_nested,
      TopPair.singularHomologyMap_id]
    rfl
  right_inv B := by
    change (TopPair.singularHomologyMap trineEquatorNestedPair Zₘ 2 ≫
      TopPair.singularHomologyMap trineEquatorRoundPair Zₘ 2) B = B
    rw [← TopPair.singularHomologyMap_comp, trineEquator_nested_round,
      TopPair.singularHomologyMap_id]
    rfl
  map_add' := (TopPair.singularHomologyMap trineEquatorRoundPair Zₘ 2).hom.map_add
  map_smul' := (TopPair.singularHomologyMap trineEquatorRoundPair Zₘ 2).hom.map_smul

private theorem trineEquator_complex_pair :
    trineEquatorRoundPair ≫ Torus.complexPair = trinePiPair true ≫ blockLowerComplexPair 0 := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro p
  change (fun i ↦ OnePoint.homeomorphSphere.symm ((φ).symm p i)) =
    fun i ↦ OnePoint.homeomorphSphere.symm (lowerInverse 0 (TrineReindex.toPi p) i)
  rw [zero_lower_inverse]
  rfl

/-- The native determinant normalization is exactly the original Clifford
Maslov pairing after the integral coordinate isomorphism. -/
theorem trineNativeBoundaryMaslov_equator (B : DiscClass globalEquators) :
    trineNativeBoundaryMaslov true B = Torus.maslov (trineNativeEquatorClassEquiv B) := by
  have hArea := trineNativeClassArea_eq_pi_mul_closedDeterminantMaslov
    (trineNativeBoundaryClosedClass true B)
  change trineNativeClassArea (PolygonClass.disc (X := A)
    (stripLabels globalTrine globalEquators) true B) =
      Real.pi * (trineNativeBoundaryMaslov true B : ℝ) at hArea
  rw [trineNativeClassArea_disc_equator, equatorArea_eq_zeroBlockArea,
    block_lower_relativeArea_eq_pi_mul_maslov] at hArea
  have hm : trineNativeBoundaryMaslov true B = Native.BlockG.lowerMaslov 0
      (TopPair.singularHomologyMap (trinePiPair true) Zₘ 2 B) := by
    exact_mod_cast (mul_left_cancel₀ Real.pi_ne_zero hArea).symm
  rw [hm, block_lower_maslov_eq_equator]
  have hc := congrArg (fun f ↦ TopPair.singularHomologyMap f Zₘ 2) trineEquator_complex_pair
  simp only [TopPair.singularHomologyMap_comp] at hc
  have hv := ConcreteCategory.congr_hom hc B
  change equatorTorusRelativeMaslov 3
      ((TopPair.singularHomologyMap (trinePiPair true) Zₘ 2 ≫
        TopPair.singularHomologyMap (blockLowerComplexPair 0) Zₘ 2) B) =
    equatorTorusRelativeMaslov 3
      ((TopPair.singularHomologyMap trineEquatorRoundPair Zₘ 2 ≫
        TopPair.singularHomologyMap Torus.complexPair Zₘ 2) B)
  exact congrArg (fun x ↦ equatorTorusRelativeMaslov 3 x) hv.symm

private def trineEquatorRoundDisc
    (d : HolomorphicDisc triangleModel globalEquators J₀) :
    HolomorphicDisc (sphereProductModel (Fin 3)) T₃ (potentialProductStructure (Fin 3)) :=
  ⟨Native.BlockG.mapDisc (φ).symm trineEquator_round_mapsTo d.val,
    Native.BlockG.mapDisc_holomorphic (φ).symm trineEquator_round_mapsTo
      (Native.BlockG.pullback_blockProductStructure.symm ▸ d.property)⟩

private theorem trineEquatorRoundDisc_class
    (d : HolomorphicDisc triangleModel globalEquators J₀) :
    (trineEquatorRoundDisc d).val.relClass = trineNativeEquatorClassEquiv d.val.relClass := by
  have hp : (trineEquatorRoundDisc d).val.pairMap = d.val.pairMap ≫ trineEquatorRoundPair :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)
  rw [Disc.relClass, hp, TopPair.singularHomologyMap_comp]
  rfl

/-- The six hemisphere classes on the literal nested equator support. -/
def trineNativeEquatorHemisphereClass (j : Fin 3 × Bool) : DiscClass globalEquators :=
  trineNativeEquatorClassEquiv.symm (Torus.hemisphere j)

theorem trineNativeEquatorHemisphereClass_injective :
    Injective trineNativeEquatorHemisphereClass :=
  trineNativeEquatorClassEquiv.symm.injective.comp Torus.hemisphere_injective

/-- An actual round equator disc of area `2π` has precisely one of the six
original integral hemisphere classes. -/
theorem trineNativeEquatorRoundDisc_class_of_area
    (d : HolomorphicDisc triangleModel globalEquators J₀)
    (hArea : d.val.area trineProductForm = 2 * Real.pi) :
    ∃ j : Fin 3 × Bool, d.val.relClass = trineNativeEquatorHemisphereClass j := by
  have hm : Torus.maslov (trineEquatorRoundDisc d).val.relClass = 2 := by
    rw [trineEquatorRoundDisc_class, ← trineNativeBoundaryMaslov_equator]
    exact (trineNativeBoundaryDisc_area_eq_two_pi_iff true d.val).mp hArea
  obtain ⟨j, hj⟩ := Torus.support (trineEquatorRoundDisc d) hm
  rw [trineEquatorRoundDisc_class] at hj
  exact ⟨j, (trineNativeEquatorClassEquiv.symm_apply_apply d.val.relClass).symm.trans
    (congrArg trineNativeEquatorClassEquiv.symm hj)⟩

/-- An actual round trine disc of area `2π` has one of the three positive
diagonal classes in its original integral relative homology. -/
theorem trineNativeTrineRoundDisc_class_of_area
    (d : HolomorphicDisc triangleModel globalTrine J₀)
    (hArea : d.val.area trineProductForm = 2 * Real.pi) :
    ∃ i : Fin 3, d.val.relClass = trineDiagonalBasis i := by
  apply triangle_product_maslovTwo_support d
  rw [← trineNativeBoundaryMaslov_trine]
  exact (trineNativeBoundaryDisc_area_eq_two_pi_iff false d.val).mp hArea

/-- The class indices retain which physical boundary carries the disc. -/
@[expose] def TrineNativeMinimalDiscIndex (upper : Bool) : Type :=
  if upper then Fin 3 × Bool else Fin 3

instance (upper : Bool) : Fintype (TrineNativeMinimalDiscIndex upper) := by
  cases upper with
  | false => change Fintype (Fin 3); infer_instance
  | true => change Fintype (Fin 3 × Bool); infer_instance

/-- The finite list consists of the original integral relative classes. -/
def trineNativeMinimalDiscClass (upper : Bool) :
    TrineNativeMinimalDiscIndex upper → DiscClass (if upper then globalEquators else globalTrine) := by
  cases upper with
  | false => exact fun i ↦ trineDiagonalBasis i
  | true => exact trineNativeEquatorHemisphereClass

theorem trineNativeMinimalDiscClass_injective (upper : Bool) :
    Injective (trineNativeMinimalDiscClass upper) := by
  cases upper with
  | false => exact trineDiagonalBasis.injective
  | true => exact trineNativeEquatorHemisphereClass_injective

/-- Both boundary classifications refer to the same actual disc and class. -/
theorem trineNativeRoundDisc_class_of_area (upper : Bool)
    (d : HolomorphicDisc triangleModel (if upper then globalEquators else globalTrine) J₀)
    (hArea : d.val.area trineProductForm = 2 * Real.pi) :
    ∃ i : TrineNativeMinimalDiscIndex upper, d.val.relClass = trineNativeMinimalDiscClass upper i := by
  cases upper with
  | false => exact trineNativeTrineRoundDisc_class_of_area d hArea
  | true => exact trineNativeEquatorRoundDisc_class_of_area d hArea

end JainFirst.Pairwise.TrineAmbient
