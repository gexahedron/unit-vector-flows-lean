module

public import JainFirst.Pairwise.NativeCoefficientGauge
public import JainFirst.Pairwise.TrineAmbientOtherCircle
public import JainFirst.Native.BlockC2ClassNaturality
import all JainFirst.Pairwise.TrineAmbientOtherCircle
import all JainFirst.Native.BlockC2ClassNaturality
import all TauCeti.Topology.Category.TopPair

/-!
# Integral degree covariance under the vertex factor swap

The actual permutation of the last two round sphere factors acts on both
native relative groups. Its integral degree vectors undergo the same
permutation. The resulting coefficient covariance holds on every closed
labelled class; on open classes its discrepancy depends only on the end chain.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise.NativeTrineWeights

open CanonicalDoubleWeights TrineAmbient

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- The factor permutation induced by the actual vertex swap. -/
def trineSwapIndex : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- The underlying continuous map of the existing physical factor swap. -/
def trineAmbientSwap : C(TrineProduct, TrineProduct) :=
  ⟨swapLast, swapLast.continuous⟩

/-- The physical swap preserves the actual trine level. -/
theorem trineAmbientSwap_mem {p : TrineProduct}
    (hp : trineMomentCoordinates p = 0) :
    trineMomentCoordinates (trineAmbientSwap p) = 0 := by
  rw [trineMomentCoordinates_eq_zero_iff, trineAmbientSwap, ContinuousMap.coe_mk,
    swapLast_trineMoment]
  exact (trineMomentCoordinates_eq_zero_iff p).1 hp

/-- The actual map of the integral trine pair. -/
def trineSwapPairMap : trinePair ⟶ trinePair :=
  TopPair.ofSubsetMap (TopCat.ofHom trineAmbientSwap)
    (fun _ hp ↦ trineAmbientSwap_mem hp)

/-- The physical factor swap on absolute degree-two homology. -/
def trineAbsoluteSwap : IntegralSecondHomology TrineProduct →ₗ[ℤ]
    IntegralSecondHomology TrineProduct :=
  ContinuousMap.singularHomologyMap ℤ 2 trineAmbientSwap

/-- The physical factor swap on integral relative trine homology. -/
def trineRelativeSwap : IntegralTrineRelativeSecondHomology →ₗ[ℤ]
    IntegralTrineRelativeSecondHomology :=
  (TopPair.singularHomologyMap trineSwapPairMap Zₘ 2).hom

theorem trineSwap_naturality (s : IntegralSecondHomology TrineProduct) :
    trineRelativeSwap ((trinePair.singularHomologyπ Zₘ 2).hom s) =
      (trinePair.singularHomologyπ Zₘ 2).hom (trineAbsoluteSwap s) := by
  have h := TopPair.singularHomologyπ_naturality trineSwapPairMap Zₘ 2
  rw [show TopPair.Hom.fst trineSwapPairMap = TopCat.ofHom trineAmbientSwap from rfl] at h
  exact (congrArg (fun f ↦ f.hom s) h).symm

/-- The uniquely determined doubled lift commutes with the physical swap. -/
theorem nativeTrineDoubleLift_swap (B : IntegralTrineRelativeSecondHomology) :
    nativeTrineDoubleLift (trineRelativeSwap B) =
      trineAbsoluteSwap (nativeTrineDoubleLift B) :=
  doubleLift_natural _ nativeTrineInclusion_injective nativeTrineDouble_exists
    trineRelativeSwap.toAddMonoidHom trineAbsoluteSwap.toAddMonoidHom
    trineSwap_naturality B

/-- Factor projections are permuted literally, without a sphere-orientation sign. -/
theorem trineSphereProjection_swap (i : Fin 3) :
    (trineSphereProjection i).comp trineAmbientSwap =
      trineSphereProjection (trineSwapIndex i) := by
  fin_cases i <;> rfl

theorem trineProjectionDegrees_swap (s : IntegralSecondHomology TrineProduct) (i : Fin 3) :
    trineProjectionDegrees (trineAbsoluteSwap s) i =
      trineProjectionDegrees s (trineSwapIndex i) := by
  change orientedSphereH2 (ContinuousMap.singularHomologyMap ℤ 2 (trineSphereProjection i)
    (ContinuousMap.singularHomologyMap ℤ 2 trineAmbientSwap s)) =
      orientedSphereH2 (ContinuousMap.singularHomologyMap ℤ 2
        (trineSphereProjection (trineSwapIndex i)) s)
  rw [← ContinuousMap.singularHomologyMap_comp, trineSphereProjection_swap]

/-- The actual integral doubled degree vector is covariant under the factor swap. -/
theorem nativeTrineDoubleDegrees_swap (B : IntegralTrineRelativeSecondHomology) (i : Fin 3) :
    nativeTrineDoubleDegrees (trineRelativeSwap B) i =
      nativeTrineDoubleDegrees B (trineSwapIndex i) := by
  simp only [nativeTrineDoubleDegrees, AddMonoidHom.comp_apply, nativeTrineDoubleLift_swap]
  exact trineProjectionDegrees_swap _ i

/-- The trine character transforms by the literal permutation of its coefficients. -/
theorem nativeTrineCharacter_swap {K : Type*} [Field K] (lambda : Fin 3 → Kˣ)
    (B : IntegralTrineRelativeSecondHomology) :
    nativeTrineCharacter lambda (trineRelativeSwap B) =
      nativeTrineCharacter (lambda ∘ trineSwapIndex) B := by
  apply (show Injective (Additive.toMul : Additive Kˣ → Kˣ) from fun _ _ h ↦ h)
  simp only [nativeTrineCharacter_apply, nativeTrineDoubleDegrees_swap,
    Fin.prod_univ_three, comp_apply]
  change lambda 0 ^ nativeTrineDoubleDegrees B 0 *
      lambda 1 ^ nativeTrineDoubleDegrees B 2 * lambda 2 ^ nativeTrineDoubleDegrees B 1 =
    lambda 0 ^ nativeTrineDoubleDegrees B 0 *
      lambda 2 ^ nativeTrineDoubleDegrees B 1 * lambda 1 ^ nativeTrineDoubleDegrees B 2
  ac_rfl

end JainFirst.Pairwise.NativeTrineWeights

namespace JainFirst.Pairwise.NativeTorusWeights

open NativeTrineWeights

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "P" => PolygonClass (TopCat.of TrineProduct) nativeLabels

/-- The same physical factor swap preserves the native equator torus. -/
theorem nativeTorus_swap_mem {p : TrineProduct} (hp : p ∈ nativeTorus) :
    trineAmbientSwap p ∈ nativeTorus := by
  intro i
  have h := congrArg (fun f : C(TrineProduct, UnitSphere) ↦ f p)
    (trineSphereProjection_swap i)
  change (trineSphereProjection i (trineAmbientSwap p) : Vec3) 2 = 0
  exact (congrArg (fun x : UnitSphere ↦ (x : Vec3) 2) h).trans (hp (trineSwapIndex i))

/-- The actual factor-swap map of the native torus pair. -/
def nativeTorusSwapPairMap : nativeTorusPair ⟶ nativeTorusPair :=
  TopPair.ofSubsetMap (TopCat.ofHom trineAmbientSwap) (fun _ hp ↦ nativeTorus_swap_mem hp)

/-- The factor swap on the integral relative torus group. -/
def nativeTorusRelativeSwap : NativeTorusH₂ →ₗ[ℤ] NativeTorusH₂ :=
  (TopPair.singularHomologyMap nativeTorusSwapPairMap Zₘ 2).hom

/-- Pole-intersection pair maps commute with the physical factor permutation. -/
theorem nativeTorusSwapPairMap_pole (i : Fin 3) (b : Bool) :
    nativeTorusSwapPairMap ≫ nativeTorusPolePairMap i b =
      nativeTorusPolePairMap (trineSwapIndex i) b := by
  unfold nativeTorusSwapPairMap nativeTorusPolePairMap
  apply TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro p
  apply Prod.ext
  · rfl
  · exact congrArg (fun f : C(TrineProduct, UnitSphere) ↦ f p)
      (trineSphereProjection_swap i)

/-- Each of the two pole degrees follows the actual factor permutation. -/
theorem nativeTorusPoleDegree_swap (i : Fin 3) (b : Bool) (B : NativeTorusH₂) :
    nativeTorusPoleDegree i b (nativeTorusRelativeSwap B) =
      nativeTorusPoleDegree (trineSwapIndex i) b B := by
  have h := congrArg (fun p ↦ TopPair.singularHomologyMap p Zₘ 2 ≫ diagonalRelativeDegree)
    (nativeTorusSwapPairMap_pole i b)
  rw [TopPair.singularHomologyMap_comp, Category.assoc] at h
  exact ConcreteCategory.congr_hom h B

/-- The actual integral hemisphere degree vector is covariant under the factor swap. -/
theorem nativeTorusDegrees_swap (B : NativeTorusH₂) (i : Fin 3) :
    nativeTorusDegrees (nativeTorusRelativeSwap B) i =
      nativeTorusDegrees B (trineSwapIndex i) := by
  exact congrArg₂ (· + ·) (nativeTorusPoleDegree_swap i false B)
    (nativeTorusPoleDegree_swap i true B)

/-- The torus character transforms by the same permutation as the trine character. -/
theorem nativeTorusCharacter_swap {K : Type*} [Field K] (lambda : Fin 3 → Kˣ)
    (B : NativeTorusH₂) :
    nativeTorusCharacter lambda (nativeTorusRelativeSwap B) =
      nativeTorusCharacter (lambda ∘ trineSwapIndex) B := by
  apply (show Injective (Additive.toMul : Additive Kˣ → Kˣ) from fun _ _ h ↦ h)
  simp only [nativeTorusCharacter_apply, nativeTorusDegrees_swap,
    Fin.prod_univ_three, comp_apply]
  change lambda 0 ^ nativeTorusDegrees B 0 *
      lambda 1 ^ nativeTorusDegrees B 2 * lambda 2 ^ nativeTorusDegrees B 1 =
    lambda 0 ^ nativeTorusDegrees B 0 *
      lambda 2 ^ nativeTorusDegrees B 1 * lambda 1 ^ nativeTorusDegrees B 2
  ac_rfl

/-- The physical swap preserves both retained native boundary labels. -/
theorem nativeLabels_swap_mem (b : Bool) :
    MapsTo trineAmbientSwap (nativeLabels b) (nativeLabels b) := by
  cases b
  · exact fun _ hp ↦ trineAmbientSwap_mem hp
  · exact fun _ hp ↦ nativeTorus_swap_mem hp

/-- The physical vertex swap on actual labelled integral classes. -/
def nativeSwapLabelledClassMap : P ⟶ P :=
  PolygonClass.map (X := TopCat.of TrineProduct) (Y := TopCat.of TrineProduct)
    nativeLabels nativeLabels (TopCat.ofHom trineAmbientSwap) id nativeLabels_swap_mem

/-- Restriction to one boundary label is the genuine corresponding relative action. -/
theorem nativeSwapLabelledClassMap_disc (b : Bool)
    (B : ↥((nativeLabelPair b).singularHomology Zₘ 2)) :
    nativeSwapLabelledClassMap (PolygonClass.disc (X := TopCat.of TrineProduct) nativeLabels b B) =
      PolygonClass.disc (X := TopCat.of TrineProduct) nativeLabels b
        (TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (TopCat.ofHom trineAmbientSwap) (nativeLabels_swap_mem b)) Zₘ 2 B) :=
  Native.Slice.Block.polygonClass_map_disc (X := TopCat.of TrineProduct)
    (Y := TopCat.of TrineProduct) nativeLabels nativeLabels
    (TopCat.ofHom trineAmbientSwap) (id : Bool → Bool) nativeLabels_swap_mem b B

variable {K : Type} [Field K]

private theorem nativeSwapEvaluation_disc (lambda : Fin 3 → Kˣ) (b : Bool)
    (B : ↥((nativeLabelPair b).singularHomology Zₘ 2)) :
    nativePolygonEvaluation lambda
      (nativeSwapLabelledClassMap (PolygonClass.disc (X := TopCat.of TrineProduct) nativeLabels b B)) =
      nativeLabelCharacter (lambda ∘ trineSwapIndex) b B := by
  rw [nativeSwapLabelledClassMap_disc, nativePolygonEvaluation_disc]
  cases b
  · exact nativeTrineCharacter_swap lambda B
  · exact nativeTorusCharacter_swap lambda B

/-- Coefficient covariance on every closed actual labelled class follows from
its integral disc restrictions; no open-class invariance is assumed. -/
theorem nativePolygonEvaluation_swap_closed (lambda : Fin 3 → Kˣ) (a : P)
    (ha : PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels a = 0) :
    nativePolygonEvaluation lambda (nativeSwapLabelledClassMap a) =
      nativePolygonEvaluation (lambda ∘ trineSwapIndex) a :=
  nativeEvaluation_agree_closed (lambda ∘ trineSwapIndex)
    ((nativePolygonEvaluation lambda).comp nativeSwapLabelledClassMap.hom)
    (nativeSwapEvaluation_disc lambda) a ha

/-- On open classes the covariance discrepancy depends only on the actual end chain. -/
theorem nativePolygonEvaluation_swap_same_boundary (lambda : Fin 3 → Kˣ) (a b : P)
    (h : PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels a =
      PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels b) :
    nativePolygonEvaluation lambda (nativeSwapLabelledClassMap a) -
        nativePolygonEvaluation (lambda ∘ trineSwapIndex) a =
      nativePolygonEvaluation lambda (nativeSwapLabelledClassMap b) -
        nativePolygonEvaluation (lambda ∘ trineSwapIndex) b :=
  nativeEvaluation_difference_same_boundary (lambda ∘ trineSwapIndex)
    ((nativePolygonEvaluation lambda).comp nativeSwapLabelledClassMap.hom)
    (nativeSwapEvaluation_disc lambda) a b h

end JainFirst.Pairwise.NativeTorusWeights
