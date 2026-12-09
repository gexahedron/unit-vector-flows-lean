module

public import JainFirst.Pairwise.NativeTrineCircleCapOrientation
import TauCeti.AlgebraicTopology.Singular.Contractible

/-! The two pole intersections define the character on the actual native
equator torus directly. No presentation of its relative homology is used. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Metric Set TauCeti WithLp
open scoped BigOperators

namespace JainFirst.Pairwise.NativeTorusWeights

open NativeTrineWeights

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "H₂" => Functor.obj (singularHomologyFunctor _ 2) Zₘ

/-- The actual product of the three round equators in the native sphere product. -/
def nativeTorus : Set TrineProduct :=
  {x | ∀ i : Fin 3, (trineSphereProjection i x : Vec3) 2 = 0}

/-- The native ambient product relative to its actual equator torus. -/
abbrev nativeTorusPair : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of TrineProduct) nativeTorus

/-- The integral relative group of the actual native torus pair. -/
abbrev NativeTorusH₂ := ↥(nativeTorusPair.singularHomology Zₘ 2)

/-- The two round poles, using the same affine chart as the common cap. -/
def nativePole : Bool → UnitSphere
  | false => OnePoint.homeomorphSphere ((0 : ℂ) : OnePoint ℂ)
  | true => OnePoint.homeomorphSphere OnePoint.infty

theorem nativePole_height (b : Bool) :
    (nativePole b : Vec3) 2 = if b then 1 else -1 := by
  cases b <;>
    simp [nativePole, OnePoint.coe_homeomorphSphere, OnePoint.sphereCoords_coe,
      OnePoint.sphereCoords_infty, Vec3]

/-- Fixing one component of the sphere diagonal gives an actual pole-intersection pair map. -/
def nativeTorusPolePairMap (i : Fin 3) (b : Bool) :
    nativeTorusPair ⟶ offDiagonalPair :=
  TopPair.ofSubsetMap (B := nativeTorus) (B' := offDiagonal)
    (TopCat.ofHom ((ContinuousMap.const TrineProduct (nativePole b)).prodMk
      (trineSphereProjection i))) fun x hx he => by
        change nativePole b = trineSphereProjection i x at he
        have hh := hx i
        rw [← he, nativePole_height] at hh
        cases b <;> norm_num at hh

/-- The ambient component is the displayed pole-and-factor map. -/
theorem nativeTorusPolePairMap_fst (i : Fin 3) (b : Bool) :
    TopPair.Hom.fst (nativeTorusPolePairMap i b) =
      TopCat.ofHom ((ContinuousMap.const TrineProduct (nativePole b)).prodMk
        (trineSphereProjection i)) := by
  dsimp only [nativeTorusPolePairMap]
  erw [TopPair.ofSubsetMap_fst]

/-- The degree at one pole of one factor, on actual native relative homology. -/
def nativeTorusPoleDegree (i : Fin 3) (b : Bool) :
    nativeTorusPair.singularHomology Zₘ 2 ⟶ Zₘ :=
  TopPair.singularHomologyMap (nativeTorusPolePairMap i b) Zₘ 2 ≫
    diagonalRelativeDegree

private theorem constant_homology_map (p : UnitSphere) :
    (H₂).map (TopCat.ofHom (ContinuousMap.const TrineProduct p)) = 0 := by
  let f : TopCat.of TrineProduct ⟶ TopCat.of PUnit.{1} :=
    TopCat.ofHom (.const _ PUnit.unit)
  let g : TopCat.of PUnit.{1} ⟶ TopCat.of UnitSphere := TopCat.ofHom (.const _ p)
  change (H₂).map (f ≫ g) = _
  rw [Functor.map_comp]
  have hz := isZero_singularHomologyFunctor_of_contractibleSpace Zₘ
    (TopCat.of PUnit.{1}) (n := 2) (by decide)
  rw [hz.eq_of_tgt ((H₂).map f) 0, zero_comp]

/-- Either pole coordinate of an absolute class is its actual factor-sphere degree. -/
theorem nativeTorusPoleDegree_absolute (i : Fin 3) (b : Bool)
    (s : IntegralSecondHomology TrineProduct) :
    nativeTorusPoleDegree i b (nativeTorusPair.singularHomologyπ Zₘ 2 s) =
      trineProjectionDegrees s i := by
  let f : TopCat.of TrineProduct ⟶ TopCat.of (UnitSphere × UnitSphere) :=
    TopPair.Hom.fst (nativeTorusPolePairMap i b)
  let fst : TopCat.of (UnitSphere × UnitSphere) ⟶ TopCat.of UnitSphere :=
    TopCat.ofHom ContinuousMap.fst
  let snd : TopCat.of (UnitSphere × UnitSphere) ⟶ TopCat.of UnitSphere :=
    TopCat.ofHom ContinuousMap.snd
  have hf : f = TopCat.ofHom ((ContinuousMap.const TrineProduct (nativePole b)).prodMk
      (trineSphereProjection i)) := by
    dsimp only [f, nativeTorusPolePairMap]
    erw [TopPair.ofSubsetMap_fst]
  have hfst : f ≫ fst = TopCat.ofHom (ContinuousMap.const TrineProduct (nativePole b)) := by
    rw [hf]
    rfl
  have hsnd : f ≫ snd = TopCat.ofHom (trineSphereProjection i) := by
    rw [hf]
    rfl
  have he : nativeTorusPair.singularHomologyπ Zₘ 2 ≫ nativeTorusPoleDegree i b =
      (H₂).map (TopCat.ofHom (trineSphereProjection i)) ≫ sphereTwoHomologyIso.hom := by
    unfold nativeTorusPoleDegree
    erw [← Category.assoc, ← TopPair.singularHomologyπ_naturality, Category.assoc,
      singularHomologyπ_comp_diagonalRelativeDegree, diagonalAmbientDegree_def,
      ← Category.assoc, Preadditive.comp_add]
    change ((H₂).map f ≫ (H₂).map fst + (H₂).map f ≫ (H₂).map snd) ≫
      sphereTwoHomologyIso.hom = _
    rw [← Functor.map_comp, ← Functor.map_comp, hfst, hsnd, constant_homology_map, zero_add]
  exact ConcreteCategory.congr_hom he s

/-- The total hemisphere degree in each factor, with no division by a Maslov index. -/
def nativeTorusDegrees : NativeTorusH₂ →+ (Fin 3 → ℤ) where
  toFun B i := nativeTorusPoleDegree i false B + nativeTorusPoleDegree i true B
  map_zero' := by funext i; simp
  map_add' B C := by funext i; simp; ring

theorem nativeTorusDegrees_apply (B : NativeTorusH₂) (i : Fin 3) :
    nativeTorusDegrees B i = nativeTorusPoleDegree i false B +
      nativeTorusPoleDegree i true B := rfl

/-- Every absolute class has twice its factor degrees as total hemisphere degrees. -/
theorem nativeTorusDegrees_absolute (s : IntegralSecondHomology TrineProduct) :
    nativeTorusDegrees (nativeTorusPair.singularHomologyπ Zₘ 2 s) =
      (2 : ℕ) • trineProjectionDegrees s := by
  funext i
  rw [nativeTorusDegrees_apply, nativeTorusPoleDegree_absolute,
    nativeTorusPoleDegree_absolute]
  simp only [Pi.smul_apply, nsmul_eq_mul]
  ring

variable {K : Type*} [Field K]

/-- The actual relative torus character assigning the same weight to both hemispheres. -/
def nativeTorusCharacter (lambda : Fin 3 → Kˣ) : NativeTorusH₂ →+ Additive Kˣ :=
  (CanonicalDoubleWeights.sphereRootCharacter lambda).comp nativeTorusDegrees

theorem nativeTorusCharacter_apply (lambda : Fin 3 → Kˣ) (B : NativeTorusH₂) :
    (nativeTorusCharacter lambda B).toMul = ∏ i, lambda i ^ nativeTorusDegrees B i := rfl

/-- The torus character has the prescribed sphere weight on every absolute class. -/
theorem nativeTorusCharacter_absolute (lambda : Fin 3 → Kˣ)
    (s : IntegralSecondHomology TrineProduct) :
    nativeTorusCharacter lambda (nativeTorusPair.singularHomologyπ Zₘ 2 s) =
      CanonicalDoubleWeights.sphereRootCharacter (fun i => lambda i ^ 2)
        (trineProjectionDegrees s) := by
  simp only [nativeTorusCharacter, AddMonoidHom.comp_apply, nativeTorusDegrees_absolute,
    map_nsmul]
  exact (CanonicalDoubleWeights.sphereRootCharacter_sq lambda (trineProjectionDegrees s)).symm

/-- The native trine and torus characters agree on all absolute classes. -/
theorem nativeCharacters_agree_absolute (lambda : Fin 3 → Kˣ)
    (s : IntegralSecondHomology TrineProduct) :
    nativeTrineCharacter lambda (trinePair.singularHomologyπ Zₘ 2 s) =
      nativeTorusCharacter lambda (nativeTorusPair.singularHomologyπ Zₘ 2 s) := by
  rw [nativeTrineCharacter_sphere, nativeTorusCharacter_absolute]

end JainFirst.Pairwise.NativeTorusWeights
