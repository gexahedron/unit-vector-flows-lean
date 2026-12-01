module

public import JainFirst.Pairwise.NativeGraphCoefficientTopology
import TauCeti.AlgebraicTopology.Singular.Contractible

/-! Native degree characters for the same graph vertex and edge-stage subsets
used by the pairwise witness. They agree on every absolute class, in the integer
edge lattice, before any coefficient field or circulation has been chosen. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Classical TauCeti
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace JainFirst.Pairwise.GraphCoefficients

open NativeTorusWeights NativeTrineWeights
local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "H₂" => Functor.obj (singularHomologyFunctor _ 2) Zₘ

variable {V E : Type}

/-- The actual oriented sphere degree in one graph dart. -/
def dartDegree (d : Dart E) : (H₂).obj (TopCat.of (Ambient E)) ⟶ Zₘ :=
  (H₂).map (TopCat.ofHom (ContinuousMap.eval d)) ≫ sphereTwoHomologyIso.hom

/-- The common absolute exponent lattice: twice the two sphere degrees at each edge. -/
def ambientDegrees : (H₂).obj (TopCat.of (Ambient E)) ⟶ ModuleCat.of ℤ (E → ℤ) :=
  ModuleCat.ofHom (LinearMap.pi fun e ↦ (2 : ℤ) •
    ((dartDegree (e,false)).hom + (dartDegree (e,true)).hom))

theorem ambientDegrees_apply (a : IntegralSecondHomology (Ambient E)) (e : E) :
    ambientDegrees a e = 2 * (dartDegree (e,false) a + dartDegree (e,true) a) := rfl

/-- The doubled native trine degrees with their actual integral module structure. -/
def trineDoubleDegreesLinear :
    ↥(trinePair.singularHomology Zₘ 2) →ₗ[ℤ] (Fin 3 → ℤ) where
  toFun := nativeTrineDoubleDegrees
  map_add' := nativeTrineDoubleDegrees.map_add
  map_smul' z B := by
    simpa only [Int.cast_id, RingHom.id_apply] using
      map_intCast_smul nativeTrineDoubleDegrees ℤ ℤ z B

variable [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- Read the native doubled trine degree belonging to a specified actual graph dart. -/
def vertexDartDegree (d : Dart E) : (vertexPair G).singularHomology Zₘ 2 ⟶ Zₘ :=
  ModuleCat.ofHom ((LinearMap.proj ((φ (G.vertex d)).symm ⟨d,rfl⟩)).comp
    (trineDoubleDegreesLinear.comp
      (TopPair.singularHomologyMap (vertexPairProjection G φ (G.vertex d)) Zₘ 2).hom))

/-- Assemble the two endpoint trine degrees into one integer exponent per graph edge. -/
def vertexDegrees : (vertexPair G).singularHomology Zₘ 2 ⟶ ModuleCat.of ℤ (E → ℤ) :=
  ModuleCat.ofHom (LinearMap.pi fun e ↦
    (vertexDartDegree G φ (e,false)).hom + (vertexDartDegree G φ (e,true)).hom)

theorem vertexDartDegree_absolute (d : Dart E) (a : IntegralSecondHomology (Ambient E)) :
    vertexDartDegree G φ d ((vertexPair G).singularHomologyπ Zₘ 2 a) =
      2 * dartDegree d a := by
  let v := G.vertex d
  let i := (φ v).symm ⟨d,rfl⟩
  have hd : (φ v i).val = d := congrArg Subtype.val ((φ v).apply_symm_apply ⟨d,rfl⟩)
  have hπ := ConcreteCategory.congr_hom
    (TopPair.singularHomologyπ_naturality (vertexPairProjection G φ v) Zₘ 2) a
  have hf : TopPair.Hom.fst (vertexPairProjection G φ v) =
      TopCat.ofHom (vertexProjection G φ v) := by
    dsimp only [vertexPairProjection]
    erw [TopPair.ofSubsetMap_fst]
  simp only [ConcreteCategory.comp_apply] at hπ
  rw [hf] at hπ
  change nativeTrineDoubleDegrees
    (TopPair.singularHomologyMap (vertexPairProjection G φ v) Zₘ 2
      ((vertexPair G).singularHomologyπ Zₘ 2 a)) i = _
  calc
    _ = nativeTrineDoubleDegrees
        ((trinePair.singularHomologyπ Zₘ 2)
          ((H₂).map (TopCat.ofHom (vertexProjection G φ v)) a)) i :=
      congrArg (fun z ↦ nativeTrineDoubleDegrees z i) hπ.symm
    _ = _ := ?_
  erw [nativeTrineDoubleDegrees_sphere]
  change 2 * orientedSphereH2
    (ContinuousMap.singularHomologyMap ℤ 2 (trineSphereProjection i)
      ((H₂).map (TopCat.ofHom (vertexProjection G φ v)) a)) = _
  change 2 * orientedSphereH2
    (ContinuousMap.singularHomologyMap ℤ 2 (trineSphereProjection i)
      (ContinuousMap.singularHomologyMap ℤ 2 (vertexProjection G φ v) a)) = _
  rw [← ContinuousMap.singularHomologyMap_comp, vertexProjection_coordinate, hd]
  rfl

/-- The graph vertex character has the prescribed common ambient restriction. -/
theorem vertexDegrees_absolute :
    (vertexPair G).singularHomologyπ Zₘ 2 ≫ vertexDegrees G φ = ambientDegrees := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  funext e
  change vertexDartDegree G φ (e,false) ((vertexPair G).singularHomologyπ Zₘ 2 a) +
    vertexDartDegree G φ (e,true) ((vertexPair G).singularHomologyπ Zₘ 2 a) =
      2 * (dartDegree (e,false) a + dartDegree (e,true) a)
  exact (congrArg₂ (· + ·) (vertexDartDegree_absolute G φ (e,false) a)
    (vertexDartDegree_absolute G φ (e,true) a)).trans (mul_add 2 _ _).symm

omit [Fintype E] in
/-- The actual two-coordinate projection at an antidiagonal stage edge avoids the diagonal. -/
def stageDiagonalPairMap (s : Finset E) (e : E) (he : e ∈ s) :
    stagePair s ⟶ offDiagonalPair :=
  TopPair.ofSubsetMap
    (TopCat.ofHom ((ContinuousMap.eval (e,false)).prodMk (ContinuousMap.eval (e,true))))
    (fun x hx ↦ by
      change x (e,false) ≠ x (e,true)
      have ha : x (e,true) = -x (e,false) := by
        apply Subtype.ext
        simpa [he] using hx e
      rw [ha]
      exact (antipodalSection (x (e,false))).property)

omit [Fintype E] in
/-- At each remaining equator coordinate, fixing a pole gives its actual relative degree. -/
def stagePolePairMap (s : Finset E) (e : E) (he : e ∉ s) (b k : Bool) :
    stagePair s ⟶ offDiagonalPair :=
  TopPair.ofSubsetMap
    (TopCat.ofHom ((ContinuousMap.const (Ambient E) (nativePole k)).prodMk
      (ContinuousMap.eval (e,b))))
    (fun x hx ↦ by
      change nativePole k ≠ x (e,b)
      intro hp
      have hh : (x (e,b) : Vec3) 2 = 0 := by
        have h : ∀ b, (x (e,b) : Vec3) 2 = 0 := by simpa [he] using hx e
        exact h b
      rw [← hp, nativePole_height] at hh
      cases k <;> norm_num at hh)

omit [Fintype E] in
/-- The diagonal degree at the actual antidiagonal edge of a stage. -/
def stageDiagonalDegree (s : Finset E) (e : E) (he : e ∈ s) :
    (stagePair s).singularHomology Zₘ 2 ⟶ Zₘ :=
  TopPair.singularHomologyMap (stageDiagonalPairMap s e he) Zₘ 2 ≫ diagonalRelativeDegree

omit [Fintype E] in
/-- The degree at one actual pole of one stage coordinate. -/
def stagePoleDegree (s : Finset E) (e : E) (he : e ∉ s) (b k : Bool) :
    (stagePair s).singularHomology Zₘ 2 ⟶ Zₘ :=
  TopPair.singularHomologyMap (stagePolePairMap s e he b k) Zₘ 2 ≫ diagonalRelativeDegree

omit [Fintype E] in
private theorem constant_homology_map (p : UnitSphere) :
    (H₂).map (TopCat.ofHom (ContinuousMap.const (Ambient E) p)) = 0 := by
  let f : TopCat.of (Ambient E) ⟶ TopCat.of PUnit.{1} := TopCat.ofHom (.const _ PUnit.unit)
  let g : TopCat.of PUnit.{1} ⟶ TopCat.of UnitSphere := TopCat.ofHom (.const _ p)
  change (H₂).map (f ≫ g) = _
  rw [Functor.map_comp]
  have hz := isZero_singularHomologyFunctor_of_contractibleSpace Zₘ
    (TopCat.of PUnit.{1}) (n := 2) (by decide)
  rw [hz.eq_of_tgt ((H₂).map f) 0, zero_comp]

omit [Fintype E] in
theorem stageDiagonalDegree_absolute (s : Finset E) (e : E) (he : e ∈ s)
    (a : IntegralSecondHomology (Ambient E)) :
    stageDiagonalDegree s e he ((stagePair s).singularHomologyπ Zₘ 2 a) =
      dartDegree (e,false) a + dartDegree (e,true) a := by
  let f : TopCat.of (Ambient E) ⟶ TopCat.of (UnitSphere × UnitSphere) :=
    TopPair.Hom.fst (stageDiagonalPairMap s e he)
  let fst : TopCat.of (UnitSphere × UnitSphere) ⟶ TopCat.of UnitSphere :=
    TopCat.ofHom ContinuousMap.fst
  let snd : TopCat.of (UnitSphere × UnitSphere) ⟶ TopCat.of UnitSphere :=
    TopCat.ofHom ContinuousMap.snd
  have hf : f =
      TopCat.ofHom ((ContinuousMap.eval (e,false)).prodMk (ContinuousMap.eval (e,true))) := by
    dsimp only [f, stageDiagonalPairMap]
    erw [TopPair.ofSubsetMap_fst]
  have hfst : f ≫ fst = TopCat.ofHom (ContinuousMap.eval (e,false)) := by rw [hf]; rfl
  have hsnd : f ≫ snd = TopCat.ofHom (ContinuousMap.eval (e,true)) := by rw [hf]; rfl
  have hh : (stagePair s).singularHomologyπ Zₘ 2 ≫ stageDiagonalDegree s e he =
      dartDegree (e,false) + dartDegree (e,true) := by
    unfold stageDiagonalDegree
    erw [← Category.assoc, ← TopPair.singularHomologyπ_naturality, Category.assoc,
      singularHomologyπ_comp_diagonalRelativeDegree, diagonalAmbientDegree_def,
      ← Category.assoc, Preadditive.comp_add]
    change ((H₂).map f ≫ (H₂).map fst + (H₂).map f ≫ (H₂).map snd) ≫
      sphereTwoHomologyIso.hom = _
    rw [← Functor.map_comp, ← Functor.map_comp, hfst, hsnd, Preadditive.add_comp]
    rfl
  exact ConcreteCategory.congr_hom hh a

omit [Fintype E] in
theorem stagePoleDegree_absolute (s : Finset E) (e : E) (he : e ∉ s) (b k : Bool)
    (a : IntegralSecondHomology (Ambient E)) :
    stagePoleDegree s e he b k ((stagePair s).singularHomologyπ Zₘ 2 a) =
      dartDegree (e,b) a := by
  let f : TopCat.of (Ambient E) ⟶ TopCat.of (UnitSphere × UnitSphere) :=
    TopPair.Hom.fst (stagePolePairMap s e he b k)
  let fst : TopCat.of (UnitSphere × UnitSphere) ⟶ TopCat.of UnitSphere :=
    TopCat.ofHom ContinuousMap.fst
  let snd : TopCat.of (UnitSphere × UnitSphere) ⟶ TopCat.of UnitSphere :=
    TopCat.ofHom ContinuousMap.snd
  have hf : f = TopCat.ofHom ((ContinuousMap.const (Ambient E) (nativePole k)).prodMk
      (ContinuousMap.eval (e,b))) := by
    dsimp only [f, stagePolePairMap]
    erw [TopPair.ofSubsetMap_fst]
  have hfst : f ≫ fst = TopCat.ofHom (ContinuousMap.const (Ambient E) (nativePole k)) := by
    rw [hf]
    rfl
  have hsnd : f ≫ snd = TopCat.ofHom (ContinuousMap.eval (e,b)) := by
    rw [hf]
    rfl
  have hh : (stagePair s).singularHomologyπ Zₘ 2 ≫ stagePoleDegree s e he b k =
      dartDegree (e,b) := by
    unfold stagePoleDegree
    erw [← Category.assoc, ← TopPair.singularHomologyπ_naturality, Category.assoc,
      singularHomologyπ_comp_diagonalRelativeDegree, diagonalAmbientDegree_def,
      ← Category.assoc, Preadditive.comp_add]
    change ((H₂).map f ≫ (H₂).map fst + (H₂).map f ≫ (H₂).map snd) ≫
      sphereTwoHomologyIso.hom = _
    rw [← Functor.map_comp, ← Functor.map_comp, hfst, hsnd, constant_homology_map, zero_add]
    rfl
  exact ConcreteCategory.congr_hom hh a

omit [Fintype E] in
/-- The actual stage character, without computing its relative homology group. -/
def stageDegrees (s : Finset E) :
    (stagePair s).singularHomology Zₘ 2 ⟶ ModuleCat.of ℤ (E → ℤ) :=
  ModuleCat.ofHom (LinearMap.pi fun e ↦ if he : e ∈ s then
    (2 : ℤ) • (stageDiagonalDegree s e he).hom else
    (stagePoleDegree s e he false false).hom + (stagePoleDegree s e he false true).hom +
    (stagePoleDegree s e he true false).hom + (stagePoleDegree s e he true true).hom)

omit [Fintype E] in
/-- Every intermediate edge-stage character restricts to the same ambient degree map. -/
theorem stageDegrees_absolute (s : Finset E) :
    (stagePair s).singularHomologyπ Zₘ 2 ≫ stageDegrees s = ambientDegrees := by
  ext a e
  change ((if he : e ∈ s then
      (2 : ℤ) • (stageDiagonalDegree s e he).hom else
      (stagePoleDegree s e he false false).hom + (stagePoleDegree s e he false true).hom +
      (stagePoleDegree s e he true false).hom + (stagePoleDegree s e he true true).hom)
      ((stagePair s).singularHomologyπ Zₘ 2 a)) = _
  split_ifs with he
  · change 2 * stageDiagonalDegree s e he ((stagePair s).singularHomologyπ Zₘ 2 a) = _
    erw [stageDiagonalDegree_absolute, ambientDegrees_apply]
  · change stagePoleDegree s e he false false ((stagePair s).singularHomologyπ Zₘ 2 a) +
      stagePoleDegree s e he false true ((stagePair s).singularHomologyπ Zₘ 2 a) +
      stagePoleDegree s e he true false ((stagePair s).singularHomologyπ Zₘ 2 a) +
      stagePoleDegree s e he true true ((stagePair s).singularHomologyπ Zₘ 2 a) = _
    erw [stagePoleDegree_absolute, stagePoleDegree_absolute, stagePoleDegree_absolute,
      stagePoleDegree_absolute, ambientDegrees_apply]
    ring

end JainFirst.Pairwise.GraphCoefficients
