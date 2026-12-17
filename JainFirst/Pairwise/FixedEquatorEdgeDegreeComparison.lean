module

public import JainFirst.Pairwise.NativeGraphDegrees
public import TauCeti.AlgebraicTopology.Singular.Contractible
import all JainFirst.Pairwise.NativeGraphDegrees
import all TauCeti.Topology.Category.TopPair

/-!
# Fixed active-edge degree comparison

SOURCE-ONLY, UNCOMPILED. At an actual fixed equatorial antidiagonal pair,
the active diagonal degree and the four empty-stage pole degrees agree
with their already fixed ambient normalization. The singleton boundary is
contractible, so every relative class has an actual ambient lift. No degree
equality, Maslov normalization or arbitrary character is a premise.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Set TauCeti

namespace JainFirst.Pairwise.NativeStageCommonTorus

open GraphCoefficients NativeTorusWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "K" => TopCat.of (UnitSphere × UnitSphere)
local notation "H₂" => Functor.obj (singularHomologyFunctor _ 2) Zₘ

/-- The same actual local two-sphere ambient, with its one fixed boundary point. -/
abbrev fixedEquatorEdgePair (q : UnitSphere) : TopPair.{0} :=
  TopPair.ofSubset (X := K) ({(q, -q)} : Set (UnitSphere × UnitSphere))

/-- The two original sphere components of an edge. -/
def fixedEdgeProjection (b : Bool) : C(UnitSphere × UnitSphere, UnitSphere) :=
  if b then ContinuousMap.snd else ContinuousMap.fst

/-- The already fixed oriented sphere degree of one local component. -/
def fixedEdgeAbsoluteDegree (b : Bool) : (H₂).obj K ⟶ Zₘ :=
  (H₂).map (TopCat.ofHom (fixedEdgeProjection b)) ≫ sphereTwoHomologyIso.hom

/-- The active relative map retains the actual two coordinates. -/
def fixedEquatorEdgeDiagonalMap (q : UnitSphere) :
    fixedEquatorEdgePair q ⟶ offDiagonalPair :=
  TopPair.ofSubsetMap (𝟙 K) (by
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    change q ≠ -q
    exact (antipodalSection q).property)

/-- A fixed antidiagonal point with an equatorial first component has two
equatorial components. -/
theorem fixedEquatorEdge_component_height (q : UnitSphere)
    (hq : (q : Vec3) 2 = 0) (b : Bool) :
    ((fixedEdgeProjection b (q, -q) : UnitSphere) : Vec3) 2 = 0 := by
  cases b
  · exact hq
  · change ((-q : UnitSphere) : Vec3) 2 = 0
    rw [coe_neg_sphere]
    simp only [PiLp.neg_apply, hq, neg_zero]

/-- Each original pole-and-component map is defined on the same fixed
equatorial boundary. -/
def fixedEquatorEdgePoleMap (q : UnitSphere) (hq : (q : Vec3) 2 = 0)
    (b k : Bool) : fixedEquatorEdgePair q ⟶ offDiagonalPair :=
  TopPair.ofSubsetMap
    (TopCat.ofHom ((ContinuousMap.const (UnitSphere × UnitSphere) (nativePole k)).prodMk
      (fixedEdgeProjection b))) (by
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    change nativePole k ≠ fixedEdgeProjection b (q, -q)
    intro hp
    have hh := fixedEquatorEdge_component_height q hq b
    rw [← hp, nativePole_height] at hh
    cases k <;> norm_num at hh)

def fixedEquatorEdgeDiagonalDegree (q : UnitSphere)
    (B : ↥((fixedEquatorEdgePair q).singularHomology Zₘ 2)) : ℤ :=
  diagonalRelativeDegree
    (TopPair.singularHomologyMap (fixedEquatorEdgeDiagonalMap q) Zₘ 2 B)

def fixedEquatorEdgePoleDegree (q : UnitSphere) (hq : (q : Vec3) 2 = 0)
    (b k : Bool) (B : ↥((fixedEquatorEdgePair q).singularHomology Zₘ 2)) : ℤ :=
  diagonalRelativeDegree
    (TopPair.singularHomologyMap (fixedEquatorEdgePoleMap q hq b k) Zₘ 2 B)

private theorem fixedEdge_constant_homology_map (p : UnitSphere) :
    (H₂).map (TopCat.ofHom (ContinuousMap.const (UnitSphere × UnitSphere) p)) = 0 := by
  let f : K ⟶ TopCat.of PUnit.{1} := TopCat.ofHom (.const _ PUnit.unit)
  let g : TopCat.of PUnit.{1} ⟶ TopCat.of UnitSphere := TopCat.ofHom (.const _ p)
  change (H₂).map (f ≫ g) = _
  rw [Functor.map_comp]
  have hz := isZero_singularHomologyFunctor_of_contractibleSpace Zₘ
    (TopCat.of PUnit.{1}) (n := 2) (by decide)
  rw [hz.eq_of_tgt ((H₂).map f) 0, zero_comp]

/-- The singleton-boundary active degree has the original ambient value. -/
theorem fixedEquatorEdgeDiagonalDegree_absolute (q : UnitSphere)
    (A : IntegralSecondHomology (UnitSphere × UnitSphere)) :
    fixedEquatorEdgeDiagonalDegree q
      ((fixedEquatorEdgePair q).singularHomologyπ Zₘ 2 A) =
      fixedEdgeAbsoluteDegree false A + fixedEdgeAbsoluteDegree true A := by
  let f := fixedEquatorEdgeDiagonalMap q
  have hf : TopPair.Hom.fst f = 𝟙 K := rfl
  have h : (fixedEquatorEdgePair q).singularHomologyπ Zₘ 2 ≫
      TopPair.singularHomologyMap f Zₘ 2 ≫ diagonalRelativeDegree =
      fixedEdgeAbsoluteDegree false + fixedEdgeAbsoluteDegree true := by
    erw [← Category.assoc, ← TopPair.singularHomologyπ_naturality, Category.assoc,
      singularHomologyπ_comp_diagonalRelativeDegree, hf, CategoryTheory.Functor.map_id,
      SSet.homologyMap_id, Category.id_comp, diagonalAmbientDegree_def, Preadditive.add_comp]
    rfl
  exact ConcreteCategory.congr_hom h A

/-- Each singleton-boundary pole degree has the original ambient value of
its one actual sphere component. -/
theorem fixedEquatorEdgePoleDegree_absolute (q : UnitSphere)
    (hq : (q : Vec3) 2 = 0) (b k : Bool)
    (A : IntegralSecondHomology (UnitSphere × UnitSphere)) :
    fixedEquatorEdgePoleDegree q hq b k
      ((fixedEquatorEdgePair q).singularHomologyπ Zₘ 2 A) = fixedEdgeAbsoluteDegree b A := by
  let f := fixedEquatorEdgePoleMap q hq b k
  let fst : K ⟶ TopCat.of UnitSphere := TopCat.ofHom ContinuousMap.fst
  let snd : K ⟶ TopCat.of UnitSphere := TopCat.ofHom ContinuousMap.snd
  have hf : TopPair.Hom.fst f =
      TopCat.ofHom ((ContinuousMap.const (UnitSphere × UnitSphere) (nativePole k)).prodMk
        (fixedEdgeProjection b)) := rfl
  have hfst : TopPair.Hom.fst f ≫ fst =
      TopCat.ofHom (ContinuousMap.const (UnitSphere × UnitSphere) (nativePole k)) := rfl
  have hsnd : TopPair.Hom.fst f ≫ snd = TopCat.ofHom (fixedEdgeProjection b) := rfl
  have h : (fixedEquatorEdgePair q).singularHomologyπ Zₘ 2 ≫
      TopPair.singularHomologyMap f Zₘ 2 ≫ diagonalRelativeDegree = fixedEdgeAbsoluteDegree b := by
    rw [← Category.assoc, ← TopPair.singularHomologyπ_naturality, Category.assoc,
      singularHomologyπ_comp_diagonalRelativeDegree, diagonalAmbientDegree_def,
      ← Category.assoc, Preadditive.comp_add]
    change ((H₂).map (TopPair.Hom.fst f) ≫ (H₂).map fst +
      (H₂).map (TopPair.Hom.fst f) ≫ (H₂).map snd) ≫ sphereTwoHomologyIso.hom = _
    rw [← Functor.map_comp, ← Functor.map_comp, hfst, hsnd,
      fixedEdge_constant_homology_map, zero_add]
    rfl
  exact ConcreteCategory.congr_hom h A

/-- Contractibility of the ACTUAL singleton boundary supplies an ambient
lift of every class, rather than a comparison certificate. -/
theorem fixedEquatorEdge_relative_lifts (q : UnitSphere)
    (B : ↥((fixedEquatorEdgePair q).singularHomology Zₘ 2)) :
    ∃ A : IntegralSecondHomology (UnitSphere × UnitSphere),
      (fixedEquatorEdgePair q).singularHomologyπ Zₘ 2 A = B := by
  let : ContractibleSpace (fixedEquatorEdgePair q).snd := by
    change ContractibleSpace ({(q, -q)} : Set (UnitSphere × UnitSphere))
    infer_instance
  let : IsIso ((fixedEquatorEdgePair q).singularHomologyπ Zₘ 2) :=
    TopPair.isIso_singularHomologyπ_of_contractibleSpace (fixedEquatorEdgePair q) Zₘ 1
  exact (ModuleCat.epi_iff_surjective ((fixedEquatorEdgePair q).singularHomologyπ Zₘ 2)).mp
    inferInstance B

/-- On every actual relative class at the fixed active point, the original
active-edge exponent equals the four original empty-stage pole exponents. -/
theorem fixedEquatorEdge_two_diagonalDegree_eq_four_poleDegrees
    (q : UnitSphere) (hq : (q : Vec3) 2 = 0)
    (B : ↥((fixedEquatorEdgePair q).singularHomology Zₘ 2)) :
    2 * fixedEquatorEdgeDiagonalDegree q B =
      fixedEquatorEdgePoleDegree q hq false false B +
      fixedEquatorEdgePoleDegree q hq false true B +
      fixedEquatorEdgePoleDegree q hq true false B +
      fixedEquatorEdgePoleDegree q hq true true B := by
  obtain ⟨A, rfl⟩ := fixedEquatorEdge_relative_lifts q B
  rw [fixedEquatorEdgeDiagonalDegree_absolute,
    fixedEquatorEdgePoleDegree_absolute, fixedEquatorEdgePoleDegree_absolute,
    fixedEquatorEdgePoleDegree_absolute, fixedEquatorEdgePoleDegree_absolute]
  ring

end JainFirst.Pairwise.NativeStageCommonTorus
