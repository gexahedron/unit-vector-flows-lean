module

public import JainFirst.BackgroundBrane
public import JainFirst.AntidiagonalRelativePiTwo
public import JainFirst.FiniteFieldFlow
public import JainFirst.TrineRelativeBackground
import all JainFirst.AntidiagonalRelative
import all JainFirst.BackgroundRestriction
import all JainFirst.TrineRelativeBackground
import all JainFirst.DiagonalComplement
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.AlgebraicTopology.Cohomology.Point

/-!
# The graph background and its disc weights

The flow supplies the common ambient background for the two graph constraints.
On a vertex the graph's three sphere weights determine the trine disc weights.
On an edge the two equal sphere weights give a relative character with value `q`
on the positive factor-sphere generator. The ambient class carried by the
antidiagonal sphere itself has weight `1`.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open scoped BigOperators

namespace JainFirst

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Uₘ" K => ModuleCat.of ℤ (Additive Kˣ)
local notation "F₂bar" => AlgebraicClosure (ZMod 2)

variable {K : Type} [Field K] [IsAlgClosed K]

/-- The trine lift for a triple of sphere weights with zero reciprocal sum. Its evaluations
give the weights of the three positively diagonal-oriented disc classes. -/
theorem exists_trineBackgroundBrane (q : Fin 3 → Kˣ)
    (hq : ∑ i, ((q i : K)⁻¹) = 0) :
    ∃ b : Fin 3 → Kˣ, (∑ i, (b i : K)) = 0 ∧
      ∃ β : BackgroundBrane trinePair (Uₘ K) (trineSphereBackground q),
        β.val = trineRelativeBackground b ∧
          ∀ i, β.evaluate (trineDiagonalBasis i) = Additive.ofMul (b i) := by
  obtain ⟨b, hb, hβ⟩ := exists_trineRelativeBackground q hq
  exact ⟨b, hb, ⟨trineRelativeBackground b, hβ⟩, rfl,
    trineRelativeBackground_eval_diagonalBasis b⟩

/-- The edge background with weight `q` on both of its factor spheres. -/
def antidiagonalSphereBackground (q : Kˣ) : CohomologyTwo (Uₘ K) antidiagonalPair.fst :=
  pullbackTwo _ ContinuousMap.fst (sphereClassOfUnit K q) +
    pullbackTwo _ ContinuousMap.snd (sphereClassOfUnit K q)

private def coefficientByDegree (q : Kˣ) : Zₘ ⟶ Uₘ K :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (Additive Kˣ) (Additive.ofMul q))

private theorem absolute_antidiagonal_kronecker (q : Kˣ) :
    antidiagonalPair.fst.singularKronecker ℤ 2 (antidiagonalSphereBackground q) =
      diagonalAmbientDegree ≫ coefficientByDegree q := by
  change (TopCat.of (UnitSphere × UnitSphere)).singularKronecker ℤ 2
    (antidiagonalSphereBackground q) = _
  rw [antidiagonalSphereBackground]
  erw [map_add]
  change (TopCat.of (UnitSphere × UnitSphere)).singularKronecker ℤ 2
      (TopCat.singularCohomologyMap (TopCat.ofHom ContinuousMap.fst) 2 (sphereClassOfUnit K q)) +
    (TopCat.of (UnitSphere × UnitSphere)).singularKronecker ℤ 2
      (TopCat.singularCohomologyMap (TopCat.ofHom ContinuousMap.snd) 2 (sphereClassOfUnit K q)) = _
  simp only [TopCat.singularKronecker_naturality, singularKronecker_sphereClassOfUnit,
    diagonalAmbientDegree_def, sphereTwoHomologyIso, Preadditive.add_comp,
    Iso.trans_hom, Iso.symm_hom, Category.assoc, coefficientByDegree]

private theorem relative_antidiagonal_degree :
    antidiagonalPair.singularHomologyπ Zₘ 2 ≫ antidiagonalSecondHomologyIso.hom =
      diagonalAmbientDegree := by
  rw [antidiagonalSecondHomologyIso_hom, ← Category.assoc,
    ← TopPair.singularHomologyπ_naturality, antidiagonalPairToOffDiagonal_fst]
  erw [TopCat.toSSet.map_id, SSet.homologyMap_id, Category.id_comp]
  exact singularHomologyπ_comp_diagonalRelativeDegree

private theorem antidiagonal_homologyπ_surjective :
    Function.Surjective (antidiagonalPair.singularHomologyπ Zₘ 2) := by
  let p := (roundTrineDisc 0).1
  obtain ⟨x, hx⟩ : ∃ x, antidiagonalPair.singularHomologyπ Zₘ 2 x =
      antidiagonalSphereFactorClass p false := by
    rw [antidiagonalSphereFactorClass]
    exact ⟨_, rfl⟩
  intro z
  let n : ℤ := antidiagonalSecondHomologyIso.hom z
  refine ⟨n • x, antidiagonalSecondHomologyIso.toLinearEquiv.injective ?_⟩
  change antidiagonalSecondHomologyIso.hom (antidiagonalPair.singularHomologyπ Zₘ 2 (n • x)) = n
  rw [map_zsmul, map_zsmul, hx, antidiagonalSecondHomologyIso_sphereFactor, zsmul_eq_mul, mul_one]
  rfl

/-- The equal-weight edge background lifts to a brane on the antidiagonal. -/
def antidiagonalBackgroundBrane (q : Kˣ) :
    BackgroundBrane antidiagonalPair (Uₘ K) (antidiagonalSphereBackground q) := by
  let : Injective (Uₘ K) := injective_units_module K
  let e := ChainComplex.kroneckerEquiv ℤ (antidiagonalPair.singularChainComplex Zₘ) (Uₘ K) 2
  let β := e.symm (antidiagonalSecondHomologyIso.hom ≫ coefficientByDegree q)
  have hβ : antidiagonalPair.singularKronecker ℤ 2 β =
      antidiagonalSecondHomologyIso.hom ≫ coefficientByDegree q := by
    rw [TopPair.singularKronecker_def, ← ChainComplex.kroneckerEquiv_apply]
    exact e.apply_symm_apply _
  refine ⟨β, ?_⟩
  apply (antidiagonalPair.fst.singularKroneckerEquiv (R := Zₘ) (M := Uₘ K) ℤ 2).injective
  erw [TopCat.singularKroneckerEquiv_apply, TopCat.singularKroneckerEquiv_apply]
  rw [TopPair.singularKronecker_singularCohomologyπ, hβ, ← Category.assoc,
    relative_antidiagonal_degree]
  exact (absolute_antidiagonal_kronecker q).symm

/-- The edge brane evaluates a relative class by raising its sphere weight to the relative
degree, expressed here as integer scalar multiplication in the additive group of units. -/
theorem antidiagonalBackgroundBrane_evaluate (q : Kˣ)
    (β : BackgroundBrane antidiagonalPair (Uₘ K) (antidiagonalSphereBackground q))
    (z : ↥(antidiagonalPair.singularHomology Zₘ 2)) :
    β.evaluate z =
      (antidiagonalSecondHomologyIso.hom z : ℤ) • Additive.ofMul q := by
  obtain ⟨x, rfl⟩ := antidiagonal_homologyπ_surjective z
  have h := β.evaluate_absolute x
  rw [absolute_antidiagonal_kronecker, ← relative_antidiagonal_degree] at h
  exact h

/-- The positive generator of the edge relative disc group has weight `q`. -/
theorem antidiagonalBackgroundBrane_evaluate_generator (q : Kˣ)
    (β : BackgroundBrane antidiagonalPair (Uₘ K) (antidiagonalSphereBackground q))
    (b : antidiagonalGraph) :
    β.evaluate (antidiagonalRelativeHurewicz b (antidiagonalRelativePiTwoGenerator b)) =
      Additive.ofMul q := by
  rw [antidiagonalRelativePiTwoGenerator_hurewicz b ((roundTrineDisc 0).1) false,
    antidiagonalBackgroundBrane_evaluate, antidiagonalSecondHomologyIso_sphereFactor, one_zsmul]

/-- The ambient class carried by any two-cycle of the antidiagonal has unit weight. -/
theorem antidiagonalSphereBackground_evaluate_on_antidiagonal (q : Kˣ)
    (z : IntegralSecondHomology UnitSphere) :
    (antidiagonalPair.fst.singularKronecker ℤ 2 (antidiagonalSphereBackground q)).hom
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj Zₘ).map antidiagonalPair.map z) = 0 := by
  have h := (BackgroundBrane.nonempty_iff (P := antidiagonalPair)).mp
    ⟨antidiagonalBackgroundBrane q⟩
  have h' := TopCat.singularKronecker_naturality antidiagonalPair.map ℤ 2
    (antidiagonalSphereBackground q)
  rw [h, map_zero] at h'
  exact ConcreteCategory.congr_hom h'.symm z

namespace Graph

variable {V E : Type} [Fintype E] (G : Graph V E)

/-- The pair of the ambient dart spheres and the vertex constraint. -/
abbrev vertexBranePair : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere)) G.vertexConstraint

/-- The pair of the ambient dart spheres and the edge constraint. -/
abbrev edgeBranePair (E : Type) : TopPair.{0} :=
  TopPair.ofSubset (X := TopCat.of (Dart E → UnitSphere)) (edgeConstraint E)

/-- A bridgeless cubic graph has a common weighted background for its two constraints, with
trine branes carrying the induced triple of weights at each vertex and equal-weight edge
branes furnished by `antidiagonalBackgroundBrane`. -/
theorem exists_weightedBackgroundBranes (hc : G.Cubic) (hb : G.Bridgeless) :
    ∃ q : Dart E → F₂barˣ,
      (∀ e, q (e, false) = q (e, true)) ∧
      Nonempty (BackgroundBrane (G.vertexBranePair) (Uₘ F₂bar)
        (sphereBackground F₂bar (D := Dart E) q)) ∧
      Nonempty (BackgroundBrane (edgeBranePair E) (Uₘ F₂bar)
        (sphereBackground F₂bar (D := Dart E) q)) ∧
      ∀ (v : V) (φ : Fin 3 ≃ G.Incident v), ∃ b : Fin 3 → F₂barˣ,
        (∑ i, (b i : F₂bar)) = 0 ∧
        ∃ β : BackgroundBrane trinePair (Uₘ F₂bar)
          (trineSphereBackground (fun i => q (φ i).val)),
          ∀ i, β.evaluate (trineDiagonalBasis i) = Additive.ofMul (b i) := by
  obtain ⟨q, he, hv⟩ := G.exists_compatible_sphereWeights hb
  obtain ⟨⟨βV, hV⟩, ⟨βE, hE⟩⟩ :=
    G.exists_relative_sphereBackground hc F₂bar q (fun e => (he e).symm)
  refine ⟨q, he, ⟨⟨βV, hV⟩⟩, ⟨⟨βE, hE⟩⟩, fun v φ => ?_⟩
  let : Fintype (G.Incident v) := Fintype.ofEquiv (Fin 3) φ
  obtain ⟨b, hsum, β, _, hβ⟩ := exists_trineBackgroundBrane (fun i => q (φ i).val)
    ((φ.sum_comp (fun d => ((q d.val : F₂bar)⁻¹))).trans (hv v))
  exact ⟨b, hsum, β, hβ⟩

private def insertCoordinates {D J T : Type} [TopologicalSpace T] (e : J ↪ D)
    (f : J → C(T, UnitSphere)) (a : D → UnitSphere) : C(T, D → UnitSphere) := by
  classical
  exact ContinuousMap.pi fun d => if h : d ∈ Set.range e then f h.choose
    else ContinuousMap.const T (a d)

private lemma eval_insertCoordinates {D J T : Type} [TopologicalSpace T] (e : J ↪ D)
    (f : J → C(T, UnitSphere)) (a : D → UnitSphere) (j : J) :
    (ContinuousMap.eval (e j)).comp (insertCoordinates e f a) = f j := by
  classical
  apply ContinuousMap.ext
  intro x
  have h : e j ∈ Set.range e := ⟨j, rfl⟩
  change (if h : e j ∈ Set.range e then f h.choose else ContinuousMap.const T (a (e j))) x = f j x
  rw [dite_eq_left h, e.injective h.choose_spec]

private lemma eval_insertCoordinates_of_notMem {D J T : Type} [TopologicalSpace T] (e : J ↪ D)
    (f : J → C(T, UnitSphere)) (a : D → UnitSphere) {d : D} (h : d ∉ Set.range e) :
    (ContinuousMap.eval d).comp (insertCoordinates e f a) = ContinuousMap.const T (a d) := by
  classical
  apply ContinuousMap.ext
  intro x
  change (if h' : d ∈ Set.range e then f h'.choose else ContinuousMap.const T (a d)) x = _
  rw [dite_eq_right h]

private lemma pullbackTwo_const (M : ModuleCat.{0} ℤ) {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (p : Y) (a : CohomologyTwo M Y) :
    pullbackTwo M (ContinuousMap.const X p) a = 0 := by
  let f := ContinuousMap.const X (PUnit.unit : PUnit.{1})
  let g := ContinuousMap.const PUnit.{1} p
  have hz : Limits.IsZero (CohomologyTwo M PUnit.{1}) :=
    isZero_singularCohomology_of_contractibleSpace Zₘ ℤ M (TopCat.of PUnit.{1}) (by decide)
  let : Subsingleton (CohomologyTwo M PUnit.{1}) := ModuleCat.isZero_iff_subsingleton.mp hz
  change pullbackTwo M (g.comp f) a = 0
  rw [pullbackTwo_comp_apply, Subsingleton.elim (pullbackTwo M g a) 0, map_zero]

private lemma pullback_insertCoordinates {D J T : Type} [Fintype D] [Fintype J]
    [TopologicalSpace T] (e : J ↪ D) (f : J → C(T, UnitSphere)) (a : D → UnitSphere)
    (q : D → Kˣ) :
    pullbackTwo _ (insertCoordinates e f a) (sphereBackground K q) =
      ∑ j, pullbackTwo _ (f j) (sphereClassOfUnit K (q (e j))) := by
  classical
  rw [sphereBackground, summedSphereClass, map_sum]
  simp_rw [← pullbackTwo_comp_apply]
  have hsubset : Finset.univ.map e ⊆ (Finset.univ : Finset D) := Finset.subset_univ _
  have hzero (d : D) (hd : d ∉ Finset.univ.map e) :
      pullbackTwo _ ((ContinuousMap.eval d).comp (insertCoordinates e f a))
        (sphereClassOfUnit K (q d)) = 0 := by
    have hn : d ∉ Set.range e := fun ⟨j, hj⟩ =>
      hd (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, hj⟩)
    rw [eval_insertCoordinates_of_notMem e f a hn, pullbackTwo_const]
  rw [← Finset.sum_subset hsubset (fun d _ hd => hzero d hd), Finset.sum_map]
  simp only [eval_insertCoordinates]

private def vertexDart (v : V) (φ : Fin 3 ≃ G.Incident v) : Fin 3 ↪ Dart E where
  toFun i := (φ i).val
  inj' := fun _ _ h => φ.injective (Subtype.ext h)

/-- Insert the trine at a vertex and fix the other dart coordinates at a point of the
vertex constraint. This is a map of pairs and thus pushes forward relative disc classes. -/
def vertexBraneFactor (φ : ∀ v, Fin 3 ≃ G.Incident v) (v : V) (a : G.vertexConstraint) :
    trinePair ⟶ G.vertexBranePair := by
  classical
  let e := G.vertexDart v (φ v)
  let f := insertCoordinates e trineSphereProjection a.val
  have h (p : trinePair.snd) : f p.val ∈ G.vertexConstraint := by
    apply (G.mem_vertexConstraint_iff_trine φ _).2
    intro w
    by_cases hw : w = v
    · subst w
      have he (i : Fin 3) : f p.val (φ v i).val = trineSphereProjection i p.val :=
        DFunLike.congr_fun (eval_insertCoordinates e trineSphereProjection a.val i) p.val
      simp_rw [he, trineSphereProjection_apply]
      exact (trineMomentCoordinates_eq_zero_iff_mem_trine p.val).1 p.property
    · have he (i : Fin 3) : f p.val (φ w i).val = a.val (φ w i).val := by
        have hn : (φ w i).val ∉ Set.range e := by
          rintro ⟨j, hj⟩
          apply hw
          exact (φ w i).property.symm.trans
            ((congrArg G.vertex hj).symm.trans (φ v j).property)
        exact DFunLike.congr_fun (eval_insertCoordinates_of_notMem e _ a.val hn) p.val
      simp_rw [he]
      exact (G.mem_vertexConstraint_iff_trine φ a.val).1 a.property w
  exact TopPair.ofHom (TopCat.ofHom f)
    (TopCat.ofHom ⟨fun p => ⟨f p.val, h p⟩,
      (f.continuous.comp continuous_subtype_val).subtype_mk h⟩) (by ext; rfl)

/-- An ambient vertex brane gives the trine evaluation on a disc inserted in that vertex. -/
theorem evaluate_vertexBraneFactor [CharP K 2] (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (v : V) (a : G.vertexConstraint) (q : Dart E → Kˣ)
    (β : BackgroundBrane G.vertexBranePair (Uₘ K) (sphereBackground K (D := Dart E) q))
    (γ : BackgroundBrane trinePair (Uₘ K) (trineSphereBackground (fun i => q (φ v i).val)))
    (z : IntegralTrineRelativeSecondHomology) :
    β.evaluate (TopPair.singularHomologyMap (G.vertexBraneFactor φ v a) Zₘ 2 z) =
      γ.evaluate z := by
  let f := G.vertexBraneFactor φ v a
  refine (β.evaluate_pullback f z).symm.trans ?_
  have hχ : TopCat.singularCohomologyMap (TopPair.Hom.fst f) 2 (sphereBackground K q) =
      trineSphereBackground (fun i => q (φ v i).val) := by
    change pullbackTwo _ (insertCoordinates (G.vertexDart v (φ v)) trineSphereProjection a.val)
      (sphereBackground K q) = _
    exact pullback_insertCoordinates _ _ _ _
  have h := injective_trineRelativeBackground_to_absolute (K := K)
    ((β.pullback f).property.trans (hχ.trans γ.property.symm))
  change (trinePair.singularKronecker ℤ 2 (β.pullback f).val).hom z = _
  rw [h]

private def edgeDart (e : E) : Bool ↪ Dart E where
  toFun b := (e, b)
  inj' := fun _ _ h => congrArg Prod.snd h

private def edgeProjection : Bool → C(UnitSphere × UnitSphere, UnitSphere)
  | false => ContinuousMap.fst
  | true => ContinuousMap.snd

/-- Insert an edge antidiagonal and fix the other dart coordinates at a point of the
edge constraint. This is a map of pairs. -/
def edgeBraneFactor (e : E) (a : edgeConstraint E) : antidiagonalPair ⟶ edgeBranePair E := by
  classical
  let f := insertCoordinates (edgeDart e) edgeProjection a.val
  have h (p : UnitSphere) : f (antidiagonalPair.map p) ∈ edgeConstraint E := by
    intro e'
    by_cases he : e' = e
    · subst e'
      have hf (b : Bool) : f (antidiagonalPair.map p) (e, b) =
          edgeProjection b (antidiagonalPair.map p) :=
        DFunLike.congr_fun (eval_insertCoordinates (edgeDart e) edgeProjection a.val b) _
      change (f (antidiagonalPair.map p) (e, true) : Vec3) =
        -(f (antidiagonalPair.map p) (e, false) : Vec3)
      rw [hf true, hf false]
      change (roundSphereAntipode p : Vec3) = -(p : Vec3)
      rw [roundSphereAntipode]
      exact coe_neg_sphere p
    · have hf (b : Bool) : f (antidiagonalPair.map p) (e', b) = a.val (e', b) := by
        have hn : (e', b) ∉ Set.range (edgeDart e) := by
          rintro ⟨j, hj⟩
          exact he (congrArg Prod.fst hj).symm
        exact DFunLike.congr_fun (eval_insertCoordinates_of_notMem (edgeDart e) _ a.val hn) _
      change (f (antidiagonalPair.map p) (e', true) : Vec3) =
        -(f (antidiagonalPair.map p) (e', false) : Vec3)
      rw [hf true, hf false]
      exact a.property e'
  exact TopPair.ofHom (TopCat.ofHom f)
    (TopCat.ofHom ⟨fun p => ⟨f (antidiagonalPair.map p), h p⟩,
      (f.continuous.comp antidiagonalPair.map.hom.continuous).subtype_mk h⟩) (by ext; rfl)

/-- On a relative class inserted at an edge, the global brane evaluates the common edge weight
to the relative degree of that class. The positive generator has degree one. -/
theorem evaluate_edgeBraneFactor (e : E) (a : edgeConstraint E) (q : Dart E → Kˣ)
    (he : q (e, false) = q (e, true))
    (β : BackgroundBrane (edgeBranePair E) (Uₘ K) (sphereBackground K (D := Dart E) q))
    (z : ↥(antidiagonalPair.singularHomology Zₘ 2)) :
    β.evaluate (TopPair.singularHomologyMap (edgeBraneFactor e a) Zₘ 2 z) =
      (antidiagonalSecondHomologyIso.hom z : ℤ) • Additive.ofMul (q (e, false)) := by
  let f := edgeBraneFactor e a
  refine (β.evaluate_pullback f z).symm.trans ?_
  have hχ : TopCat.singularCohomologyMap (TopPair.Hom.fst f) 2 (sphereBackground K q) =
      antidiagonalSphereBackground (q (e, false)) := by
    change pullbackTwo _ (insertCoordinates (edgeDart e) edgeProjection a.val)
      (sphereBackground K q) = _
    rw [pullback_insertCoordinates, Fintype.sum_bool]
    rw [add_comm]
    change pullbackTwo _ ContinuousMap.fst (sphereClassOfUnit K (q (e, false))) +
      pullbackTwo _ ContinuousMap.snd (sphereClassOfUnit K (q (e, true))) = _
    rw [← he]
    rfl
  let γ : BackgroundBrane antidiagonalPair (Uₘ K) (antidiagonalSphereBackground (q (e, false))) :=
    ⟨(β.pullback f).val, (β.pullback f).property.trans hχ⟩
  exact antidiagonalBackgroundBrane_evaluate (q (e, false)) γ z

end Graph

end JainFirst
