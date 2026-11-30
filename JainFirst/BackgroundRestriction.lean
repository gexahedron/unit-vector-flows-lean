module

public import JainFirst.ProjectiveTrine
public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import TauCeti.AlgebraicTopology.Singular.Sphere
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin

/-!
# Restriction of the background class to the trines and antidiagonals

We use actual singular cohomology with integral chains and coefficients in the
underlying multiplicative group of the field. On the vertex constraint, each sphere
coordinate factors through an ordered trine. On the edge constraint, the two
projections of one edge differ by the antipodal map.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory TauCeti
open scoped BigOperators

namespace JainFirst

/-- Singular cohomology in degree two with integral chains and coefficient module `M`. -/
abbrev CohomologyTwo (M : ModuleCat.{0} ℤ) (X : Type) [TopologicalSpace X] :=
  (TopCat.of X).singularCohomology (ModuleCat.of ℤ ℤ) ℤ M 2

/-- Pullback of singular degree-two cohomology along a continuous map. -/
abbrev pullbackTwo (M : ModuleCat.{0} ℤ) {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) : CohomologyTwo M Y →ₗ[ℤ] CohomologyTwo M X :=
  (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := M)
    (TopCat.ofHom f) 2).hom

/-- Degree-two singular cohomology of a pair with integral chains. -/
abbrev RelativeCohomologyTwo (M : ModuleCat.{0} ℤ) {X : Type} [TopologicalSpace X]
    (s : Set X) :=
  (TopPair.ofSubset (X := TopCat.of X) s).singularCohomology (ModuleCat.of ℤ ℤ) ℤ M 2

/-- The map from relative to absolute singular cohomology in degree two. -/
abbrev relativeToAbsoluteTwo (M : ModuleCat.{0} ℤ) {X : Type} [TopologicalSpace X] (s : Set X) :
    RelativeCohomologyTwo M s →ₗ[ℤ] CohomologyTwo M X :=
  ((TopPair.ofSubset (X := TopCat.of X) s).singularCohomologyπ (ModuleCat.of ℤ ℤ) ℤ M 2).hom

/-- A class with zero pullback to the subspace has a relative lift by the exact sequence
of the pair. -/
theorem exists_relativeClass_of_pullbackTwo_eq_zero (M : ModuleCat.{0} ℤ)
    {X : Type} [TopologicalSpace X] (s : Set X) (a : CohomologyTwo M X)
    (h : pullbackTwo M (ContinuousMap.subtypeVal s) a = 0) :
    ∃ b : RelativeCohomologyTwo M s, relativeToAbsoluteTwo M s b = a :=
  (ShortComplex.moduleCat_exact_iff _).1
    ((TopPair.ofSubset (X := TopCat.of X) s).singularCohomology_exact_space
      (ModuleCat.of ℤ ℤ) ℤ M 2) a h

private theorem pullbackTwo_comp_apply (M : ModuleCat.{0} ℤ) {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (a : CohomologyTwo M Z) :
    pullbackTwo M (g.comp f) a = pullbackTwo M f (pullbackTwo M g a) := by
  have h := TopCat.singularCohomologyMap_comp (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := M)
    (TopCat.ofHom f) (TopCat.ofHom g) 2
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) a

/-- The sum of the pullbacks of the sphere classes along their coordinate projections. -/
def summedSphereClass (M : ModuleCat.{0} ℤ) {D : Type} [Fintype D]
    (a : D → CohomologyTwo M UnitSphere) : CohomologyTwo M (D → UnitSphere) :=
  ∑ d, pullbackTwo M (ContinuousMap.eval d) (a d)

/-- The class whose value on the standard generator of integral sphere homology is the
given unit, regarded as an element of the additive coefficient group. -/
def sphereClassOfUnit (K : Type) [Field K] [IsAlgClosed K] (q : Kˣ) :
    CohomologyTwo (ModuleCat.of ℤ (Additive Kˣ)) UnitSphere := by
  let R := ModuleCat.of ℤ ℤ
  let M := ModuleCat.of ℤ (Additive Kˣ)
  let : Injective M := injective_units_module K
  let e := ((reducedSingularHomologySuccIso R 1).app (TopCat.of UnitSphere)).symm ≪≫
    reducedSingularHomologySphereIso R (EuclideanSpace.basisFun (Fin 3) ℝ)
  exact ((TopCat.of UnitSphere).singularKroneckerEquiv (R := R) (M := M) ℤ 2).symm
    (e.hom ≫ ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (Additive Kˣ) (Additive.ofMul q)))

/-- Kronecker evaluation of a sphere weight is its multiple by the oriented sphere degree. -/
theorem singularKronecker_sphereClassOfUnit (K : Type) [Field K] [IsAlgClosed K] (q : Kˣ) :
    (TopCat.of UnitSphere).singularKronecker ℤ 2 (sphereClassOfUnit K q) =
      (((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) 1).app
        (TopCat.of UnitSphere)).symm ≪≫ reducedSingularHomologySphereIso (ModuleCat.of ℤ ℤ)
        (EuclideanSpace.basisFun (Fin 3) ℝ)).hom ≫
          ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (Additive Kˣ) (Additive.ofMul q)) := by
  let : Injective (ModuleCat.of ℤ (Additive Kˣ)) := injective_units_module K
  rw [← TopCat.singularKroneckerEquiv_apply, sphereClassOfUnit]
  exact LinearEquiv.apply_symm_apply _ _

/-- The ambient cohomology class determined by a weight on every sphere factor. -/
def sphereBackground (K : Type) [Field K] [IsAlgClosed K] {D : Type} [Fintype D]
    (q : D → Kˣ) : CohomologyTwo (ModuleCat.of ℤ (Additive Kˣ)) (D → UnitSphere) :=
  summedSphereClass _ fun d ↦ sphereClassOfUnit K (q d)

namespace Graph

variable {V E : Type} (G : Graph V E) [Fintype E]

private def vertexTrine (φ : ∀ v, Fin 3 ≃ G.Incident v) (v : V) :
    C(G.vertexConstraint, TrineLevel) := by
  let f (i : Fin 3) : C(G.vertexConstraint, UnitSphere) :=
    (ContinuousMap.eval (φ v i).val).comp (ContinuousMap.subtypeVal G.vertexConstraint)
  let p := (f 0).prodMk ((f 1).prodMk (f 2))
  have hmem (x : G.vertexConstraint) : trineMomentCoordinates (p x) = 0 := by
    apply (trineMomentCoordinates_eq_zero_iff_mem_trine (p x)).2
    have h := ((G.mem_vertexConstraint_iff_trine φ x.val).1 x.property) v
    convert h using 1
    funext i
    fin_cases i <;> rfl
  exact ⟨fun x ↦ ⟨p x, hmem x⟩, p.continuous.subtype_mk hmem⟩

private def readTrine (i : Fin 3) : C(TrineLevel, UnitSphere) where
  toFun x := ![x.val.1, x.val.2.1, x.val.2.2] i
  continuous_toFun := by
    fin_cases i
    · exact continuous_subtype_val.fst
    · exact continuous_subtype_val.snd.fst
    · exact continuous_subtype_val.snd.snd

/-- The sum of the coordinate classes restricts to zero on the vertex constraints of a
cubic graph. Each coordinate pullback factors through a trine with vanishing `H²`. -/
theorem pullback_summedSphereClass_vertex_eq_zero (hc : G.Cubic)
    (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    (a : Dart E → CohomologyTwo (ModuleCat.of ℤ (Additive Kˣ)) UnitSphere) :
    pullbackTwo _ (ContinuousMap.subtypeVal G.vertexConstraint) (summedSphereClass _ a) = 0 := by
  classical
  let i := ContinuousMap.subtypeVal G.vertexConstraint
  let φ (v : V) : Fin 3 ≃ G.Incident v := by
    let : Fintype (G.Incident v) := Fintype.ofFinite _
    exact (Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans (hc v))).symm
  let : Subsingleton (CohomologyTwo (ModuleCat.of ℤ (Additive Kˣ)) TrineLevel) :=
    subsingleton_singularCohomology_units_of_realProjectiveThree
      trineHomeomorphRealProjectiveThree K 2 (.inr rfl)
  rw [summedSphereClass, map_sum]
  apply Finset.sum_eq_zero
  intro d _
  let v := G.vertex d
  let j := (φ v).symm ⟨d, rfl⟩
  have hj : (φ v j).val = d := congrArg Subtype.val ((φ v).apply_symm_apply ⟨d, rfl⟩)
  have hfactor : (ContinuousMap.eval d).comp i = (readTrine j).comp (G.vertexTrine φ v) := by
    apply ContinuousMap.ext
    intro x
    change x.val d = ![x.val (φ v 0).val, x.val (φ v 1).val, x.val (φ v 2).val] j
    have hread (k : Fin 3) : ![x.val (φ v 0).val, x.val (φ v 1).val, x.val (φ v 2).val] k =
        x.val (φ v k).val := by fin_cases k <;> rfl
    rw [hread, hj]
  rw [← pullbackTwo_comp_apply, hfactor, pullbackTwo_comp_apply,
    Subsingleton.elim (pullbackTwo _ (readTrine j) (a d)) 0, map_zero]

end Graph

private def sphereAntipode : C(UnitSphere, UnitSphere) :=
  ⟨Neg.neg, continuous_neg⟩

private theorem pullbackTwo_sphereAntipode (M : ModuleCat.{0} ℤ) [Injective M]
    (a : CohomologyTwo M UnitSphere) :
    pullbackTwo M sphereAntipode a = -a := by
  let R := ModuleCat.of ℤ ℤ
  let kr := (TopCat.of UnitSphere).singularKroneckerEquiv (R := R) (M := M) ℤ 2
  have hdeg : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).map
      (TopCat.ofHom sphereAntipode) = -𝟙 _ := by
    have h := reducedSingularHomologyFunctor_map_sphere_neg R (E := Vec3) (n := 2)
      (by simp [Vec3])
    rw [show (2 : ℕ) = 1 + 1 from rfl, reducedSingularHomologyFunctor_succ] at h
    simpa only [sphereAntipode, show (-1 : ℤ) ^ 3 = -1 by decide, neg_one_zsmul] using h
  apply kr.injective
  simp only [kr, TopCat.singularKroneckerEquiv_apply, map_neg]
  change (TopCat.of UnitSphere).singularKronecker ℤ 2
      (TopCat.singularCohomologyMap (TopCat.ofHom sphereAntipode) 2 a) =
    -((TopCat.of UnitSphere).singularKronecker ℤ 2 a)
  rw [TopCat.singularKronecker_naturality, hdeg, Preadditive.neg_comp, Category.id_comp]

/-- If the two local classes of each edge agree, their sum restricts to zero on the
edge antidiagonals because the antipodal map negates degree-two cohomology. -/
theorem pullback_summedSphereClass_edge_eq_zero {E : Type} [Fintype E]
    (M : ModuleCat.{0} ℤ) [Injective M] (a : Dart E → CohomologyTwo M UnitSphere)
    (ha : ∀ e, a (e, true) = a (e, false)) :
    pullbackTwo M (ContinuousMap.subtypeVal (Graph.edgeConstraint E))
      (summedSphereClass M a) = 0 := by
  classical
  let i := ContinuousMap.subtypeVal (Graph.edgeConstraint E)
  rw [summedSphereClass, map_sum, Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro e _
  let f : C(Graph.edgeConstraint E, UnitSphere) := (ContinuousMap.eval (e, false)).comp i
  have hfactor : (ContinuousMap.eval (e, true)).comp i = sphereAntipode.comp f := by
    apply ContinuousMap.ext
    intro x
    change x.val (e, true) = -x.val (e, false)
    exact Subtype.ext (by simpa only [coe_neg_sphere] using x.property e)
  simp only [Fintype.sum_bool, ← pullbackTwo_comp_apply]
  rw [hfactor, ha, pullbackTwo_comp_apply, pullbackTwo_sphereAntipode, map_neg, neg_add_cancel]

namespace Graph

/-- The common weighted background restricts trivially to both constraints. -/
theorem pullback_sphereBackground_eq_zero {V E : Type} [Fintype E]
    (G : Graph V E) (hc : G.Cubic) (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    (q : Dart E → Kˣ) (hq : ∀ e, q (e, true) = q (e, false)) :
    pullbackTwo _ (ContinuousMap.subtypeVal G.vertexConstraint) (sphereBackground K q) = 0 ∧
      pullbackTwo _ (ContinuousMap.subtypeVal (Graph.edgeConstraint E)) (sphereBackground K q) = 0 := by
  let : Injective (ModuleCat.of ℤ (Additive Kˣ)) := injective_units_module K
  exact ⟨G.pullback_summedSphereClass_vertex_eq_zero hc K _,
    pullback_summedSphereClass_edge_eq_zero _ _ fun e ↦ congrArg (sphereClassOfUnit K) (hq e)⟩

/-- The ambient background admits a relative lift for each constraint. -/
theorem exists_relative_sphereBackground {V E : Type} [Fintype E]
    (G : Graph V E) (hc : G.Cubic) (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
    (q : Dart E → Kˣ) (hq : ∀ e, q (e, true) = q (e, false)) :
    (∃ b, relativeToAbsoluteTwo _ G.vertexConstraint b = sphereBackground K q) ∧
      (∃ b, relativeToAbsoluteTwo _ (Graph.edgeConstraint E) b = sphereBackground K q) := by
  obtain ⟨hv, he⟩ := G.pullback_sphereBackground_eq_zero hc K q hq
  exact ⟨exists_relativeClass_of_pullbackTwo_eq_zero _ _ _ hv,
    exists_relativeClass_of_pullbackTwo_eq_zero _ _ _ he⟩

end Graph

end JainFirst
