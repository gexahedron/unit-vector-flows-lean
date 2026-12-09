module

public import JainFirst.Pairwise.NativeStageCommonTorusTopology
public import JainFirst.Pairwise.FixedEquatorEdgeDegreeComparison
import all JainFirst.Pairwise.NativeStageCommonTorusTopology
import all JainFirst.Pairwise.NativeGraphDegrees

/-!
# Original native degree restrictions on the actual common subtorus

SOURCE-ONLY, UNCOMPILED. Inactive original pole maps agree literally. At an
active edge the actual two-coordinate projection has fixed equatorial
antidiagonal boundary, so it factors through the actual singleton point pair
whose ambient normalization was derived separately. No desired degree or
Maslov equality is an input.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Set TauCeti

namespace JainFirst.Pairwise.NativeStageCommonTorus

open GraphCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {E : Type} [Fintype E] [DecidableEq E]

/-- Read the actual fixed active pair from the original full ambient. The
boundary map is constant because those two physical coordinates are fixed. -/
def commonTorusToFixedEdge (s : Finset E) (e : E) (he : e ∈ s) :
    commonTorusPair s ⟶ fixedEquatorEdgePair fixedActivePoint :=
  TopPair.ofHom
    (TopCat.ofHom ((ContinuousMap.eval (e, false)).prodMk (ContinuousMap.eval (e, true))))
    (TopCat.ofHom (ContinuousMap.const (commonTorusCarrier s)
      (⟨(fixedActivePoint, -fixedActivePoint), Set.mem_singleton _⟩ :
        ({(fixedActivePoint, -fixedActivePoint)} : Set (UnitSphere × UnitSphere))))) (by
    apply TopCat.ext
    intro p
    change (fixedActivePoint, -fixedActivePoint) =
      (commonTorusParam s p (e, false), commonTorusParam s p (e, true))
    rw [commonTorusParam_active_false s p e he, commonTorusParam_active_true s p e he])

/-- The active map is the literal diagonal map after the actual fixed-point
pair projection. Equality follows from the ambient maps and target embedding. -/
theorem commonTorusToStage_diagonal_factor (s : Finset E) (e : E) (he : e ∈ s) :
    commonTorusToStage s ≫ stageDiagonalPairMap s e he =
      commonTorusToFixedEdge s e he ≫ fixedEquatorEdgeDiagonalMap fixedActivePoint := by
  apply TopPair.hom_ext_of_fst
  erw [TopPair.Hom.fst_comp, commonTorusToStage_fst, Category.id_comp,
    stageDiagonalPairMap, TopPair.ofSubsetMap_fst, TopPair.Hom.fst_comp,
    fixedEquatorEdgeDiagonalMap, TopPair.ofSubsetMap_fst, Category.comp_id]
  rfl

/-- Each original empty-stage pole map likewise factors through the SAME
actual fixed active point pair. -/
theorem commonTorusToEmptyStage_pole_factor (s : Finset E) (e : E) (he : e ∈ s)
    (b k : Bool) :
    commonTorusToEmptyStage s ≫ stagePolePairMap (∅ : Finset E) e
        (Finset.notMem_empty e) b k =
      commonTorusToFixedEdge s e he ≫
        fixedEquatorEdgePoleMap fixedActivePoint fixedActivePoint_height b k := by
  apply TopPair.hom_ext_of_fst
  erw [TopPair.Hom.fst_comp, commonTorusToEmptyStage_fst, Category.id_comp,
    stagePolePairMap, TopPair.ofSubsetMap_fst, TopPair.Hom.fst_comp,
    fixedEquatorEdgePoleMap, TopPair.ofSubsetMap_fst]
  apply TopCat.ext
  intro x
  erw [TopCat.comp_app]
  cases b <;> rfl

/-- No coordinate or pole changes occur at an inactive dart. -/
theorem commonTorusToStage_inactive_pole_eq_emptyStage (s : Finset E) (e : E)
    (he : e ∉ s) (b k : Bool) :
    commonTorusToStage s ≫ stagePolePairMap s e he b k =
      commonTorusToEmptyStage s ≫ stagePolePairMap (∅ : Finset E) e
        (Finset.notMem_empty e) b k := by
  apply TopPair.hom_ext_of_fst
  erw [TopPair.Hom.fst_comp, commonTorusToStage_fst, Category.id_comp,
    TopPair.Hom.fst_comp, commonTorusToEmptyStage_fst, Category.id_comp,
    stagePolePairMap, TopPair.ofSubsetMap_fst, stagePolePairMap, TopPair.ofSubsetMap_fst]

theorem commonTorus_stageDiagonalDegree_eq_fixedEdgeDegree (s : Finset E) (e : E)
    (he : e ∈ s) (B : ↥((commonTorusPair s).singularHomology Zₘ 2)) :
    stageDiagonalDegree s e he
      (TopPair.singularHomologyMap (commonTorusToStage s) Zₘ 2 B) =
      fixedEquatorEdgeDiagonalDegree fixedActivePoint
        (TopPair.singularHomologyMap (commonTorusToFixedEdge s e he) Zₘ 2 B) := by
  have h := congrArg (fun f ↦ diagonalRelativeDegree (TopPair.singularHomologyMap f Zₘ 2 B))
    (commonTorusToStage_diagonal_factor s e he)
  simpa only [stageDiagonalDegree, fixedEquatorEdgeDiagonalDegree,
    TopPair.singularHomologyMap_comp, ConcreteCategory.comp_apply] using h

theorem commonTorus_emptyStagePoleDegree_eq_fixedEdgeDegree (s : Finset E) (e : E)
    (he : e ∈ s) (b k : Bool) (B : ↥((commonTorusPair s).singularHomology Zₘ 2)) :
    stagePoleDegree (∅ : Finset E) e (Finset.notMem_empty e) b k
      (TopPair.singularHomologyMap (commonTorusToEmptyStage s) Zₘ 2 B) =
      fixedEquatorEdgePoleDegree fixedActivePoint fixedActivePoint_height b k
        (TopPair.singularHomologyMap (commonTorusToFixedEdge s e he) Zₘ 2 B) := by
  have h := congrArg (fun f ↦ diagonalRelativeDegree (TopPair.singularHomologyMap f Zₘ 2 B))
    (commonTorusToEmptyStage_pole_factor s e he b k)
  simpa only [stagePoleDegree, fixedEquatorEdgePoleDegree,
    TopPair.singularHomologyMap_comp, ConcreteCategory.comp_apply] using h

theorem commonTorus_inactivePoleDegree_eq_emptyStage (s : Finset E) (e : E)
    (he : e ∉ s) (b k : Bool) (B : ↥((commonTorusPair s).singularHomology Zₘ 2)) :
    stagePoleDegree s e he b k
      (TopPair.singularHomologyMap (commonTorusToStage s) Zₘ 2 B) =
      stagePoleDegree (∅ : Finset E) e (Finset.notMem_empty e) b k
        (TopPair.singularHomologyMap (commonTorusToEmptyStage s) Zₘ 2 B) := by
  have h := congrArg (fun f ↦ diagonalRelativeDegree (TopPair.singularHomologyMap f Zₘ 2 B))
    (commonTorusToStage_inactive_pole_eq_emptyStage s e he b k)
  simpa only [stagePoleDegree, TopPair.singularHomologyMap_comp,
    ConcreteCategory.comp_apply] using h

omit [Fintype E] [DecidableEq E] in
private theorem stageDegrees_apply_of_mem (s : Finset E) (e : E) (he : e ∈ s)
    (B : ↥((stagePair s).singularHomology Zₘ 2)) :
    stageDegrees s B e = 2 * stageDiagonalDegree s e he B := by
  rw [stageDegrees]
  erw [ModuleCat.ofHom_apply, LinearMap.pi_apply]
  rw [dite_eq_left he, LinearMap.smul_apply, zsmul_eq_mul]
  rw [Int.cast_id]
  simp only [ModuleCat.Hom.hom]
  rfl

omit [Fintype E] [DecidableEq E] in
private theorem stageDegrees_apply_of_not_mem (s : Finset E) (e : E) (he : e ∉ s)
    (B : ↥((stagePair s).singularHomology Zₘ 2)) :
    stageDegrees s B e = stagePoleDegree s e he false false B +
      stagePoleDegree s e he false true B + stagePoleDegree s e he true false B +
      stagePoleDegree s e he true true B := by
  rw [stageDegrees]
  erw [ModuleCat.ofHom_apply, LinearMap.pi_apply]
  rw [dite_eq_right he]
  rfl

/-- The actual active-edge pullback has exactly the four original
empty-stage pole values, derived through the fixed-point ambient lift. -/
theorem commonTorus_activeDegree_eq_emptyStageDegree (s : Finset E) (e : E)
    (he : e ∈ s) (B : ↥((commonTorusPair s).singularHomology Zₘ 2)) :
    stageDegrees s (TopPair.singularHomologyMap (commonTorusToStage s) Zₘ 2 B) e =
      stageDegrees (∅ : Finset E)
        (TopPair.singularHomologyMap (commonTorusToEmptyStage s) Zₘ 2 B) e := by
  rw [stageDegrees_apply_of_mem s e he,
    stageDegrees_apply_of_not_mem ∅ e (Finset.notMem_empty e),
    commonTorus_stageDiagonalDegree_eq_fixedEdgeDegree s e he,
    commonTorus_emptyStagePoleDegree_eq_fixedEdgeDegree s e he false false,
    commonTorus_emptyStagePoleDegree_eq_fixedEdgeDegree s e he false true,
    commonTorus_emptyStagePoleDegree_eq_fixedEdgeDegree s e he true false,
    commonTorus_emptyStagePoleDegree_eq_fixedEdgeDegree s e he true true]
  exact fixedEquatorEdge_two_diagonalDegree_eq_four_poleDegrees
    fixedActivePoint fixedActivePoint_height _

/-- On every actual common-subtorus relative class, the originally defined
native stage degree vector is the originally defined all-torus degree vector.
This concerns arbitrary stages, including both extreme stages. -/
theorem commonTorus_stageDegrees_eq_emptyStageDegrees (s : Finset E)
    (B : ↥((commonTorusPair s).singularHomology Zₘ 2)) :
    stageDegrees s (TopPair.singularHomologyMap (commonTorusToStage s) Zₘ 2 B) =
      stageDegrees (∅ : Finset E)
        (TopPair.singularHomologyMap (commonTorusToEmptyStage s) Zₘ 2 B) := by
  funext e
  by_cases he : e ∈ s
  · exact commonTorus_activeDegree_eq_emptyStageDegree s e he B
  · rw [stageDegrees_apply_of_not_mem s e he,
      stageDegrees_apply_of_not_mem ∅ e (Finset.notMem_empty e)]
    rw [commonTorus_inactivePoleDegree_eq_emptyStage s e he false false,
      commonTorus_inactivePoleDegree_eq_emptyStage s e he false true,
      commonTorus_inactivePoleDegree_eq_emptyStage s e he true false,
      commonTorus_inactivePoleDegree_eq_emptyStage s e he true true]

end JainFirst.Pairwise.NativeStageCommonTorus
