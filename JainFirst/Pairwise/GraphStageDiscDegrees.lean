module

public import JainFirst.Floer.GraphStageDiscClass
public import JainFirst.Floer.GraphStageDiscGeometry
public import JainFirst.Pairwise.GraphBaseCoefficientProduct
import all JainFirst.Floer.GraphStageDiscClass
import all JainFirst.Pairwise.NativeStageDegreeArea
import all JainFirst.Pairwise.NativeGraphDegrees

/-!
# Native degree and coefficient of an original graph-stage hemisphere

The full hemisphere insertion class has the singleton degree vector at its
actual inactive edge. This follows from the literal pair maps: projection to
the moving dart recovers the scalar hemisphere, while every other projection
factors through its boundary subspace and vanishes in relative homology.

Both hemispheres in either dart consequently have exactly the same original
native upper-boundary coefficient. No replacement class or degree functional
is introduced.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {E : Type} [DecidableEq E]

/-- Every other inactive dart sees zero full relative class, because its
literal insertion-projection composite is constant in the equator. -/
theorem graphStageDiscClass_projection_other (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p : edgeStage s) (a : E) (ha : a ∉ s) (c : Bool)
    (hca : (a, c) ≠ (e, b)) :
    TopPair.singularHomologyMap (stageEquatorPairMap s a ha c) Zₘ 2
      (graphStageDiscClass s e he b k p) = 0 := by
  let f := graphStageEquatorFactor s e he b p ≫ stageEquatorPairMap s a ha c
  let q : equatorSpherePair.snd := TopPair.Hom.snd (stageEquatorPairMap s a ha c) p
  let g : equatorSpherePair.fst ⟶ equatorSpherePair.snd :=
    TopCat.ofHom (ContinuousMap.const _ q)
  have hg : g ≫ equatorSpherePair.map = TopPair.Hom.fst f := by
    apply TopCat.ext
    intro z
    change OnePoint.homeomorphSphere.symm (p.val (a, c)) =
      OnePoint.homeomorphSphere.symm
        (Function.update p.val (e, b) (OnePoint.homeomorphSphere z) (a, c))
    rw [Function.update_of_ne hca]
  change (TopPair.singularHomologyMap (graphStageEquatorFactor s e he b p) Zₘ 2 ≫
    TopPair.singularHomologyMap (stageEquatorPairMap s a ha c) Zₘ 2) _ = _
  rw [← TopPair.singularHomologyMap_comp,
    TopPair.singularHomologyMap_eq_zero_of_fac f Zₘ g hg]
  rfl

/-- An active antidiagonal edge sees zero native diagonal degree of a
hemisphere inserted at the distinct inactive edge. -/
theorem graphStageDiscClass_diagonalDegree (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p : edgeStage s) (a : E) (ha : a ∈ s) :
    stageDiagonalDegree s a ha (graphStageDiscClass s e he b k p) = 0 := by
  have hae : a ≠ e := fun h ↦ he (h ▸ ha)
  let f := graphStageEquatorFactor s e he b p ≫ stageDiagonalPairMap s a ha
  let q : offDiagonalPair.snd := TopPair.Hom.snd (stageDiagonalPairMap s a ha) p
  let g : equatorSpherePair.fst ⟶ offDiagonalPair.snd :=
    TopCat.ofHom (ContinuousMap.const _ q)
  have hg : g ≫ offDiagonalPair.map = TopPair.Hom.fst f := by
    apply TopCat.ext
    intro z
    change (p.val (a, false), p.val (a, true)) =
      (Function.update p.val (e, b) (OnePoint.homeomorphSphere z) (a, false),
        Function.update p.val (e, b) (OnePoint.homeomorphSphere z) (a, true))
    rw [Function.update_of_ne (fun h ↦ hae (congrArg Prod.fst h)),
      Function.update_of_ne (fun h ↦ hae (congrArg Prod.fst h))]
  change diagonalRelativeDegree
    ((TopPair.singularHomologyMap (graphStageEquatorFactor s e he b p) Zₘ 2 ≫
      TopPair.singularHomologyMap (stageDiagonalPairMap s a ha) Zₘ 2) _) = _
  rw [← TopPair.singularHomologyMap_comp,
    TopPair.singularHomologyMap_eq_zero_of_fac f Zₘ g hg]
  simp

/-- The native pole intersections of the full class retain its actual edge,
dart and hemisphere, with no passage to a quotient degree class. -/
theorem graphStageDiscClass_poleDegree (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p : edgeStage s) (a : E) (ha : a ∉ s) (c l : Bool) :
    stagePoleDegree s a ha c l (graphStageDiscClass s e he b k p) =
      if (a, c) = (e, b) then (if l = k then 1 else 0) else 0 := by
  rw [← stageEquatorDegree_eq_stagePoleDegree]
  change hemisphereDegree l
    (TopPair.singularHomologyMap (stageEquatorPairMap s a ha c) Zₘ 2
      (graphStageDiscClass s e he b k p)) = _
  by_cases h : (a, c) = (e, b)
  · have hae : a = e := congrArg Prod.fst h
    have hcb : c = b := congrArg Prod.snd h
    subst a
    subst c
    rw [graphStageDiscClass_projection, EquatorDisc.hemisphereDegree_standard]
    simp
  · rw [graphStageDiscClass_projection_other s e he b k p a ha c h]
    simp [h]

/-- The four hemisphere classes at each inactive edge remain distinct as
full integral classes, even though their native coefficient weights agree. -/
theorem graphStageDiscClass_eq_iff (s : Finset E) (e a : E)
    (he : e ∉ s) (ha : a ∉ s) (b k c l : Bool) (p : edgeStage s) :
    graphStageDiscClass s e he b k p = graphStageDiscClass s a ha c l p ↔
      e = a ∧ b = c ∧ k = l := by
  constructor
  · intro h
    have hd := congrArg (stagePoleDegree s e he b k) h
    rw [graphStageDiscClass_poleDegree, graphStageDiscClass_poleDegree] at hd
    simp only [ite_true] at hd
    split_ifs at hd with hbc hkl <;> try omega
    exact ⟨congrArg Prod.fst hbc, congrArg Prod.snd hbc, hkl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- The existing native degree vector of a complete original hemisphere
class is exactly the singleton at its inactive graph edge. -/
theorem graphStageDiscClass_stageDegrees (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p : edgeStage s) (a : E) :
    stageDegrees s (graphStageDiscClass s e he b k p) a = if a = e then 1 else 0 := by
  by_cases ha : a ∈ s
  · have hae : a ≠ e := fun h ↦ he (h ▸ ha)
    rw [graphStageDegrees_of_mem s a ha, graphStageDiscClass_diagonalDegree]
    simp [hae]
  · rw [graphStageDegrees_of_notMem s a ha,
      graphStageDiscClass_poleDegree, graphStageDiscClass_poleDegree,
      graphStageDiscClass_poleDegree, graphStageDiscClass_poleDegree]
    by_cases hae : a = e
    · subst a
      cases b <;> cases k <;> simp
    · simp [hae]

/-- The complete original class has total native degree one. -/
theorem graphStageDiscClass_sum_stageDegrees [Fintype E] (s : Finset E) (e : E)
    (he : e ∉ s) (b k : Bool) (p : edgeStage s) :
    ∑ a : E, stageDegrees s (graphStageDiscClass s e he b k p) a = 1 := by
  calc
    _ = ∑ a : E, (if a = e then (1 : ℤ) else 0) :=
      Finset.sum_congr rfl fun a _ ↦ graphStageDiscClass_stageDegrees s e he b k p a
    _ = 1 := by simp

variable {V : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

omit [DecidableEq E] in
/-- The original upper-boundary disc insertion reads the negative native
stage degree vector in the common graph coefficient system. -/
theorem stageExponent_stageDisc (s : Finset E) (B : DiscClass (edgeStage s)) :
    stageExponent G φ s
      (PolygonClass.disc (X := TopCat.of (Ambient E))
        (stripLabels G.vertexConstraint (edgeStage s)) true B) = -stageDegrees s B := by
  change polygonExponent G φ (stageClassMap G s _) = _
  rw [stageClassMap_disc_stage, polygonExponent_disc]
  rfl

variable {K : Type} [Field K]

/-- The literal native coefficient of an upper-boundary graph-stage disc. -/
def stageUpperDiscUnitWeight (s : Finset E) (f : E → Kˣ)
    (B : DiscClass (edgeStage s)) : Kˣ :=
  ∏ a, f a ^ stageExponent G φ s
    (PolygonClass.disc (X := TopCat.of (Ambient E))
      (stripLabels G.vertexConstraint (edgeStage s)) true B) a

omit [DecidableEq E] in
theorem stageUpperDiscUnitWeight_eq_stageDegrees (s : Finset E) (f : E → Kˣ)
    (B : DiscClass (edgeStage s)) :
    stageUpperDiscUnitWeight G φ s f B = ∏ a, f a ^ (-stageDegrees s B a) :=
  congrArg (fun d : E → ℤ ↦ ∏ a, f a ^ d a) (stageExponent_stageDisc G φ s B)

/-- Every one-dart hemisphere has exactly the reciprocal of its original
edge unit. Both darts and both hemispheres have this same native coefficient. -/
theorem stageUpperDiscUnitWeight_hemisphere (s : Finset E) (f : E → Kˣ)
    (e : E) (he : e ∉ s) (b k : Bool) (p : edgeStage s) :
    stageUpperDiscUnitWeight G φ s f (graphStageDiscClass s e he b k p) = (f e)⁻¹ := by
  rw [stageUpperDiscUnitWeight_eq_stageDegrees]
  rw [Finset.prod_eq_single e]
  · erw [graphStageDiscClass_stageDegrees]
    simp
  · intro a _ hae
    erw [graphStageDiscClass_stageDegrees]
    simp [hae]
  · simp

end JainFirst.Pairwise.GraphCoefficients
