module

public import JainFirst.Floer.V4.Cards.PotentialVertexGeometry
import all JainFirst.Floer.V4.Cards.PotentialVertexGeometry
import all JainFirst.Floer.V4.Cards.PotentialVertex
import all JainFirst.Floer.V4.DiscPotentials
import all JainFirst.Floer.DiscPotential
import all JainFirst.Floer.Triangle
import all JainFirst.TrineLagrangian
import all TauCeti.Topology.Category.TopPair

/-!
# The marked vertex product fibre

Insertion descends to the actual marked-disc quotient and preserves its relative class.
Zero-index constancy is stated explicitly wherever it is needed for surjectivity.
No finiteness, evaluation-covering, or regularity hypothesis enters the equivalence.
-/

public noncomputable section

open CategoryTheory Function Metric Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

private def markedClass
    {F H M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {L : Set M}
    {J : SmoothAlmostComplexStructure I M} {B : DiscClass L}
    (a : MarkedDisc J 1 B) : DiscModuli J 1 B := Quotient.mk _ a

private theorem fibre_mk_eq
    {F H M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {L : Set M}
    {J : SmoothAlmostComplexStructure I M} {μ : DiscClass L → ℤ} {p : L}
    {B C : DiscClass L} (hB : μ B = 2) (hC : μ C = 2)
    (a : MarkedDisc J 1 B) (b : MarkedDisc J 1 C)
    (ha : DiscModuli.eval 0 (markedClass a) = p)
    (hb : DiscModuli.eval 0 (markedClass b) = p)
    (hclass : B = C) (f : DiscAutomorphism)
    (hmaps : EqOn a.map.val (b.map.val ∘ f.toFun) closedDisc)
    (hmarks : ∀ i, f.toFun (a.mark i) = b.mark i) :
    (⟨⟨B, hB⟩, ⟨markedClass a, ha⟩⟩ : MaslovTwoEvaluationFiber J μ p) =
      ⟨⟨C, hC⟩, ⟨markedClass b, hb⟩⟩ := by
  subst C
  apply congrArg (Sigma.mk (⟨B, hB⟩ : {A : DiscClass L // μ A = 2}))
  apply Subtype.ext
  exact Quotient.sound ⟨f, hmaps, hmarks⟩

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

private def insertedMarked (v : V) (p : G.vertexConstraint) {B : DiscClass triangle}
    (u : MarkedDisc triangleProductStructure 1 B) :
    MarkedDisc (potentialProductStructure (Dart E)) 1
      (TopPair.singularHomologyMap (G.vertexBraneFactor φ v p) Zₘ 2 B) where
  map := vertexHolomorphicInsertion G φ v p u.map
  class_eq := (vertexDiscInsertion_relClass G φ v p u.map.val).trans
    (congrArg (TopPair.singularHomologyMap (G.vertexBraneFactor φ v p) Zₘ 2) u.class_eq)
  mark := u.mark

/-- Insertion of the actual one-marked quotient, in the prescribed inserted class. -/
def vertexDiscModuliInsertion (v : V) (p : G.vertexConstraint) (B : DiscClass triangle) :
    DiscModuli triangleProductStructure 1 B →
      DiscModuli (potentialProductStructure (Dart E)) 1
        (TopPair.singularHomologyMap (G.vertexBraneFactor φ v p) Zₘ 2 B) :=
  Quotient.map (insertedMarked G φ v p) (by
    rintro a b ⟨f, h, hm⟩
    refine ⟨f, fun z hz ↦ ?_, hm⟩
    exact congrArg (TopPair.Hom.fst (G.vertexBraneFactor φ v p)) (h hz))

omit [Fintype V] in
/-- Marked insertion sends the factor evaluation fibre into the global evaluation fibre. -/
theorem vertexDiscModuliInsertion_eval (v : V) (p : G.vertexConstraint)
    {B : DiscClass triangle} (u : DiscModuli triangleProductStructure 1 B)
    (hu : DiscModuli.eval 0 u = vertexEvaluationPoint G φ p v) :
    DiscModuli.eval 0 (vertexDiscModuliInsertion G φ v p B u) = p := by
  induction u using Quotient.inductionOn with
  | h a => exact vertexDiscInsertion_eval G φ v p a.map.val (a.mark 0) hu

/-- Class-refined insertion on the actual disjoint union of factor evaluation fibres. -/
def vertexEvaluationInsertion (p : G.vertexConstraint) :
    (Σ v, MaslovTwoEvaluationFiber (L := triangle) triangleProductStructure
      (fun B ↦ trineRelativeMaslov B) (vertexEvaluationPoint G φ p v)) →
        MaslovTwoEvaluationFiber (potentialProductStructure (Dart E)) (vertexMaslov G φ) p
  | ⟨v, ⟨⟨B, hB⟩, u⟩⟩ =>
    ⟨⟨TopPair.singularHomologyMap (G.vertexBraneFactor φ v p) Zₘ 2 B,
      (vertexMaslov_insertedClass G φ v p B).trans hB⟩,
      ⟨vertexDiscModuliInsertion G φ v p B u.val,
        vertexDiscModuliInsertion_eval G φ v p u.val u.property⟩⟩

/-- The class of insertion is exactly the prescribed factorwise homology insertion. -/
theorem vertexEvaluationInsertion_class (p : G.vertexConstraint) (v : V)
    (u : MaslovTwoEvaluationFiber (L := triangle) triangleProductStructure
      (fun B ↦ trineRelativeMaslov B) (vertexEvaluationPoint G φ p v)) :
    (vertexEvaluationInsertion G φ p ⟨v, u⟩).1.val =
      TopPair.singularHomologyMap (G.vertexBraneFactor φ v p) Zₘ 2 u.1.val := by
  rcases u with ⟨⟨B, hB⟩, u⟩
  rfl

/-- Marked insertion is injective, including the active-vertex label. -/
theorem vertexEvaluationInsertion_injective (p : G.vertexConstraint) :
    Injective (vertexEvaluationInsertion G φ p) := by
  rintro ⟨v, ⟨⟨B, hB⟩, a, ha⟩⟩ ⟨w, ⟨⟨C, hC⟩, b, hb⟩⟩ h
  change trineRelativeMaslov B = 2 at hB
  change trineRelativeMaslov C = 2 at hC
  have hclass := congrArg (fun u ↦ u.1.val) h
  change TopPair.singularHomologyMap (G.vertexBraneFactor φ v p) Zₘ 2 B =
    TopPair.singularHomologyMap (G.vertexBraneFactor φ w p) Zₘ 2 C at hclass
  have hvw : v = w := by
    by_contra hne
    have he := congrArg (fun A ↦ trineRelativeMaslov
      (TopPair.singularHomologyMap (vertexProjection G φ v) Zₘ 2 A)) hclass
    rw [vertexProjection_insertedClass,
      vertexProjection_insertedClass_other G φ w v hne p C, map_zero, hB] at he
    norm_num at he
  subst w
  have hBC : B = C := by
    have he := congrArg (TopPair.singularHomologyMap (vertexProjection G φ v) Zₘ 2) hclass
    simpa only [vertexProjection_insertedClass] using he
  subst C
  apply congrArg (Sigma.mk v)
  apply congrArg (Sigma.mk (⟨B, hB⟩ : {A : DiscClass triangle // trineRelativeMaslov A = 2}))
  apply Subtype.ext
  obtain ⟨a', rfl⟩ := Quotient.exists_rep a
  obtain ⟨b', rfl⟩ := Quotient.exists_rep b
  have hm : vertexDiscModuliInsertion G φ v p B (markedClass a') =
      vertexDiscModuliInsertion G φ v p B (markedClass b') := by
    exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)
  obtain ⟨f, hf, hmark⟩ := Quotient.exact hm
  apply Quotient.sound
  refine ⟨f, fun z hz ↦ ?_, hmark⟩
  have he := congrArg (fun x : Dart E → UnitSphere ↦
    (x (φ v 0).val, x (φ v 1).val, x (φ v 2).val)) (hf hz)
  exact ((vertexDiscProjection_insertion G φ v p a'.map.val hz).symm.trans he).trans
    (vertexDiscProjection_insertion G φ v p b'.map.val (f.mapsTo_closed hz))

/-- The single-active-factor theorem for actual vertex discs, from zero-index constancy. -/
theorem vertex_maslovTwo_one_nonconstant_factor
    (hzero : ∀ u : HolomorphicDisc triangleModel triangle triangleProductStructure,
      trineRelativeMaslov u.val.relClass = 0 → ¬ u.val.Nonconstant)
    (u : HolomorphicDisc (sphereProductModel (Dart E)) G.vertexConstraint
      (potentialProductStructure (Dart E))) (hμ : vertexMaslov G φ u.val.relClass = 2) :
    ∃ v, trineRelativeMaslov (vertexHolomorphicProjection G φ v u).val.relClass = 2 ∧
      (vertexHolomorphicProjection G φ v u).val.Nonconstant ∧
      ∀ w, w ≠ v → ¬ (vertexHolomorphicProjection G φ w u).val.Nonconstant := by
  have hs : ∑ v, trineRelativeMaslov (vertexHolomorphicProjection G φ v u).val.relClass =
      (2 : ℤ) := (vertexMaslov_eq_sum_projections G φ u.val).symm.trans hμ
  have hz (v : V) : ¬ (vertexHolomorphicProjection G φ v u).val.Nonconstant ↔
      trineRelativeMaslov (vertexHolomorphicProjection G φ v u).val.relClass = 0 := by
    refine ⟨fun h ↦ ?_, hzero _⟩
    rw [disc_relClass_eq_zero_of_not_nonconstant _ h, map_zero]
  obtain ⟨v, hv, hnc, hw⟩ := maslovTwo_one_nonconstant_factor
    (fun v ↦ (trineRelativeMaslov (vertexHolomorphicProjection G φ v u).val.relClass : ℤ))
    (fun v ↦ ¬ (vertexHolomorphicProjection G φ v u).val.Nonconstant)
    (fun v ↦ triangleProduct_maslov_nonneg (vertexHolomorphicProjection G φ v u))
    (fun v hpos ↦ (Int.two_le_iff_pos_of_even
      (trineRelativeMaslov_even (vertexHolomorphicProjection G φ v u).val.relClass)).2 hpos)
    hz hs
  exact ⟨v, hv, not_not.mp hnc, hw⟩

omit [Fintype V] in
private theorem reconstruct_disc (v : V) (p : G.vertexConstraint)
    (u : Disc (sphereProductModel (Dart E)) G.vertexConstraint)
    (b : discBoundary) (hb : u.eval b = p)
    (hconst : ∀ w, w ≠ v → ¬ (vertexDiscProjection G φ w u).Nonconstant) :
    EqOn u (vertexDiscInsertion G φ v p (vertexDiscProjection G φ v u)) closedDisc := by
  intro z hz
  funext d
  by_cases hd : G.vertex d = v
  · obtain ⟨i, hi⟩ := (φ v).surjective ⟨d, hd⟩
    have hdi : (φ v i).val = d := congrArg Subtype.val hi
    change u z d = (TopPair.Hom.fst (G.vertexBraneFactor φ v p))
      (vertexDiscProjection G φ v u z) d
    rw [← hdi, factor_apply]
    fin_cases i <;> simp only [trineSphereProjection_apply] <;> rfl
  · let w := G.vertex d
    obtain ⟨i, hi⟩ := (φ w).surjective ⟨d, rfl⟩
    have hdi : (φ w i).val = d := congrArg Subtype.val hi
    have he : vertexDiscProjection G φ w u z = vertexDiscProjection G φ w u b := by
      by_contra hne
      exact hconst w hd ⟨⟨z, hz⟩, ⟨b, sphere_subset_closedBall b.property⟩, hne⟩
    have he' := congrArg (fun x ↦ trineSphereProjection i x) he
    rw [vertexDiscProjection_component, vertexDiscProjection_component, hdi] at he'
    have hbd := congrFun (congrArg Subtype.val hb) d
    exact he'.trans hbd |>.trans (factor_apply_other G φ v p _ d hd).symm

/-- Every actual Maslov-two global fibre element is inserted from its active factor,
provided zero-index triangle discs are constant. -/
theorem vertexEvaluationInsertion_surjective
    (hzero : ∀ u : HolomorphicDisc triangleModel triangle triangleProductStructure,
      trineRelativeMaslov u.val.relClass = 0 → ¬ u.val.Nonconstant)
    (p : G.vertexConstraint) : Surjective (vertexEvaluationInsertion G φ p) := by
  rintro ⟨⟨B, hB⟩, a, ha⟩
  obtain ⟨a', rfl⟩ := Quotient.exists_rep a
  change a'.map.val.eval (a'.mark 0) = p at ha
  have hμ : vertexMaslov G φ a'.map.val.relClass = 2 := by
    rw [a'.class_eq]
    exact hB
  obtain ⟨v, hv, -, hw⟩ := vertex_maslovTwo_one_nonconstant_factor G φ hzero a'.map hμ
  let c : MarkedDisc triangleProductStructure 1
      (vertexDiscProjection G φ v a'.map.val).relClass :=
    { map := vertexHolomorphicProjection G φ v a'.map
      class_eq := rfl
      mark := a'.mark }
  have heval : DiscModuli.eval 0 (markedClass c) = vertexEvaluationPoint G φ p v := by
    change (vertexDiscProjection G φ v a'.map.val).eval (a'.mark 0) = _
    rw [vertexDiscProjection_eval, ha]
  refine ⟨⟨v, ⟨⟨_, hv⟩, ⟨markedClass c, heval⟩⟩⟩, ?_⟩
  have heq := reconstruct_disc G φ v p a'.map.val (a'.mark 0) ha hw
  apply fibre_mk_eq
    ((vertexMaslov_insertedClass G φ v p _).trans hv) hB
    (insertedMarked G φ v p c) a'
    (vertexDiscModuliInsertion_eval G φ v p _ heval) ha (f := DiscAutomorphism.refl)
  · rw [← vertexDiscInsertion_relClass]
    exact (disc_relClass_eq_of_eqOn heq).symm.trans a'.class_eq
  · exact heq.symm
  · exact fun _ ↦ rfl

/-- The actual vertex product evaluation fibre is the disjoint union of factor fibres.
The sole geometric premise is constancy of zero-index triangle discs. -/
def vertexProductEvaluationEquiv_of_zero_constancy
    (hzero : ∀ u : HolomorphicDisc triangleModel triangle triangleProductStructure,
      trineRelativeMaslov u.val.relClass = 0 → ¬ u.val.Nonconstant)
    (p : G.vertexConstraint) :
    (Σ v, MaslovTwoEvaluationFiber (L := triangle) triangleProductStructure
      (fun B ↦ trineRelativeMaslov B) (vertexEvaluationPoint G φ p v)) ≃
        MaslovTwoEvaluationFiber (potentialProductStructure (Dart E)) (vertexMaslov G φ) p :=
  Equiv.ofBijective (vertexEvaluationInsertion G φ p)
    ⟨vertexEvaluationInsertion_injective G φ p,
      vertexEvaluationInsertion_surjective G φ hzero p⟩

/-- The product equivalence has exactly the insertion-class equation required by POT. -/
theorem vertexProductEvaluationEquiv_of_zero_constancy_class
    (hzero : ∀ u : HolomorphicDisc triangleModel triangle triangleProductStructure,
      trineRelativeMaslov u.val.relClass = 0 → ¬ u.val.Nonconstant)
    (p : G.vertexConstraint) (v : V)
    (u : MaslovTwoEvaluationFiber (L := triangle) triangleProductStructure
      (fun B ↦ trineRelativeMaslov B) (vertexEvaluationPoint G φ p v)) :
    (vertexProductEvaluationEquiv_of_zero_constancy G φ hzero p ⟨v, u⟩).1.val =
      TopPair.singularHomologyMap (G.vertexBraneFactor φ v p) Zₘ 2 u.1.val :=
  vertexEvaluationInsertion_class G φ p v u

end JainFirst.Floer.V4
