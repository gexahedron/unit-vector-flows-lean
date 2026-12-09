module

public import JainFirst.Floer.GraphStageDiscMarked
public import JainFirst.Floer.GraphStageDiscSupport
public import JainFirst.Pairwise.GraphStageDiscDegrees
import all JainFirst.Floer.GraphStageDiscMarked
import all JainFirst.Floer.GraphStageDiscProjection
import all JainFirst.Floer.V4.Cards.PotentialTorusModuli
import all JainFirst.EquatorTorusModuli
import all JainFirst.NativeInterface.V2.DiscEndpoints
import all JainFirst.Floer.Disc

/-!
# Evaluation on the original graph-stage hemisphere quotient

For every unreplaced dart and hemisphere class, literal boundary evaluation
is a homeomorphism from the original one-marked round-disc quotient onto
the whole stage. Uniqueness follows from actual minimal-area support and
the scalar hemisphere classification: the same disc automorphism is lifted
while all complementary physical coordinates stay fixed.
-/

public noncomputable section

open CategoryTheory Function Manifold Metric Set TauCeti Topology
open JainFirst.NativeInterface.V2
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Floer.V4

open JainFirst.Pairwise JainFirst.Pairwise.GraphCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {E : Type} [Fintype E] [DecidableEq E]

/-- Every original marked representative in a fixed inserted hemisphere
class has constant complementary physical coordinates. -/
theorem graphStageMarked_complement_constant (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s)
    (u : MarkedDisc (potentialProductStructure (Dart E)) 1
      (graphStageDiscClass s e he b k p₀)) :
    ∀ d : Dart E, d ≠ (e,b) → ∀ z ∈ closedDisc,
      u.map.val z d = u.map.val (u.mark 0) d := by
  have hs : ∑ a : E, stageDegrees s u.map.val.relClass a = 1 := by
    rw [u.class_eq]
    exact graphStageDiscClass_sum_stageDegrees s e he b k p₀
  obtain ⟨a, ha, c, l, hclass, _, hcomp⟩ :=
    graphStageDisc_degreeOne_active_hemisphere s u.map hs (u.mark 0)
  have hfull : u.map.val.relClass = graphStageDiscClass s a ha c l p₀ := by
    rw [graphStageDisc_relClass_reconstruct s a ha c u.map (u.mark 0) hcomp, hclass]
    exact graphStageDiscClass_eq s a ha c l (u.map.val.eval (u.mark 0)) p₀
  obtain ⟨hae, hcb, _⟩ := (graphStageDiscClass_eq_iff s a e ha he c l b k p₀).1
    (hfull.symm.trans u.class_eq)
  subst a
  subst c
  exact hcomp

/-- The moving coordinate of a representative in the full class retains
the same scalar hemisphere class. -/
theorem graphStageMarked_scalar_class (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s)
    (u : MarkedDisc (potentialProductStructure (Dart E)) 1
      (graphStageDiscClass s e he b k p₀)) :
    (graphStageEquatorDisc s e he b u.map).relClass = (EquatorDisc.standard k 1).relClass := by
  rw [graphStageEquatorDisc_relClass, u.class_eq, graphStageDiscClass_projection]

private theorem scalar_product_class (u : EquatorDisc) (k : Bool)
    (hu : u.relClass = (EquatorDisc.standard k 1).relClass) :
    EquatorTorusDisc.relClass (fun _ : Fin 1 ↦ u) = hemisphereClass (0,k) := by
  apply (equatorTorusHomologyCoordinates 1).injective
  funext v
  rcases v with ⟨i,l⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rw [equatorTorusHomologyCoordinates_apply, equatorTorusHomologyCoordinates_apply,
    EquatorTorusDisc.degree_relClass, torusHemisphereDegree_hemisphereClass]
  change hemisphereDegree l u.relClass = _
  rw [hu, EquatorDisc.hemisphereDegree_standard]
  simp

private theorem scalar_marked_reparametrization (u v : EquatorDisc) (k : Bool)
    (hu : u.relClass = (EquatorDisc.standard k 1).relClass)
    (hv : v.relClass = (EquatorDisc.standard k 1).relClass)
    (w z : Circle) (heval : u w = v z) :
    ∃ f : DiscAutomorphism, EqOn u (v ∘ f.toFun) closedDisc ∧ f.toFun w = z := by
  let x : EquatorTorusDisc.MarkedHemisphereDiscs (0,k) :=
    ⟨((fun _ : Fin 1 ↦ u), w), scalar_product_class u k hu⟩
  let y : EquatorTorusDisc.MarkedHemisphereDiscs (0,k) :=
    ⟨((fun _ : Fin 1 ↦ v), z), scalar_product_class v k hv⟩
  have hxy : x.val.1.boundaryValue x.val.2 = y.val.1.boundaryValue y.val.2 := by
    funext i
    apply Circle.ext
    change OnePoint.affineChart (u w) = OnePoint.affineChart (v z)
    rw [heval]
  obtain ⟨f, hf, hm, hmap⟩ :=
    (EquatorTorusDisc.markedReparametrization_iff_boundaryValue_eq x y).2 hxy
  exact ⟨equatorAutomorphism f hf, fun a ha ↦ congrFun (hmap ha) 0, hm⟩

/-- Literal boundary evaluation is injective on the original marked
conformal quotient in every full graph-stage hemisphere class. -/
theorem graphStageClassEvaluation_injective (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s) :
    Function.Injective (DiscModuli.eval (J := potentialProductStructure (Dart E))
      (B := graphStageDiscClass s e he b k p₀) (k := 1) 0) := by
  intro x y hxy
  obtain ⟨x, rfl⟩ := Quotient.exists_rep x
  obtain ⟨y, rfl⟩ := Quotient.exists_rep y
  change x.map.val.eval (x.mark 0) = y.map.val.eval (y.mark 0) at hxy
  have hscalar : graphStageEquatorDisc s e he b x.map (x.mark 0) =
      graphStageEquatorDisc s e he b y.map (y.mark 0) := by
    have h := congrArg (fun p : edgeStage s ↦ OnePoint.homeomorphSphere.symm (p.val (e,b))) hxy
    change potentialSphereCoordinates (Dart E) (x.map.val (x.mark 0)) (e,b) =
      potentialSphereCoordinates (Dart E) (y.map.val (y.mark 0)) (e,b)
    simpa only [potentialSphereCoordinates_apply, Disc.eval] using h
  obtain ⟨f, hf, hm⟩ := scalar_marked_reparametrization
    (graphStageEquatorDisc s e he b x.map) (graphStageEquatorDisc s e he b y.map) k
    (graphStageMarked_scalar_class s e he b k p₀ x)
    (graphStageMarked_scalar_class s e he b k p₀ y) (x.mark 0) (y.mark 0) hscalar
  apply Quotient.sound
  refine ⟨f, ?_, ?_⟩
  · intro z hz
    have hx := graphStageDisc_reconstruct s e he b x.map (x.mark 0)
      (graphStageMarked_complement_constant s e he b k p₀ x)
    have hy := graphStageDisc_reconstruct s e he b y.map (y.mark 0)
      (graphStageMarked_complement_constant s e he b k p₀ y)
    change x.map.val z = y.map.val (f.toFun z)
    rw [hx hz, hy (f.mapsTo_closed hz), hxy]
    exact congrArg (TopPair.Hom.fst
      (graphStageEquatorFactor s e he b (y.map.val.eval (y.mark 0)))) (hf hz)
  · intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact hm

/-- The actual one-marked quotient in one full hemisphere class is
homeomorphic to the entire original graph stage by boundary evaluation. -/
def graphStageClassEvaluationHomeomorph (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ : edgeStage s) :
    DiscModuli (potentialProductStructure (Dart E)) 1
      (graphStageDiscClass s e he b k p₀) ≃ₜ edgeStage s where
  toFun := DiscModuli.eval 0
  invFun p := Quotient.mk _ (graphStageClassMarkedSection s e he b k p₀ p)
  left_inv u := graphStageClassEvaluation_injective s e he b k p₀
    (graphStageClassMarkedSection_eval s e he b k p₀ (DiscModuli.eval 0 u))
  right_inv p := graphStageClassMarkedSection_eval s e he b k p₀ p
  continuous_toFun := continuous_discModuli_eval (potentialProductStructure (Dart E))
    (graphStageDiscClass s e he b k p₀) 0
  continuous_invFun := (continuous_quotient_mk'
    (s := MarkedDisc.reparametrization (potentialProductStructure (Dart E)) 1
      (graphStageDiscClass s e he b k p₀))).comp
        (continuous_graphStageClassMarkedSection s e he b k p₀)

@[simp] theorem graphStageClassEvaluationHomeomorph_apply (s : Finset E) (e : E)
    (he : e ∉ s) (b k : Bool) (p₀ : edgeStage s)
    (u : DiscModuli (potentialProductStructure (Dart E)) 1
      (graphStageDiscClass s e he b k p₀)) :
    graphStageClassEvaluationHomeomorph s e he b k p₀ u = DiscModuli.eval 0 u := by
  simp only [graphStageClassEvaluationHomeomorph, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]

@[simp] theorem graphStageClassEvaluationHomeomorph_symm_apply (s : Finset E) (e : E)
    (he : e ∉ s) (b k : Bool) (p₀ p : edgeStage s) :
    (graphStageClassEvaluationHomeomorph s e he b k p₀).symm p =
      Quotient.mk _ (graphStageClassMarkedSection s e he b k p₀ p) := by
  simp only [graphStageClassEvaluationHomeomorph, Homeomorph.homeomorph_mk_coe_symm,
    Equiv.symm_mk, Equiv.coe_fn_mk]

/-- Each original classwise evaluation fibre consists of exactly one
marked conformal orbit, with the displayed physical section as witness. -/
@[instance_reducible] def graphStageClassFibreUnique (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ p : edgeStage s) :
    Unique (DiscEvaluationFiber (potentialProductStructure (Dart E))
      (graphStageDiscClass s e he b k p₀) p) where
  default := ⟨Quotient.mk _ (graphStageClassMarkedSection s e he b k p₀ p),
    graphStageClassMarkedSection_eval s e he b k p₀ p⟩
  uniq u := Subtype.ext (graphStageClassEvaluation_injective s e he b k p₀
    (u.property.trans (graphStageClassMarkedSection_eval s e he b k p₀ p).symm))

/-- The classwise count is an actual cardinality theorem. -/
theorem graphStageClassFibre_card (s : Finset E) (e : E) (he : e ∉ s)
    (b k : Bool) (p₀ p : edgeStage s) :
    Nat.card (DiscEvaluationFiber (potentialProductStructure (Dart E))
      (graphStageDiscClass s e he b k p₀) p) = 1 := by
  let := graphStageClassFibreUnique s e he b k p₀ p
  exact Nat.card_unique

end JainFirst.Floer.V4
