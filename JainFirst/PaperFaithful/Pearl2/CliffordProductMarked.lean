module

public import JainFirst.PaperFaithful.Pearl2.CliffordMarked
import all JainFirst.EquatorTorusModuli
import all JainFirst.EquatorTorusDisc

/-!
# The complete two-marked evaluation relation in a product hemisphere class

In a hemisphere class the complementary coordinates of an actual product-complex
disc are constant. Two marked evaluations can therefore differ only in the active
coordinate. Conversely every such ordered pair is attained by exactly one geometric
disc orbit. This is an exhaustive equivalence of actual holomorphic-disc quotients,
before reduction modulo two, incidence with Morse cells, or twisting by a character.
-/

public noncomputable section

open Metric Set TauCeti
open JainFirst.EquatorTorusDisc

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {n : ℕ}

/-- AD08, adaptation. The two actual boundary evaluations of a hemisphere disc agree
in each complementary coordinate. -/
theorem hemisphereBoundary_complement_eq (u : EquatorTorusDisc n) (v : Fin n × Bool)
    (hu : u.relClass = hemisphereClass v) (j : Fin n) (hj : j ≠ v.1) (w z : Circle) :
    u.boundaryValue w j = u.boundaryValue z j := by
  obtain ⟨_, hc⟩ := u.exists_coordinate_normalForm v hu
  obtain ⟨c, hconst⟩ := hc j hj
  have hw := sphere_subset_closedBall w.property
  have hz := sphere_subset_closedBall z.property
  have hw' := congrFun (u.inclusion_boundaryValue w) j
  have hz' := congrFun (u.inclusion_boundaryValue z) j
  change (((u.boundaryValue w j : Circle) : ℂ) : OnePoint ℂ) = u j w at hw'
  change (((u.boundaryValue z j : Circle) : ℂ) : OnePoint ℂ) = u j z at hz'
  have he : u j w = u j z := (hconst hw).trans (hconst hz).symm
  exact Circle.ext (OnePoint.coe_injective (hw'.trans (he.trans hz'.symm)))

/-- AD08, adaptation. Exactly the possible ordered pairs of distinct evaluations in
one fixed product hemisphere class. -/
abbrev HemisphereEvaluationPairs (v : Fin n × Bool) :=
  {p : (Fin n → Circle) × (Fin n → Circle) //
    (∀ j, j ≠ v.1 → p.1 j = p.2 j) ∧ p.1 v.1 ≠ p.2 v.1}

/-- CE04, construction-existence; AD08, adaptation. Actual product hemisphere discs with two
distinct boundary marks, retaining the actual integral hemisphere class. -/
abbrev ProductTwiceMarkedDiscs (v : Fin n × Bool) :=
  {x : EquatorTorusDisc n × (Circle × Circle) //
    x.1.relClass = hemisphereClass v ∧ x.2.1 ≠ x.2.2}

/-- AD08, adaptation. Evaluate both marked points of the actual product hemisphere
disc, including the equality constraints in the complementary coordinates. -/
@[expose] def productTwiceMarkedEvaluation {v : Fin n × Bool}
    (x : ProductTwiceMarkedDiscs v) : HemisphereEvaluationPairs v :=
  ⟨(x.val.1.boundaryValue x.val.2.1, x.val.1.boundaryValue x.val.2.2),
    (fun j hj ↦ hemisphereBoundary_complement_eq x.val.1 v x.property.1 j hj _ _),
    fun h ↦ x.property.2 (hemisphereBoundary_injective x.val.1 v x.property.1 h)⟩

/-- AD08, adaptation. The actual holomorphic automorphism relation on a product disc
with its two marks. Both marks, and the full ambient map, are matched simultaneously. -/
def ProductTwiceMarkedReparametrization {v : Fin n × Bool}
    (x y : ProductTwiceMarkedDiscs v) : Prop :=
  ∃ f : ℂ → ℂ, IsEquatorDiskAutomorphism f ∧
    f (x.val.2.1 : ℂ) = (y.val.2.1 : ℂ) ∧
    f (x.val.2.2 : ℂ) = (y.val.2.2 : ℂ) ∧
    EqOn x.val.1.map (y.val.1.map ∘ f) (closedBall 0 1)

private theorem product_evaluation_eq_of_reparametrization {v : Fin n × Bool}
    (x y : ProductTwiceMarkedDiscs v) (h : ProductTwiceMarkedReparametrization x y) :
    productTwiceMarkedEvaluation x = productTwiceMarkedEvaluation y := by
  obtain ⟨f, _, h₀, h₁, hmap⟩ := h
  apply Subtype.ext
  apply Prod.ext
  · change x.val.1.boundaryValue x.val.2.1 = y.val.1.boundaryValue y.val.2.1
    have h := hmap (sphere_subset_closedBall x.val.2.1.property)
    change x.val.1.map x.val.2.1 = y.val.1.map (f x.val.2.1) at h
    rw [h₀, ← inclusion_boundaryValue, ← inclusion_boundaryValue] at h
    apply (equatorTorusHomeomorph n).injective
    exact Subtype.ext (by simpa only [coe_equatorTorusHomeomorph_apply] using h)
  · change x.val.1.boundaryValue x.val.2.2 = y.val.1.boundaryValue y.val.2.2
    have h := hmap (sphere_subset_closedBall x.val.2.2.property)
    change x.val.1.map x.val.2.2 = y.val.1.map (f x.val.2.2) at h
    rw [h₁, ← inclusion_boundaryValue, ← inclusion_boundaryValue] at h
    apply (equatorTorusHomeomorph n).injective
    exact Subtype.ext (by simpa only [coe_equatorTorusHomeomorph_apply] using h)

/-- AD08, adaptation. The full pair of evaluations determines the actual two-marked
disc up to an automorphism matching both marks. This is stronger than count parity. -/
theorem productTwiceMarkedReparametrization_iff_evaluation_eq {v : Fin n × Bool}
    (x y : ProductTwiceMarkedDiscs v) :
    ProductTwiceMarkedReparametrization x y ↔
      productTwiceMarkedEvaluation x = productTwiceMarkedEvaluation y := by
  refine ⟨product_evaluation_eq_of_reparametrization x y, fun h ↦ ?_⟩
  have hpair := congrArg Subtype.val h
  let x₀ : MarkedHemisphereDiscs v := ⟨(x.val.1, x.val.2.1), x.property.1⟩
  let y₀ : MarkedHemisphereDiscs v := ⟨(y.val.1, y.val.2.1), y.property.1⟩
  obtain ⟨f, hf, hmark, hmap⟩ :=
    (markedReparametrization_iff_boundaryValue_eq x₀ y₀).2 (congrArg Prod.fst hpair)
  refine ⟨f, hf, hmark, ?_, hmap⟩
  let w : Circle := ⟨f (x.val.2.2 : ℂ), hf.mapsTo_sphere x.val.2.2.property⟩
  have hval := hmap (sphere_subset_closedBall x.val.2.2.property)
  change x.val.1.map x.val.2.2 = y.val.1.map (w : ℂ) at hval
  rw [← inclusion_boundaryValue, ← inclusion_boundaryValue] at hval
  have he : x.val.1.boundaryValue x.val.2.2 = y.val.1.boundaryValue w := by
    apply (equatorTorusHomeomorph n).injective
    exact Subtype.ext (by simpa only [coe_equatorTorusHomeomorph_apply] using hval)
  have hw : w = y.val.2.2 := hemisphereBoundary_injective y.val.1 v y.property.1
    ((congrFun he v.1).symm.trans (congrFun (congrArg Prod.snd hpair) v.1))
  exact congrArg (fun z : Circle ↦ (z : ℂ)) hw

/-- AD08, adaptation. The kernel setoid is exactly geometric reparametrization,
as proved by `productTwiceMarkedReparametrization_iff_evaluation_eq`. -/
@[expose] def productTwiceMarkedSetoid (v : Fin n × Bool) :
    Setoid (ProductTwiceMarkedDiscs v) := Setoid.ker productTwiceMarkedEvaluation

/-- CE04, construction-existence; AD08, adaptation. The quotient of actual product hemisphere maps
and two marks by their holomorphic reparametrizations. -/
@[expose] def ProductTwiceMarkedModuli (v : Fin n × Bool) :=
  Quotient (productTwiceMarkedSetoid v)

/-- AD08, adaptation. The actual orbit of a parametrized product disc with both marks. -/
@[expose] def ProductTwiceMarkedModuli.mk {v : Fin n × Bool}
    (x : ProductTwiceMarkedDiscs v) : ProductTwiceMarkedModuli v :=
  Quotient.mk (productTwiceMarkedSetoid v) x

/-- AD08, adaptation. Equality in the quotient is precisely a holomorphic disc
automorphism matching both boundary marks and the whole map. -/
theorem ProductTwiceMarkedModuli.mk_eq_mk_iff {v : Fin n × Bool}
    (x y : ProductTwiceMarkedDiscs v) :
    ProductTwiceMarkedModuli.mk x = ProductTwiceMarkedModuli.mk y ↔
      ProductTwiceMarkedReparametrization x y :=
  ⟨fun h ↦ (productTwiceMarkedReparametrization_iff_evaluation_eq x y).2 (Quotient.exact h),
    fun h ↦ Quotient.sound ((productTwiceMarkedReparametrization_iff_evaluation_eq x y).1 h)⟩

private def productStandardTwiceMarked (v : Fin n × Bool) (p : HemisphereEvaluationPairs v) :
    ProductTwiceMarkedDiscs v := by
  let w : Circle := if v.2 then ((p.val.1 v.1)⁻¹ * p.val.2 v.1)⁻¹
    else (p.val.1 v.1)⁻¹ * p.val.2 v.1
  refine ⟨(standardThrough v p.val.1, (1, w)), relClass_standardThrough v _, ?_⟩
  intro he
  change (1 : Circle) = w at he
  apply p.property.2
  have hw : (standardThrough v p.val.1).boundaryValue w v.1 = p.val.2 v.1 := by
    rw [boundaryValue_standardThrough_apply]
    cases hb : v.2 <;> simp [w, hb]
  rw [← he, boundaryValue_standardThrough] at hw
  exact hw

private theorem evaluation_productStandardTwiceMarked (v : Fin n × Bool)
    (p : HemisphereEvaluationPairs v) :
    productTwiceMarkedEvaluation (productStandardTwiceMarked v p) = p := by
  apply Subtype.ext
  apply Prod.ext
  · dsimp only [productTwiceMarkedEvaluation, productStandardTwiceMarked]
    exact boundaryValue_standardThrough v p.val.1
  · dsimp only [productTwiceMarkedEvaluation, productStandardTwiceMarked]
    funext j
    rw [boundaryValue_standardThrough_apply]
    by_cases hj : j = v.1
    · subst j
      cases v.2 <;> simp
    · simp only [hj, ite_false]
      exact p.property.1 j hj

/-- AD08, adaptation. An exhaustive evaluation equivalence for the actual two-marked
product hemisphere quotient. The full compatible-pair relation is included. -/
def productTwiceMarkedEvaluationEquiv (v : Fin n × Bool) :
    ProductTwiceMarkedModuli v ≃ HemisphereEvaluationPairs v where
  toFun := Quotient.lift productTwiceMarkedEvaluation (fun _ _ h ↦ h)
  invFun p := ProductTwiceMarkedModuli.mk (productStandardTwiceMarked v p)
  left_inv := Quotient.ind fun _x ↦ Quotient.sound (evaluation_productStandardTwiceMarked v _)
  right_inv := evaluation_productStandardTwiceMarked v

/-- AD08, adaptation. The quotient evaluation uses the actual two boundary values. -/
@[simp] theorem productTwiceMarkedEvaluationEquiv_mk {v : Fin n × Bool}
    (x : ProductTwiceMarkedDiscs v) :
    productTwiceMarkedEvaluationEquiv v (ProductTwiceMarkedModuli.mk x) =
      productTwiceMarkedEvaluation x := by
  unfold productTwiceMarkedEvaluationEquiv
  rfl

/-- AD08, adaptation. Exactly one actual two-marked orbit lies over every compatible
pair, with its fixed integral hemisphere class. -/
def productTwiceMarkedFibreEquiv (v : Fin n × Bool) (p : HemisphereEvaluationPairs v) :
    {u : ProductTwiceMarkedModuli v // productTwiceMarkedEvaluationEquiv v u = p} ≃
      PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := ⟨(productTwiceMarkedEvaluationEquiv v).symm p,
    (productTwiceMarkedEvaluationEquiv v).apply_symm_apply p⟩
  left_inv u := Subtype.ext ((productTwiceMarkedEvaluationEquiv v).injective
    (by simpa using u.property.symm))
  right_inv _ := rfl

/-- AD08, adaptation. The actual product hemisphere incidence has integer count one,
prior to parity reduction and relative-character specialization. -/
theorem productTwiceMarkedFibre_card (v : Fin n × Bool) (p : HemisphereEvaluationPairs v) :
    Nat.card {u : ProductTwiceMarkedModuli v // productTwiceMarkedEvaluationEquiv v u = p} = 1 := by
  rw [Nat.card_congr (productTwiceMarkedFibreEquiv v p)]
  simp

end JainFirst.PaperFaithful.Pearl2
