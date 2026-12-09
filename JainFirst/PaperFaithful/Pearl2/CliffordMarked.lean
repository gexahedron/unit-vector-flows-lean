module

public import JainFirst.EquatorTorusModuli
import all JainFirst.EquatorTorusModuli
import all JainFirst.EquatorTorusDisc
import all JainFirst.EquatorDiscClassification

/-!
# Two marked points on the actual one-circle hemisphere discs

The quotient below uses the actual holomorphic discs already classified in
`EquatorTorusDisc`, with two distinct boundary marks. Its equivalence relation is
proved to be precisely holomorphic reparametrization. Boundary evaluation identifies
the quotient with the ordered distinct pairs of equator points. Consequently there
is exactly one disc in each hemisphere class through any prescribed ordered pair.

This proves the explicit Maslov-two incidence calculation for one Clifford factor.
It does not identify an arbitrary native pearl fibre with this disc fibre, or assert
the split product theorem for an arbitrary native pearl differential.
-/

public noncomputable section

open Metric Set TauCeti
open JainFirst.EquatorTorusDisc

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- AD08, adaptation. A hemisphere disc is injective on its boundary in its active
coordinate. This follows from its actual Blaschke normal form. -/
theorem hemisphereBoundary_injective {n : ℕ} (u : EquatorTorusDisc n)
    (v : Fin n × Bool) (hu : u.relClass = hemisphereClass v) :
    Function.Injective (fun w : Circle ↦ u.boundaryValue w v.1) := by
  obtain ⟨⟨c, a, hmap⟩, _⟩ := u.exists_coordinate_normalForm v hu
  obtain ⟨g, _, _, hleft, _⟩ := isEquatorDiskAutomorphism_blaschkeFactor a
  intro w z he
  have hw := sphere_subset_closedBall w.property
  have hz := sphere_subset_closedBall z.property
  have hw' := congrFun (u.inclusion_boundaryValue w) v.1
  have hz' := congrFun (u.inclusion_boundaryValue z) v.1
  change (((u.boundaryValue w v.1 : Circle) : ℂ) : OnePoint ℂ) = u v.1 w at hw'
  change (((u.boundaryValue z v.1 : Circle) : ℂ) : OnePoint ℂ) = u v.1 z at hz'
  have hval : u v.1 w = u v.1 z :=
    hw'.symm.trans ((congrArg (fun t : Circle ↦ ((t : ℂ) : OnePoint ℂ)) he).trans hz')
  rw [hmap hw, hmap hz] at hval
  have hc := congrArg (hemisphereChart v.2) hval
  simp only [Function.comp_apply, EquatorDisc.standard_apply,
    hemisphereChart_apply_symm] at hc
  have hf : blaschkeFactor (a : ℂ) (w : ℂ) = blaschkeFactor (a : ℂ) (z : ℂ) :=
    mul_left_cancel₀ (Circle.coe_ne_zero c) hc
  apply Circle.ext
  exact (hleft hw).symm.trans ((congrArg g hf).trans (hleft hz))

/-- CE04, construction-existence; AD08, adaptation. Actual one-circle hemisphere discs with two
distinct boundary marks, retaining their integral relative class. -/
abbrev TwiceMarkedHemisphereDiscs (b : Bool) :=
  {x : EquatorTorusDisc 1 × (Circle × Circle) //
    x.1.relClass = hemisphereClass ((0 : Fin 1), b) ∧ x.2.1 ≠ x.2.2}

/-- AD08, adaptation. Ordered distinct values of the two boundary evaluations. -/
abbrev DistinctCirclePairs := {p : Circle × Circle // p.1 ≠ p.2}

/-- AD08, adaptation. Evaluate the actual two marked disc at both boundary marks. -/
@[expose] def twiceMarkedEvaluation {b : Bool} (x : TwiceMarkedHemisphereDiscs b) :
    DistinctCirclePairs :=
  ⟨(x.val.1.boundaryValue x.val.2.1 0, x.val.1.boundaryValue x.val.2.2 0),
    fun h ↦ x.property.2 (hemisphereBoundary_injective x.val.1 (0, b) x.property.1 h)⟩

/-- AD08, adaptation. Reparametrize both marked points together by an actual
boundary-preserving holomorphic disc automorphism. -/
def TwiceMarkedReparametrization {b : Bool} (x y : TwiceMarkedHemisphereDiscs b) : Prop :=
  ∃ f : ℂ → ℂ, IsEquatorDiskAutomorphism f ∧
    f (x.val.2.1 : ℂ) = (y.val.2.1 : ℂ) ∧
    f (x.val.2.2 : ℂ) = (y.val.2.2 : ℂ) ∧
    EqOn x.val.1.map (y.val.1.map ∘ f) (closedBall 0 1)

private theorem evaluation_eq_of_reparametrization {b : Bool}
    (x y : TwiceMarkedHemisphereDiscs b)
    (h : TwiceMarkedReparametrization x y) :
    twiceMarkedEvaluation x = twiceMarkedEvaluation y := by
  obtain ⟨f, _, h₀, h₁, hmap⟩ := h
  apply Subtype.ext
  apply Prod.ext
  · have h := hmap (sphere_subset_closedBall x.val.2.1.property)
    change x.val.1.map x.val.2.1 = y.val.1.map (f x.val.2.1) at h
    rw [h₀, ← inclusion_boundaryValue, ← inclusion_boundaryValue] at h
    have he : x.val.1.boundaryValue x.val.2.1 = y.val.1.boundaryValue y.val.2.1 := by
      apply (equatorTorusHomeomorph 1).injective
      exact Subtype.ext (by simpa only [coe_equatorTorusHomeomorph_apply] using h)
    exact congrFun he 0
  · have h := hmap (sphere_subset_closedBall x.val.2.2.property)
    change x.val.1.map x.val.2.2 = y.val.1.map (f x.val.2.2) at h
    rw [h₁, ← inclusion_boundaryValue, ← inclusion_boundaryValue] at h
    have he : x.val.1.boundaryValue x.val.2.2 = y.val.1.boundaryValue y.val.2.2 := by
      apply (equatorTorusHomeomorph 1).injective
      exact Subtype.ext (by simpa only [coe_equatorTorusHomeomorph_apply] using h)
    exact congrFun he 0

/-- AD08, adaptation. Equality of the two actual evaluations is equivalent to a
holomorphic reparametrization matching both marks. No cobordism is used. -/
theorem twiceMarkedReparametrization_iff_evaluation_eq {b : Bool}
    (x y : TwiceMarkedHemisphereDiscs b) :
    TwiceMarkedReparametrization x y ↔ twiceMarkedEvaluation x = twiceMarkedEvaluation y := by
  refine ⟨evaluation_eq_of_reparametrization x y, fun h ↦ ?_⟩
  have hpair := congrArg Subtype.val h
  have h₀ : x.val.1.boundaryValue x.val.2.1 = y.val.1.boundaryValue y.val.2.1 := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact congrArg Prod.fst hpair
  let x₀ : MarkedHemisphereDiscs ((0 : Fin 1), b) :=
    ⟨(x.val.1, x.val.2.1), x.property.1⟩
  let y₀ : MarkedHemisphereDiscs ((0 : Fin 1), b) :=
    ⟨(y.val.1, y.val.2.1), y.property.1⟩
  obtain ⟨f, hf, hmark, hmap⟩ :=
    (markedReparametrization_iff_boundaryValue_eq x₀ y₀).2 h₀
  refine ⟨f, hf, hmark, ?_, hmap⟩
  let w : Circle := ⟨f (x.val.2.2 : ℂ), hf.mapsTo_sphere x.val.2.2.property⟩
  have hval := hmap (sphere_subset_closedBall x.val.2.2.property)
  change x.val.1.map x.val.2.2 = y.val.1.map (w : ℂ) at hval
  rw [← inclusion_boundaryValue, ← inclusion_boundaryValue] at hval
  have he : x.val.1.boundaryValue x.val.2.2 = y.val.1.boundaryValue w := by
    apply (equatorTorusHomeomorph 1).injective
    exact Subtype.ext (by simpa only [coe_equatorTorusHomeomorph_apply] using hval)
  have hw : w = y.val.2.2 := hemisphereBoundary_injective y.val.1 (0, b) y.property.1
    ((congrFun he 0).symm.trans (congrArg Prod.snd hpair))
  exact congrArg (fun z : Circle ↦ (z : ℂ)) hw

/-- AD08, adaptation. The two-marked orbit relation, identified with actual
holomorphic reparametrization by the preceding theorem. -/
@[expose] def twiceMarkedHemisphereSetoid (b : Bool) :
    Setoid (TwiceMarkedHemisphereDiscs b) := Setoid.ker twiceMarkedEvaluation

/-- CE04, construction-existence; AD08, adaptation. The actual two-marked hemisphere quotient. -/
@[expose] def TwiceMarkedHemisphereModuli (b : Bool) :=
  Quotient (twiceMarkedHemisphereSetoid b)

/-- AD08, adaptation. The orbit of a parametrized disc with both marks. -/
@[expose] def TwiceMarkedHemisphereModuli.mk {b : Bool}
    (x : TwiceMarkedHemisphereDiscs b) : TwiceMarkedHemisphereModuli b :=
  Quotient.mk (twiceMarkedHemisphereSetoid b) x

/-- AD08, adaptation. Quotient equality is exactly an automorphism of the actual disc
matching both marks, so the quotient does not identify distinct geometric solutions. -/
theorem TwiceMarkedHemisphereModuli.mk_eq_mk_iff {b : Bool}
    (x y : TwiceMarkedHemisphereDiscs b) :
    TwiceMarkedHemisphereModuli.mk x = TwiceMarkedHemisphereModuli.mk y ↔
      TwiceMarkedReparametrization x y :=
  ⟨fun h ↦ (twiceMarkedReparametrization_iff_evaluation_eq x y).2 (Quotient.exact h),
    fun h ↦ Quotient.sound ((twiceMarkedReparametrization_iff_evaluation_eq x y).1 h)⟩

private def standardTwiceMarked (b : Bool) (p : DistinctCirclePairs) :
    TwiceMarkedHemisphereDiscs b := by
  let w : Circle := if b then (p.val.1⁻¹ * p.val.2)⁻¹ else p.val.1⁻¹ * p.val.2
  refine ⟨(standardThrough (0, b) (fun _ ↦ p.val.1), (1, w)),
    relClass_standardThrough (0, b) _, ?_⟩
  intro he
  change (1 : Circle) = w at he
  apply p.property
  have hw : (standardThrough ((0 : Fin 1), b) (fun _ ↦ p.val.1)).boundaryValue w 0 =
      p.val.2 := by
    rw [boundaryValue_standardThrough_apply]
    cases b <;> simp [w]
  rw [← he, boundaryValue_standardThrough] at hw
  exact hw

private theorem evaluation_standardTwiceMarked (b : Bool) (p : DistinctCirclePairs) :
    twiceMarkedEvaluation (standardTwiceMarked b p) = p := by
  apply Subtype.ext
  apply Prod.ext
  · dsimp only [twiceMarkedEvaluation, standardTwiceMarked]
    exact congrFun (boundaryValue_standardThrough (0, b) (fun _ : Fin 1 ↦ p.val.1)) 0
  · dsimp only [twiceMarkedEvaluation, standardTwiceMarked]
    change (standardThrough ((0 : Fin 1), b) (fun _ ↦ p.val.1)).boundaryValue
      (if b then (p.val.1⁻¹ * p.val.2)⁻¹ else p.val.1⁻¹ * p.val.2) 0 = _
    rw [boundaryValue_standardThrough_apply]
    cases b <;> simp

/-- AD08, adaptation. Boundary evaluation is an exhaustive equivalence from the actual
two-marked hemisphere quotient to ordered distinct equator points. -/
def twiceMarkedHemisphereEvaluationEquiv (b : Bool) :
    TwiceMarkedHemisphereModuli b ≃ DistinctCirclePairs where
  toFun := Quotient.lift twiceMarkedEvaluation (fun _ _ h ↦ h)
  invFun p := TwiceMarkedHemisphereModuli.mk (standardTwiceMarked b p)
  left_inv := Quotient.ind fun _x ↦ Quotient.sound (evaluation_standardTwiceMarked b _)
  right_inv := evaluation_standardTwiceMarked b

/-- AD08, adaptation. The exhaustive evaluation equivalence evaluates representatives
at their actual two boundary marks. -/
@[simp] theorem twiceMarkedHemisphereEvaluationEquiv_mk {b : Bool}
    (x : TwiceMarkedHemisphereDiscs b) :
    twiceMarkedHemisphereEvaluationEquiv b (TwiceMarkedHemisphereModuli.mk x) =
      twiceMarkedEvaluation x := by
  unfold twiceMarkedHemisphereEvaluationEquiv
  rfl

/-- AD08, adaptation. Each hemisphere has exactly one unparametrized holomorphic disc
with the prescribed ordered pair of distinct boundary values. -/
def twiceMarkedHemisphereFibreEquiv (b : Bool) (p : DistinctCirclePairs) :
    {u : TwiceMarkedHemisphereModuli b // twiceMarkedHemisphereEvaluationEquiv b u = p} ≃
      PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := ⟨(twiceMarkedHemisphereEvaluationEquiv b).symm p,
    (twiceMarkedHemisphereEvaluationEquiv b).apply_symm_apply p⟩
  left_inv u := Subtype.ext ((twiceMarkedHemisphereEvaluationEquiv b).injective
    (by simpa using u.property.symm))
  right_inv _ := rfl

/-- AD08, adaptation. The actual two-marked hemisphere incidence is one as an integer
cardinality, before reducing the count modulo two or choosing any character. -/
theorem twiceMarkedHemisphereFibre_card (b : Bool) (p : DistinctCirclePairs) :
    Nat.card {u : TwiceMarkedHemisphereModuli b //
      twiceMarkedHemisphereEvaluationEquiv b u = p} = 1 := by
  rw [Nat.card_congr (twiceMarkedHemisphereFibreEquiv b p)]
  simp

end JainFirst.PaperFaithful.Pearl2
