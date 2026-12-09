module

public import JainFirst.PaperFaithful.Pearl2.CliffordRoundLocal
public import JainFirst.Floer.V3.Cards.NormalizationCoordinates
import all JainFirst.PaperFaithful.Pearl2.CliffordRoundLocal
import all JainFirst.Floer.V4.Cards.PotentialTorusSupport
import all JainFirst.Floer.V3.Cards.NormalizationCoordinates
import all JainFirst.Floer.Disc

/-!
# The graph torus API for the full actual round hemisphere comparison

The full geometric proof now applies to every finite sphere product in
`CliffordRoundLocal`, including the actual local three-sphere block. This file
retains the graph's original integral hemisphere classes and actual coordinates.
The comparison changes only the equal relative-class index; it preserves both
actual evaluations and uses the same actual smooth disc quotient.

The coordinate condition is already constructed by
`V3.normalizationTorusCoordinates` and uniquely specifies the inverse of the
integrated native `torusBraneParam` embedding. No new atlas existence condition
or selected-standard-disc restriction occurs here.
-/

public noncomputable section

open CategoryTheory Function Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false

variable {E : Type} [Fintype E] {n : ℕ} (f : Fin n ≃ Dart E)
  (e : cliffordTorus (Dart E) ≃ₜ (Dart E → Circle)) (he : V3.TorusCoordinates e)

/-- AD08, adaptation. The canonical coordinates of the native embedding are exactly
any coordinates satisfying the integrated frozen coordinate equation. -/
theorem roundTorusCoordinates_eq :
    RoundLocal.roundTorusCoordinates (D := Dart E) = e :=
  V3.torusCoordinates_unique RoundLocal.roundTorusCoordinates_val he

/-- AD08, adaptation. The generic full integral round class is exactly the class
used by the graph's existing normalized hemisphere computation. -/
theorem roundHemisphereClass_eq (v : Fin n × Bool) :
    RoundLocal.roundHemisphereClass f v = torusHemisphereClass e he (f v.1, v.2) := by
  change TopPair.singularHomologyMap (potentialTorusRoundPair f) (ModuleCat.of ℤ ℤ) 2
    (hemisphereClass v) = _
  exact potentialTorusRoundPair_hemisphere f e he v

private def discModuliClassEquiv
    {B B' : DiscClass (cliffordTorus (Dart E))} (h : B = B') :
    DiscModuli (L := cliffordTorus (Dart E)) (potentialProductStructure (Dart E)) 2 B ≃
      DiscModuli (L := cliffordTorus (Dart E)) (potentialProductStructure (Dart E)) 2 B' := by
  subst B'
  exact Equiv.refl _

private theorem discModuliClassEquiv_eval
    {B B' : DiscClass (cliffordTorus (Dart E))} (h : B = B') (i : Fin 2)
    (u : DiscModuli (L := cliffordTorus (Dart E))
      (potentialProductStructure (Dart E)) 2 B) :
    DiscModuli.eval i (discModuliClassEquiv h u) = DiscModuli.eval i u := by
  subst B'
  rfl

/-- CE04, construction-existence; AD08, adaptation. The full actual graph-torus
round two-marked quotient in its existing full integral hemisphere class. -/
abbrev RoundTwiceMarkedModuli (v : Fin n × Bool) :=
  DiscModuli (L := cliffordTorus (Dart E)) (potentialProductStructure (Dart E)) 2
    (torusHemisphereClass e he (f v.1, v.2))

/-- AD08, adaptation. Full exhaustive equivalence with all actual complex hemisphere
orbits, preserving the graph's prescribed full integral relative class. -/
def roundTwiceMarkedComplexEquiv (v : Fin n × Bool) :
    RoundTwiceMarkedModuli f e he v ≃ ProductTwiceMarkedModuli v :=
  (discModuliClassEquiv (roundHemisphereClass_eq f e he v).symm).trans
    (RoundLocal.roundTwiceMarkedComplexEquiv f v)

/-- AD08, adaptation. The full round/complex equivalence preserves both actual
boundary evaluations in the existing actual graph circle coordinates. -/
theorem roundTwiceMarkedComplexEquiv_evaluation (v : Fin n × Bool)
    (u : RoundTwiceMarkedModuli f e he v) :
    (productTwiceMarkedEvaluationEquiv v (roundTwiceMarkedComplexEquiv f e he v u)).val =
      ((fun i ↦ e (DiscModuli.eval (J := potentialProductStructure (Dart E)) 0 u) (f i)),
        fun i ↦ e (DiscModuli.eval (J := potentialProductStructure (Dart E)) 1 u) (f i)) := by
  change (productTwiceMarkedEvaluationEquiv v
    (RoundLocal.roundTwiceMarkedComplexEquiv f v
      (discModuliClassEquiv (roundHemisphereClass_eq f e he v).symm u))).val = _
  simpa only [roundTorusCoordinates_eq e he, discModuliClassEquiv_eval] using
    RoundLocal.roundTwiceMarkedComplexEquiv_evaluation f v
      (discModuliClassEquiv (roundHemisphereClass_eq f e he v).symm u)

/-- CE04, construction-existence; AD08, adaptation. Actual full graph round orbits
incident with the specified actual circle-parameter Morse cells. -/
abbrev RoundHemisphereIncidence (maximum minimum : Circle) (v : Fin n × Bool)
    (S T : Finset (Fin n)) :=
  {u : RoundTwiceMarkedModuli f e he v //
    CliffordInputCell maximum S
      (fun i ↦ e (DiscModuli.eval (J := potentialProductStructure (Dart E)) 0 u) (f i)) ∧
    CliffordOutputCell minimum T
      (fun i ↦ e (DiscModuli.eval (J := potentialProductStructure (Dart E)) 1 u) (f i))}

private theorem roundIncidence_predicate_iff (maximum minimum : Circle)
    (v : Fin n × Bool) (S T : Finset (Fin n)) (u : RoundTwiceMarkedModuli f e he v) :
    (CliffordInputCell maximum S
        (fun i ↦ e (DiscModuli.eval (J := potentialProductStructure (Dart E)) 0 u) (f i)) ∧
      CliffordOutputCell minimum T
        (fun i ↦ e (DiscModuli.eval (J := potentialProductStructure (Dart E)) 1 u) (f i))) ↔
      (CliffordInputCell maximum S (productTwiceMarkedEvaluationEquiv v
          (roundTwiceMarkedComplexEquiv f e he v u)).val.1 ∧
        CliffordOutputCell minimum T (productTwiceMarkedEvaluationEquiv v
          (roundTwiceMarkedComplexEquiv f e he v u)).val.2) := by
  have h := roundTwiceMarkedComplexEquiv_evaluation f e he v u
  rw [congrArg Prod.fst h, congrArg Prod.snd h]

/-- AD08, adaptation. The complete actual round incidence fibre is exactly the
computed complex-coordinate fibre, preserving both actual evaluations. -/
def roundHemisphereIncidenceEquiv (maximum minimum : Circle) (v : Fin n × Bool)
    (S T : Finset (Fin n)) :
    RoundHemisphereIncidence f e he maximum minimum v S T ≃
      CliffordHemisphereIncidence maximum minimum v S T where
  toFun u := ⟨roundTwiceMarkedComplexEquiv f e he v u.val,
    (roundIncidence_predicate_iff f e he maximum minimum v S T u.val).mp u.property⟩
  invFun u := ⟨(roundTwiceMarkedComplexEquiv f e he v).symm u.val,
    (roundIncidence_predicate_iff f e he maximum minimum v S T _).mpr
      (by simpa only [(roundTwiceMarkedComplexEquiv f e he v).apply_symm_apply]
        using u.property)⟩
  left_inv u := Subtype.ext ((roundTwiceMarkedComplexEquiv f e he v).symm_apply_apply u.val)
  right_inv u := Subtype.ext ((roundTwiceMarkedComplexEquiv f e he v).apply_symm_apply u.val)

/-- AD08, adaptation. The full actual round incidence count is one precisely on
removal of the active Morse coordinate and zero otherwise. -/
theorem roundHemisphereIncidence_card (maximum minimum : Circle) (hne : maximum ≠ minimum)
    (v : Fin n × Bool) (S T : Finset (Fin n)) (hdim : T.card + 1 = S.card) :
    Nat.card (RoundHemisphereIncidence f e he maximum minimum v S T) =
      if v.1 ∈ S ∧ T = S.erase v.1 then 1 else 0 := by
  rw [Nat.card_congr (roundHemisphereIncidenceEquiv f e he maximum minimum v S T)]
  exact cliffordHemisphereIncidence_card maximum minimum hne v S T hdim

/-- AD08, adaptation. The actual full rigid round incidence fibre is finite by its
exhaustive geometric equivalence, without a native analytic premise. -/
theorem roundHemisphereIncidence_finite (maximum minimum : Circle) (hne : maximum ≠ minimum)
    (v : Fin n × Bool) (S T : Finset (Fin n)) (hdim : T.card + 1 = S.card) :
    Finite (RoundHemisphereIncidence f e he maximum minimum v S T) := by
  let := cliffordHemisphereIncidence_finite maximum minimum hne v S T hdim
  exact Finite.of_injective (roundHemisphereIncidenceEquiv f e he maximum minimum v S T)
    (roundHemisphereIncidenceEquiv f e he maximum minimum v S T).injective

end JainFirst.PaperFaithful.Pearl2
