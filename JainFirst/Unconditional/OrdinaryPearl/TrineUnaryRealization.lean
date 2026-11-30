module

public import JainFirst.Unconditional.OrdinaryPearl.TrineUnitSurvival

/-!
# Realization of the ordinary trine unary family

`TrineUnaryConfiguration J d i z` is the whole space of actual unbroken unary configurations
from the output label `z` to the input label `i` for one ordinary projective Morse model `d`
and one target structure `J`: complete trajectories of the model field modulo time translation,
and the actual pearl strings `OrdinaryUnary.String` of every length and class. Each carries its
actual integral class and its expected dimension `z - i + μ - 1`.

`ordinaryUnaryRealization` identifies the counted family `OrdinaryUnary.ordinaryUnaryFamily J d`
class-preservingly with the expected-dimension-zero locus of this configuration space. The pure
part uses the literal translation quotient of complete trajectories (not only its level slice).

Regularity of that locus (that it consists of transversely cut out, isolated solutions) is not
asserted here; it is one of the open geometric inputs listed in the Gate 5 state file.
-/

public noncomputable section

open Function Set TauCeti
open JainFirst.Floer JainFirst.FloerCountData
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Unconditional.OrdinaryPearl

open JainFirst.PaperFaithful.Pearl JainFirst.PaperFaithful.Pearl2
open JainFirst.PaperFaithful.Pearl2.MorseCarriers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Λ" => IntegralTrineRelativeSecondHomology
local notation "Jₜ" => SmoothAlmostComplexStructure triangleModel TrineProduct

/-- The model function takes the value `k` at the critical point labelled `k`. -/
theorem cupInputFunction_cupInputPoint (d : ProjectiveDiffeomorph) (k : Fin 4) :
    cupInputFunction d (cupInputPoint d k) = ((k : ℕ) : ℝ) := by
  change Floer.V5.Morse3.rp3Function (d (trineShearCoordinates (trineShearCoordinates.symm
    (d.symm (Floer.V5.Morse3.coordinateLine k))))) = _
  rw [trineShearCoordinates.apply_symm_apply, d.apply_symm_apply, rp3_coordinateLine_value]

/-- All actual unbroken unary configurations from output label `z` to input label `i`. -/
abbrev TrineUnaryConfiguration (J : Jₜ) (d : ProjectiveDiffeomorph) (i z : Fin 4) :=
  Quotient (CompleteTrajectory.translationSetoid (cupInputField d) (cupInputPoint d z)
    (cupInputPoint d i)) ⊕ Σ n : ℕ, OrdinaryUnary.String J d i z n

namespace TrineUnaryConfiguration

variable {J : Jₜ} {d : ProjectiveDiffeomorph} {i z : Fin 4}

/-- The actual integral class. -/
@[expose] def relClass : TrineUnaryConfiguration J d i z → Λ :=
  Sum.elim (fun _ ↦ 0) (fun a ↦ a.2.relClass)

/-- The expected dimension in the ordinary cohomological grading. -/
@[expose] def expectedDimension (c : TrineUnaryConfiguration J d i z) : ℤ :=
  trinePearlDegree z - trinePearlDegree i + trineRelativeMaslov c.relClass - 1

end TrineUnaryConfiguration

/-- The pure part of the family is the literal translation quotient in expected dimension zero. -/
@[expose] def trinePureRealization (J : Jₜ) (d : ProjectiveDiffeomorph) (i z : Fin 4) :
    OrdinaryUnary.PureFibre d i z ≃
      {q : Quotient (CompleteTrajectory.translationSetoid (cupInputField d) (cupInputPoint d z)
          (cupInputPoint d i)) //
        TrineUnaryConfiguration.expectedDimension
          (Sum.inl q : TrineUnaryConfiguration J d i z) = 0} := by
  by_cases h : i.val + 1 = z.val
  · have hdim (q : Quotient (CompleteTrajectory.translationSetoid (cupInputField d)
        (cupInputPoint d z) (cupInputPoint d i))) :
        TrineUnaryConfiguration.expectedDimension
          (Sum.inl q : TrineUnaryConfiguration J d i z) = 0 := by
      change trinePearlDegree z - trinePearlDegree i + trineRelativeMaslov 0 - 1 = 0
      rw [map_zero]
      change ((z.val : ℕ) : ℤ) - ((i.val : ℕ) : ℤ) + 0 - 1 = 0
      omega
    have hdrop : cupInputFunction d (cupInputPoint d i) < cupInputFunction d (cupInputPoint d z) := by
      rw [cupInputFunction_cupInputPoint, cupInputFunction_cupInputPoint]
      exact_mod_cast (show i.val < z.val by omega)
    exact (Equiv.subtypeUnivEquiv (fun _ ↦ h)).trans
      (((CompleteTrajectory.translationQuotientEquivSlice (cupInputField_adapted d) _ _
        hdrop).symm).trans (Equiv.subtypeUnivEquiv hdim).symm)
  · let : IsEmpty (OrdinaryUnary.PureFibre d i z) := ⟨fun a ↦ h a.property⟩
    let : IsEmpty {q : Quotient (CompleteTrajectory.translationSetoid (cupInputField d)
        (cupInputPoint d z) (cupInputPoint d i)) //
        TrineUnaryConfiguration.expectedDimension
          (Sum.inl q : TrineUnaryConfiguration J d i z) = 0} := ⟨fun q ↦ by
      have hq := q.property
      change trinePearlDegree z - trinePearlDegree i + trineRelativeMaslov 0 - 1 = 0 at hq
      rw [map_zero] at hq
      change ((z.val : ℕ) : ℤ) - ((i.val : ℕ) : ℤ) + 0 - 1 = 0 at hq
      omega⟩
    exact Equiv.equivOfIsEmpty _ _

/-- The positive part is literally the string locus of expected dimension zero. -/
@[expose] def trinePositiveRealization (J : Jₜ) (d : ProjectiveDiffeomorph) (i z : Fin 4) :
    OrdinaryUnary.PositiveFibre J d i z ≃
      {a : Σ n : ℕ, OrdinaryUnary.String J d i z n //
        TrineUnaryConfiguration.expectedDimension
          (Sum.inr a : TrineUnaryConfiguration J d i z) = 0} where
  toFun a := ⟨⟨a.1, a.2.val⟩, by
    have h := a.2.property
    change trinePearlDegree z - trinePearlDegree i + trineRelativeMaslov a.2.val.relClass - 1 = 0
    change ((z.val : ℕ) : ℤ) + trineRelativeMaslov a.2.val.relClass = ((i.val : ℕ) : ℤ) + 1 at h
    change ((z.val : ℕ) : ℤ) - ((i.val : ℕ) : ℤ) + trineRelativeMaslov a.2.val.relClass - 1 = 0
    omega⟩
  invFun a := ⟨a.val.1, a.val.2, by
    have h := a.property
    change ((z.val : ℕ) : ℤ) - ((i.val : ℕ) : ℤ) + trineRelativeMaslov a.val.2.relClass - 1 = 0
      at h
    change ((z.val : ℕ) : ℤ) + trineRelativeMaslov a.val.2.relClass = ((i.val : ℕ) : ℤ) + 1
    omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Realization.** The counted ordinary unary family is the expected-dimension-zero locus of
the whole actual unary configuration space, class-preservingly. -/
@[expose] def ordinaryUnaryRealization (J : Jₜ) (d : ProjectiveDiffeomorph) (i z : Fin 4) :
    (OrdinaryUnary.ordinaryUnaryFamily J d).moduli i z ≃
      {c : TrineUnaryConfiguration J d i z // c.expectedDimension = 0} :=
  (Equiv.sumCongr (trinePureRealization J d i z) (trinePositiveRealization J d i z)).trans
    (Equiv.subtypeSum (p := fun c : TrineUnaryConfiguration J d i z ↦
      c.expectedDimension = 0)).symm

/-- The realization preserves the integral class. -/
theorem ordinaryUnaryRealization_relClass (J : Jₜ) (d : ProjectiveDiffeomorph) (i z : Fin 4)
    (u : (OrdinaryUnary.ordinaryUnaryFamily J d).moduli i z) :
    (ordinaryUnaryRealization J d i z u).val.relClass =
      (OrdinaryUnary.ordinaryUnaryFamily J d).relClass i z u := by
  cases u with
  | inl a =>
    change (Sum.elim (fun _ ↦ (0 : Λ)) (fun a ↦ a.2.relClass)
      ((Equiv.subtypeSum (p := fun c : TrineUnaryConfiguration J d i z ↦
        c.expectedDimension = 0)).symm (Sum.inl (trinePureRealization J d i z a))).val) = 0
    rfl
  | inr a => rfl

/-- The realization sends each counted string to the same actual string: the same marked disc
orbits and their evaluations, flow times, half-trajectories and labels. -/
theorem ordinaryUnaryRealization_inr (J : Jₜ) (d : ProjectiveDiffeomorph) (i z : Fin 4)
    (a : OrdinaryUnary.PositiveFibre J d i z) :
    ordinaryUnaryRealization J d i z (Sum.inr a) =
      ⟨Sum.inr ⟨a.1, a.2.val⟩, (trinePositiveRealization J d i z a).property⟩ :=
  rfl

end JainFirst.Unconditional.OrdinaryPearl
