module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumQuotient
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnaryFamily
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnaryFamily
import all JainFirst.PaperFaithful.Pearl2.TopUnaryCarrier

/-! The full expected-one positive string source equals the physical compact-chart interior. -/

public noncomputable section

open Function Set TauCeti
open JainFirst.Floer
open scoped BigOperators

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryStrings AdaptiveUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

abbrev MinimumStringFibre := Σ n : ℕ, {a : AdaptiveUnary.String 0 0 n // a.expectedDimension = 1}

private theorem markedEval_classTransport {B C : IntegralTrineRelativeSecondHomology} (h : B = C)
    (u : FirstUnaryCarrier.TwoMarkedDisc B) (k : Fin 2) :
    FirstUnaryCarrier.markedEval (h ▸ u) k = FirstUnaryCarrier.markedEval u k := by
  subst C
  rfl

private theorem markedOrbit_classTransport {B C : IntegralTrineRelativeSecondHomology} (h : B = C)
    (u : FirstUnaryCarrier.TwoMarkedDisc B) :
    HEq (Quotient.mk _ (h ▸ u) : DiscModuli (L := triangle) triangleProductStructure 2 C)
      (Quotient.mk _ u : DiscModuli (L := triangle) triangleProductStructure 2 B) := by
  subst C
  rfl

private def markedOrbitOfRaw {i : Fin 3} (a : Raw 0 0 i) : MarkedOrbit :=
  ⟨⟨trineDiagonalBasis i, Quotient.mk _ a.disc⟩, TopUnary.diagonal_ne_zero i⟩

private def stringOfRaw {i : Fin 3} (a : Raw 0 0 i) : AdaptiveUnary.String 0 0 0 where
  disc _ := markedOrbitOfRaw a
  duration := Fin.elim0
  attachment j := j.elim0
  output := a.output
  input := a.input

private def fromRaw {i : Fin 3} (a : Raw 0 0 i) : MinimumStringFibre :=
  ⟨0, stringOfRaw a, by
    rw [AdaptiveUnary.String.expectedDimension_eq, AdaptiveUnary.String.relClass, Fin.sum_univ_one]
    change (0 : ℤ) + trineRelativeMaslov (trineDiagonalBasis i) - 0 - 1 = 1
    rw [trineRelativeMaslov_diagonalBasis]
    norm_num⟩

private def toStrings (a : Σ i : Fin 3, Fibre i) : MinimumStringFibre :=
  Quotient.lift fromRaw (by
    intro x y h
    apply congrArg (Sigma.mk 0)
    apply Subtype.ext
    apply AdaptiveUnary.String.eq_of_discs_durations
    · funext j
      apply Subtype.ext
      exact Sigma.ext rfl (heq_of_eq (Quotient.sound (show x.disc.Reparametrized y.disc from h)))
    · rfl) a.2

private theorem toStrings_class (a : Σ i : Fin 3, Fibre i) :
    (toStrings a).2.val.relClass = trineDiagonalBasis a.1 := by
  obtain ⟨i, q⟩ := a
  refine Quotient.inductionOn q ?_
  intro x
  change (∑ _ : Fin 1, trineDiagonalBasis i) = trineDiagonalBasis i
  rw [Fin.sum_univ_one]

private theorem toStrings_injective : Injective toStrings := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hi : i = j := trineDiagonalBasis.injective ((toStrings_class ⟨i, a⟩).symm.trans
    ((congrArg (fun x : MinimumStringFibre ↦ x.2.val.relClass) h).trans (toStrings_class ⟨j, b⟩)))
  subst j
  apply congrArg (Sigma.mk i)
  revert h
  refine Quotient.inductionOn₂ a b ?_
  intro x y h
  have he := eq_of_heq (Sigma.ext_iff.mp h).2
  have hv := congrArg (fun u : {s : AdaptiveUnary.String 0 0 0 // s.expectedDimension = 1} ↦ (u.val.disc 0).val) he
  apply Quotient.sound
  change x.disc.Reparametrized y.disc
  exact Quotient.exact (eq_of_heq (Sigma.ext_iff.mp hv).2)

private theorem toStrings_surjective : Surjective toStrings := by
  rintro ⟨n, a, ha⟩
  have hd := a.expectedDimension_eq
  rw [ha] at hd
  change (1 : ℤ) = 0 + trineRelativeMaslov a.relClass - 0 - 1 at hd
  have hμ : trineRelativeMaslov a.relClass = 2 := by linarith only [hd]
  have hn := a.two_mul_length_le_maslov
  rw [hμ] at hn
  have hN : n = 0 := by omega
  subst n
  let d := a.disc 0
  have hclass : a.relClass = d.relClass := by rw [AdaptiveUnary.String.relClass, Fin.sum_univ_one]
  have hD : trineRelativeMaslov d.relClass = 2 := hclass ▸ hμ
  obtain ⟨i, hi⟩ := triangle_product_maslovTwo_support d.representative.map (d.representative.class_eq.symm ▸ hD)
  have he : d.relClass = trineDiagonalBasis i := d.representative.class_eq.symm.trans hi
  let m : FirstUnaryCarrier.TwoMarkedDisc (trineDiagonalBasis i) := he ▸ d.representative
  have hm (k : Fin 2) : FirstUnaryCarrier.markedEval m k = d.eval k :=
    (markedEval_classTransport he d.representative k).trans (d.representative_eval k)
  let x : Raw 0 0 i := ⟨m, (hm 0).symm ▸ a.output, (hm 1).symm ▸ a.input⟩
  refine ⟨⟨i, Quotient.mk _ x⟩, congrArg (Sigma.mk 0) (Subtype.ext ?_)⟩
  apply AdaptiveUnary.String.eq_of_discs_durations
  · funext j
    obtain rfl : j = 0 := Fin.eq_zero j
    apply Subtype.ext
    exact Sigma.ext he.symm ((markedOrbit_classTransport he d.representative).trans
      (heq_of_eq d.representative_quotient))
  · funext j
    exact j.elim0

/-- Every actual minimum-to-minimum expected-one positive string is the same
marked-disc orbit and two half-rays in the physical phase chart. -/
def minimumInteriorStringEquiv : (Σ i : Fin 3, Fibre i) ≃ MinimumStringFibre :=
  Equiv.ofBijective toStrings ⟨toStrings_injective, toStrings_surjective⟩

theorem minimumInteriorStringEquiv_class (a : Σ i : Fin 3, Fibre i) :
    (minimumInteriorStringEquiv a).2.val.relClass = trineDiagonalBasis a.1 :=
  toStrings_class a

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
