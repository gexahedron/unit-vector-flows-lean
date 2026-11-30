module

public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryUnaryFamily
public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryFirstUnaryCarrier
import all JainFirst.PaperFaithful.Pearl2.TrineOrdinaryUnaryFamily
import all JainFirst.PaperFaithful.Pearl2.TrineOrdinaryFirstUnaryCarrier

/-! Exhaustion of the ordinary first unary slot by its one-disc
carrier, with both actual outer rays and each integral class retained. -/

public noncomputable section

open Filter Function Set TauCeti
open JainFirst.Floer
open scoped BigOperators

namespace JainFirst.PaperFaithful.Pearl2.OrdinaryUnary

open MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Λ" => IntegralTrineRelativeSecondHomology

variable {J : SmoothAlmostComplexStructure triangleModel TrineProduct} (d : ProjectiveDiffeomorph)
  {B : Λ}

/-- The class of an actual ordinary first-slot solution before weighting. -/
abbrev FirstClassFibre (J : SmoothAlmostComplexStructure triangleModel TrineProduct)
    (d : ProjectiveDiffeomorph) (B : Λ) :=
  {u : (ordinaryUnaryFamily J d).moduli 1 0 // (ordinaryUnaryFamily J d).relClass 1 0 u = B}

abbrev FirstRaw (J : SmoothAlmostComplexStructure triangleModel TrineProduct)
    (d : ProjectiveDiffeomorph) (B : Λ) :=
  OrdinaryFirst.Raw J (cupInputField d) (cupInputPoint d 0) (cupInputPoint d 1) B

abbrev FirstRawFibre (J : SmoothAlmostComplexStructure triangleModel TrineProduct)
    (d : ProjectiveDiffeomorph) (B : Λ) :=
  OrdinaryFirst.Fibre (J := J) (X := cupInputField d) (p := cupInputPoint d 0)
    (q := cupInputPoint d 1) (B := B)

private theorem bead_ext (u v : Bead J) (hB : u.relClass = v.relClass)
    (horbit : HEq u.orbit v.orbit) : u = v := by
  cases u
  cases v
  cases hB
  cases horbit
  rfl

private theorem class_nonzero_of_maslovTwo (hB : trineRelativeMaslov B = 2) : B ≠ 0 := by
  intro h
  rw [h, map_zero] at hB
  norm_num at hB

private def stringOfRaw (hB : trineRelativeMaslov B = 2) (u : FirstRaw J d B) : String J d 1 0 0 where
  bead _ := ⟨B, Quotient.mk _ u.disc, class_nonzero_of_maslovTwo hB⟩
  duration := Fin.elim0
  attachment j := Fin.elim0 j
  output := u.backward
  input := u.forward

private theorem stringOfRaw_class (hB : trineRelativeMaslov B = 2) (u : FirstRaw J d B) :
    (stringOfRaw d hB u).relClass = B := by
  change (∑ _ : Fin 1, B) = B
  exact Fin.sum_univ_one _

private def fibreOfRaw (hB : trineRelativeMaslov B = 2) (u : FirstRaw J d B) :
    FirstClassFibre J d B :=
  ⟨Sum.inr ⟨0, ⟨stringOfRaw d hB u, by
    change (0 : ℤ) + trineRelativeMaslov (stringOfRaw d hB u).relClass = 1 + 1
    simp [stringOfRaw_class, hB]⟩⟩, stringOfRaw_class d hB u⟩

private def fromRaw (hB : trineRelativeMaslov B = 2) : FirstRawFibre J d B → FirstClassFibre J d B :=
  Quotient.lift (fibreOfRaw d hB) (by
    intro a b hab
    change a.disc.Reparametrized b.disc at hab
    have hstring : stringOfRaw d hB a = stringOfRaw d hB b := by
      apply String.eq_of_beads_durations
      · funext j
        exact bead_ext _ _ rfl (heq_of_eq (Quotient.sound hab))
      · funext j
        exact Fin.elim0 j
    unfold fibreOfRaw
    simp only [hstring])

private theorem firstClass_maslov (u : FirstClassFibre J d B) : trineRelativeMaslov B = 2 := by
  obtain ⟨u, hu⟩ := u
  cases u with
  | inl a =>
    have h : 2 = 0 := a.property
    omega
  | inr a =>
    change a.2.val.relClass = B at hu
    have h := a.2.property
    change (0 : ℤ) + trineRelativeMaslov a.2.val.relClass = 1 + 1 at h
    rwa [hu, zero_add] at h

/-- The whole first slot has a single bead with its original physical
half-rays in every nonempty integral class. -/
def firstClassEquivRaw (hJ : trineProductForm.Tames J) (hB : trineRelativeMaslov B = 2) :
    FirstClassFibre J d B ≃ FirstRawFibre J d B := by
  apply (Equiv.ofBijective (fromRaw d hB) ⟨?_, ?_⟩).symm
  · intro a b
    refine Quotient.inductionOn₂ a b fun u v h ↦ ?_
    have hp : (⟨0, ⟨stringOfRaw d hB u, _⟩⟩ : PositiveFibre J d 1 0) =
        ⟨0, ⟨stringOfRaw d hB v, _⟩⟩ := Sum.inr.inj (congrArg Subtype.val h)
    have hs : stringOfRaw d hB u = stringOfRaw d hB v :=
      congrArg Subtype.val (eq_of_heq ((Sigma.ext_iff.mp hp).2))
    have hb := congrArg (fun a : String J d 1 0 0 ↦ a.bead 0) hs
    have horbit : HEq ((stringOfRaw d hB u).bead 0).orbit
        ((stringOfRaw d hB v).bead 0).orbit := by rw [hb]
    have he : (Quotient.mk _ u.disc : DiscModuli (L := triangle) J 2 B) = Quotient.mk _ v.disc :=
      eq_of_heq horbit
    apply Quotient.sound
    change u.disc.Reparametrized v.disc
    exact Quotient.exact he
  · rintro ⟨u, hu⟩
    cases u with
    | inl a =>
      have h : 2 = 0 := a.property
      omega
    | inr a =>
      obtain ⟨n, a⟩ := a
      change a.val.relClass = B at hu
      have hn := a.val.length_eq_of_maslovTwo hJ (hu.symm ▸ hB)
      subst n
      let b := a.val.bead 0
      have hclass : b.relClass = B := by
        rw [← hu, String.relClass, Fin.sum_univ_one]
      revert hB hu
      rw [← hclass]
      intro hB hu
      obtain ⟨v, hv⟩ := Quotient.exists_rep b.orbit
      have hev (m : Fin 2) : OrdinaryFirst.markedEval J v m = b.eval m :=
        congrArg (DiscModuli.eval m) hv
      let r : FirstRaw J d b.relClass :=
        ⟨v, (hev 0).symm ▸ a.val.output, (hev 1).symm ▸ a.val.input⟩
      refine ⟨Quotient.mk _ r, ?_⟩
      have hs : stringOfRaw d hB r = a.val := by
        apply String.eq_of_beads_durations
        · funext j
          rw [Fin.eq_zero j]
          exact bead_ext _ _ rfl (heq_of_eq hv)
        · funext j
          exact Fin.elim0 j
      apply Subtype.ext
      change (Sum.inr ⟨0, ⟨stringOfRaw d hB r, _⟩⟩ : (ordinaryUnaryFamily J d).moduli 1 0) =
        Sum.inr ⟨0, a⟩
      simp only [hs]

theorem firstClass_isEmpty_of_ne_maslovTwo (hB : trineRelativeMaslov B ≠ 2) :
    IsEmpty (FirstClassFibre J d B) := ⟨fun u ↦ hB (firstClass_maslov d u)⟩

end JainFirst.PaperFaithful.Pearl2.OrdinaryUnary
