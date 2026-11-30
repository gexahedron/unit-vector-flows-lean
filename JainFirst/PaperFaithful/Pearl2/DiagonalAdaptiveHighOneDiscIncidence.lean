module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighOneDisc
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighCarrier
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighCarrier
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnaryFamily
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryStrings

/-! Exactly the actual two-marked incidence carrier of each high one-disc class. -/

public noncomputable section

open Filter Function Set TauCeti
open JainFirst.Floer
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary

open FirstUnaryStrings MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local notation "p₀" => trineShearMorsePoint (0 : Fin 4)
local notation "p₃" => trineShearMorsePoint (3 : Fin 4)

abbrev HighMarkedIncidence (B : IntegralTrineRelativeSecondHomology) :=
  {q : DiscModuli (L := triangle) triangleProductStructure 2 B //
    DiscModuli.eval 0 q = p₀ ∧ DiscModuli.eval 1 q = p₃}

abbrev HighOneDiscInClass (B : IntegralTrineRelativeSecondHomology) :=
  {a : HighOneDisc // a.val.relClass = B}

private theorem eq_cast_eval {B C : IntegralTrineRelativeSecondHomology} (h : B = C)
    (q : DiscModuli (L := triangle) triangleProductStructure 2 B) (m : Fin 2) :
    DiscModuli.eval m (h ▸ q) = DiscModuli.eval m q := by
  subst C
  rfl

private theorem eq_cast_heq {B C : IntegralTrineRelativeSecondHomology} (h : B = C)
    (q : DiscModuli (L := triangle) triangleProductStructure 2 B) :
    HEq (show DiscModuli (L := triangle) triangleProductStructure 2 C from h ▸ q) q := by
  subst C
  rfl

private def asMarkedOrbit {B : IntegralTrineRelativeSecondHomology} (hB : B ≠ 0)
    (q : HighMarkedIncidence B) : MarkedOrbit :=
  ⟨⟨B, q.val⟩, hB⟩

private def makeOneDisc {B : IntegralTrineRelativeSecondHomology} (hB : B ≠ 0)
    (q : HighMarkedIncidence B) : String 3 0 0 where
  disc _ := asMarkedOrbit hB q
  duration := Fin.elim0
  attachment j := j.elim0
  output := by
    have hq : (asMarkedOrbit hB q).eval 0 = p₀ := q.property.1
    rw [hq]
    exact HalfTrajectory.ofFlow trineAdaptiveField_adapted (Iic_mem_atBot 0) (critical_ray 0 atBot)
  input := by
    have hq : (asMarkedOrbit hB q).eval 1 = p₃ := q.property.2
    rw [hq]
    exact HalfTrajectory.ofFlow trineAdaptiveField_adapted (Ici_mem_atTop 0) (critical_ray 3 atTop)

private theorem makeOneDisc_class {B : IntegralTrineRelativeSecondHomology} (hB : B ≠ 0)
    (q : HighMarkedIncidence B) : (makeOneDisc hB q).relClass = B := by
  rw [String.relClass, Fin.sum_univ_one]
  rfl

private def fromHighMarkedIncidence {B : IntegralTrineRelativeSecondHomology}
    (hμ : trineRelativeMaslov B = 4) (q : HighMarkedIncidence B) : HighOneDiscInClass B := by
  have hB : B ≠ 0 := fun h ↦ by simp [h] at hμ
  refine ⟨⟨makeOneDisc hB q, ?_⟩, makeOneDisc_class hB q⟩
  rw [String.expectedDimension_eq, makeOneDisc_class, hμ]
  norm_num

private theorem fromHighMarkedIncidence_bijective {B : IntegralTrineRelativeSecondHomology}
    (hμ : trineRelativeMaslov B = 4) : Bijective (fromHighMarkedIncidence hμ) := by
  refine ⟨?_, ?_⟩
  · intro q r h
    apply Subtype.ext
    have he := congrArg (fun a : HighOneDiscInClass B ↦ (a.val.val.disc 0).val) h
    exact eq_of_heq (Sigma.ext_iff.mp he).2
  · rintro ⟨a, ha⟩
    have hl : (a.val.disc 0).relClass = B := by
      rwa [String.relClass, Fin.sum_univ_one] at ha
    let q : DiscModuli (L := triangle) triangleProductStructure 2 B :=
      hl ▸ (a.val.disc 0).val.2
    have hq (k : Fin 2) : DiscModuli.eval k q = (a.val.disc 0).eval k :=
      eq_cast_eval hl _ k
    have he := highOneDisc_marked_endpoints a
    let x : HighMarkedIncidence B := ⟨q, (hq 0).trans he.1, (hq 1).trans he.2⟩
    refine ⟨x, Subtype.ext (Subtype.ext ?_)⟩
    apply String.eq_of_discs_durations
    · funext k
      obtain rfl : k = 0 := Fin.eq_zero k
      apply Subtype.ext
      exact Sigma.ext hl.symm (eq_cast_heq hl (a.val.disc 0).val.2)
    · funext k
      exact k.elim0

/-- In any Maslov-four class the entire actual top-to-minimum one-disc
stratum is the physical two-marked incidence quotient at the stated critical
points. The inverse constructs both rays by the same adapted complete flow. -/
def highOneDiscEquivMarkedIncidence {B : IntegralTrineRelativeSecondHomology}
    (hμ : trineRelativeMaslov B = 4) : HighMarkedIncidence B ≃ HighOneDiscInClass B :=
  Equiv.ofBijective (fromHighMarkedIncidence hμ) (fromHighMarkedIncidence_bijective hμ)

theorem highOneDiscEquivMarkedIncidence_disc {B : IntegralTrineRelativeSecondHomology}
    (hμ : trineRelativeMaslov B = 4) (q : HighMarkedIncidence B) :
    ((highOneDiscEquivMarkedIncidence hμ q).val.val.disc 0).val = ⟨B, q.val⟩ := by
  unfold highOneDiscEquivMarkedIncidence
  rfl

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary
