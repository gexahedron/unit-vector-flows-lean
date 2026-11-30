module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighOneDiscIncidence
public import JainFirst.PaperFaithful.Pearl2.MaslovFourMarkedRigidity
import all JainFirst.PaperFaithful.Pearl2.MaslovFourNormalizedMarked
import all JainFirst.J0MarkedSourceSlice
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCarrier

/-! Literal normalized source parameters for the actual high mixed one-disc carrier. -/

public noncomputable section

open Function Metric Set TauCeti
open JainFirst.Floer

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

abbrev MixedLabel (i j : Fin 3) := trineDiagonalBasis i + trineDiagonalBasis j
abbrev InteriorContactParameter := {a : Complex.UnitDisc // (a : ℂ) ≠ 0}
abbrev InputBoundaryParameter := {w : discBoundary // (w : ℂ) ≠ 1}
abbrev HighMixedParameters := InteriorContactParameter × InputBoundaryParameter

private theorem normalizedRep_exists {i j : Fin 3} (hij : i ≠ j)
    (q : HighMarkedIncidence (MixedLabel i j)) :
    ∃ u : TriangleTwoMarked (MixedLabel i j), TriangleTwoMarkedNormalized i u ∧ Quotient.mk _ u = q.val := by
  obtain ⟨a, ha⟩ := Quotient.exists_rep q.val
  obtain ⟨u, hu, he⟩ := exists_normalized_mixedTriangleTwoMarked hij a
  exact ⟨u, hu, (Quotient.sound he).symm.trans ha⟩

def highMixedNormalizedRepresentative {i j : Fin 3} (hij : i ≠ j)
    (q : HighMarkedIncidence (MixedLabel i j)) : TriangleTwoMarked (MixedLabel i j) :=
  (normalizedRep_exists hij q).choose

theorem highMixedNormalizedRepresentative_normalized {i j : Fin 3} (hij : i ≠ j)
    (q : HighMarkedIncidence (MixedLabel i j)) :
    TriangleTwoMarkedNormalized i (highMixedNormalizedRepresentative hij q) :=
  (normalizedRep_exists hij q).choose_spec.1

theorem highMixedNormalizedRepresentative_quotient {i j : Fin 3} (hij : i ≠ j)
    (q : HighMarkedIncidence (MixedLabel i j)) :
    Quotient.mk _ (highMixedNormalizedRepresentative hij q) = q.val :=
  (normalizedRep_exists hij q).choose_spec.2

private theorem contact_exists {i j : Fin 3} (hij : i ≠ j)
    (u : TriangleTwoMarked (MixedLabel i j)) (hu : TriangleTwoMarkedNormalized i u) :
    ∃ a : InteriorContactParameter, u.map.val.triangleDiagonalPoints j = {(a.val : ℂ)} := by
  obtain ⟨a, b, _, hb, hab, ha, he⟩ := triangle_mixed_collision_points u.map hij u.class_eq
  have h0 : a = 0 := by
    have h : a ∈ u.map.val.triangleDiagonalPoints i := ha.symm ▸ mem_singleton a
    rwa [hu.2, mem_singleton_iff] at h
  exact ⟨⟨Complex.UnitDisc.mk b (mem_ball_zero_iff.1 hb), fun hb0 ↦ hab (h0.trans hb0.symm)⟩, he⟩

private def mixedParam {i j : Fin 3} (hij : i ≠ j)
    (q : HighMarkedIncidence (MixedLabel i j)) : HighMixedParameters := by
  let u := highMixedNormalizedRepresentative hij q
  have hu := highMixedNormalizedRepresentative_normalized hij q
  refine ⟨(contact_exists hij u hu).choose, ⟨u.mark 1, ?_⟩⟩
  intro h
  exact (by decide : (1 : Fin 2) ≠ 0) (u.mark.injective (Subtype.ext (h.trans hu.1.symm)))

private theorem mixedParam_contact {i j : Fin 3} (hij : i ≠ j)
    (q : HighMarkedIncidence (MixedLabel i j)) :
    (highMixedNormalizedRepresentative hij q).map.val.triangleDiagonalPoints j =
      {((mixedParam hij q).1.val : ℂ)} :=
  (contact_exists hij _ (highMixedNormalizedRepresentative_normalized hij q)).choose_spec

private theorem mixedParam_eval {i j : Fin 3} (hij : i ≠ j)
    (q : HighMarkedIncidence (MixedLabel i j)) :
    (highMixedNormalizedRepresentative hij q).map.val.eval ((highMixedNormalizedRepresentative hij q).mark 0) =
      trineShearMorsePoint 0 := by
  change DiscModuli.eval 0 (Quotient.mk _ (highMixedNormalizedRepresentative hij q)) = trineShearMorsePoint 0
  rw [highMixedNormalizedRepresentative_quotient]
  exact q.property.1

private theorem mixedParam_injective {i j : Fin 3} (hij : i ≠ j) : Injective (mixedParam hij) := by
  intro q r h
  let u := highMixedNormalizedRepresentative hij q
  let v := highMixedNormalizedRepresentative hij r
  have hu := highMixedNormalizedRepresentative_normalized hij q
  have hv := highMixedNormalizedRepresentative_normalized hij r
  have he : u.map.val.triangleDiagonalPoints j = v.map.val.triangleDiagonalPoints j := by
    rw [mixedParam_contact, mixedParam_contact, h]
  have hp := (mixedParam_eval hij q).trans (mixedParam_eval hij r).symm
  have hw : u.mark 1 = v.mark 1 := congrArg (fun x : HighMixedParameters ↦ x.2.val) h
  have hrep := mixedTriangleTwoMarked_reparametrized_of_parameters hij u v hu hv he hp hw
  apply Subtype.ext
  rw [← highMixedNormalizedRepresentative_quotient hij q, ← highMixedNormalizedRepresentative_quotient hij r]
  exact Quotient.sound hrep

private theorem mixedLabel_maslov (i j : Fin 3) : trineRelativeMaslov (MixedLabel i j) = 4 := by
  rw [map_add, trineRelativeMaslov_diagonalBasis, trineRelativeMaslov_diagonalBasis]
  norm_num

/-- The normalized second contact and second boundary mark separate all actual
incidence orbits in this high mixed class. -/
def highMixedIncidenceEmbedding {i j : Fin 3} (hij : i ≠ j) :
    HighMarkedIncidence (MixedLabel i j) ↪ HighMixedParameters :=
  ⟨mixedParam hij, mixedParam_injective hij⟩

theorem highMixedIncidenceEmbedding_contact {i j : Fin 3} (hij : i ≠ j)
    (q : HighMarkedIncidence (MixedLabel i j)) :
    (highMixedNormalizedRepresentative hij q).map.val.triangleDiagonalPoints j =
      {((highMixedIncidenceEmbedding hij q).1.val : ℂ)} :=
  mixedParam_contact hij q

theorem highMixedIncidenceEmbedding_mark {i j : Fin 3} (hij : i ≠ j)
    (q : HighMarkedIncidence (MixedLabel i j)) :
    (highMixedNormalizedRepresentative hij q).mark 1 = (highMixedIncidenceEmbedding hij q).2.val := by
  unfold highMixedIncidenceEmbedding mixedParam
  rfl

/-- An actual one-disc pearl in a high mixed class is uniquely determined by
these normalized source parameters, including both of its genuine attached rays. -/
def highMixedOneDiscEmbedding {i j : Fin 3} (hij : i ≠ j) :
    HighOneDiscInClass (MixedLabel i j) ↪ HighMixedParameters :=
  (highOneDiscEquivMarkedIncidence (mixedLabel_maslov i j)).symm.toEmbedding.trans
    (highMixedIncidenceEmbedding hij)

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary
