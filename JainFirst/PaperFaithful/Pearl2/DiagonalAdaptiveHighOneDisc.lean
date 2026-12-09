module

public import JainFirst.PaperFaithful.Pearl2.HighUnaryMaslovFourSupport
public import JainFirst.PaperFaithful.Pearl2.HighUnarySingleDisc
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnaryFamily
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnaryFamily
import all JainFirst.PaperFaithful.Pearl2.RoundUnaryWitnessTransport
import all JainFirst.PaperFaithful.Pearl2.TopUnaryCarrier

/-! The actual top-to-minimum single-disc stratum of the specified datum. -/

public noncomputable section

open Filter Set TauCeti

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary

open FirstUnaryCarrier FirstUnaryStrings MorseCarriers TopUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000

abbrev HighOneDisc := {a : String 3 0 0 // a.expectedDimension = 0}

theorem highOneDisc_maslov (a : HighOneDisc) : trineRelativeMaslov (a.val.disc 0).relClass = 4 := by
  have h := a.property
  rw [String.expectedDimension_eq, String.relClass, Fin.sum_univ_one] at h
  norm_num at h
  linarith only [h]

theorem highOneDisc_class_support (a : HighOneDisc) :
    ∃ i j : Fin 3, a.val.relClass = trineDiagonalBasis i + trineDiagonalBasis j := by
  have hl := highOneDisc_maslov a
  have hr := (a.val.disc 0).representative.class_eq
  have hμ := hr.symm ▸ hl
  obtain ⟨i, j, h⟩ := Floer.triangle_product_maslovFour_class_support
    (a.val.disc 0).representative.map hμ
  rw [String.relClass, Fin.sum_univ_one]
  exact ⟨i, j, hr.symm.trans h⟩

theorem highOneDisc_marked_endpoints (a : HighOneDisc) :
    (a.val.disc 0).eval 0 = trineShearMorsePoint 0 ∧
    (a.val.disc 0).eval 1 = trineShearMorsePoint 3 := by
  have hmin := (trineAdaptive_same_unstable 0 ((a.val.disc 0).eval 0)).1
    (Flow.mem_unstableSet.2 (HalfTrajectory.flow_tendsto trineAdaptiveField_adapted
      isPreconnected_Iic a.val.output (Iic_mem_atBot 0)))
  have htop := (trineAdaptive_same_stable 3 ((a.val.disc 0).eval 1)).1
    (Flow.mem_stableSet.2 (HalfTrajectory.flow_tendsto trineAdaptiveField_adapted
      isPreconnected_Ici a.val.input (Ici_mem_atTop 0)))
  rw [unstableSet_minimum, mem_singleton_iff] at hmin
  exact ⟨hmin, input_start_eq_top htop⟩

/-- The unchanged marked orbit satisfies the strong actual endpoint obstruction
for all round Maslov-two boundary images, with the new rays at its own nodes. -/
theorem highOneDisc_boundary_not_subset_of_maslovTwo (a : HighOneDisc) (v : TrineDisc)
    (hμ : trineRelativeMaslov v.val.relClass = 2) :
    ¬ Set.range (a.val.disc 0).representative.map.val.eval ⊆ Set.range v.val.eval := by
  let b := RoundUnary.singleOfFlagsEquiv trineAdaptiveField_adapted
    trineAdaptive_same_stable trineAdaptive_same_unstable 3 0 (String.singleEquiv 3 0 a.val)
  exact RoundUnary.high_single_boundary_not_subset_of_maslovTwo b v hμ

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary
