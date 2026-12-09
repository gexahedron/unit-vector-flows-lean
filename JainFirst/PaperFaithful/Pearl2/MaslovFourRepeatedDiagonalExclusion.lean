module

public import JainFirst.PaperFaithful.Pearl2.MaslovFourRotatedSingleDiagonal
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighOneDisc
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnaryFamily
import all JainFirst.Floer.Triangle

/-! The actual high unary one-disc stratum excludes each repeated diagonal class. -/

public noncomputable section

open CategoryTheory Complex Filter Function Metric Set TauCeti
open JainFirst.Floer
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary

open FirstUnaryStrings MorseCarriers

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1950000

private theorem boundary_subset_in_round_model_of_repeated_class (u : TrineDisc) (i : Fin 3)
    (hB : u.val.relClass = trineDiagonalBasis i + trineDiagonalBasis i) :
    ∃ v : TrineDisc, trineRelativeMaslov v.val.relClass = 2 ∧
      Set.range u.val.eval ⊆ Set.range v.val.eval := by
  obtain ⟨d, hd⟩ := Floer.eqOn_round u.val u.property
  have hp : d.pairMap = u.val.pairMap := by
    apply TopPair.hom_ext_of_fst
    exact TopCat.ext (fun z ↦ hd (TrineHolomorphicDisc.diskComplexParameter_mem z))
  have hClass : d.relClass = u.val.relClass := by
    rw [TrineHolomorphicDisc.relClass, hp, Disc.relClass, complexOrientedDiskClass_eq_neg_standard, map_neg]
    rfl
  have hAvoid (j : Fin 3) (hji : j ≠ i) : d.diagonalPoints j = ∅ := by
    have hz : trineIntersection d.relClass j = 0 := by
      rw [hClass, hB, map_add, trineIntersection_trineDiagonalBasis]
      simp [hji]
    have ha := (d.trineIntersection_eq_zero_iff_avoids_diagonal j).1 hz
    apply Set.eq_empty_iff_forall_notMem.2
    intro z hz'
    have hn := ha z (ball_subset_closedBall hz'.1)
    rw [d.diagonalProjection_round] at hn
    exact hn (congrArg OnePoint.homeomorphSphere hz'.2)
  obtain ⟨v, hv, hmap⟩ := d.single_diagonal_boundary_subset_round i hAvoid
  refine ⟨v, hv.symm ▸ trineRelativeMaslov_diagonalBasis i, ?_⟩
  rintro _ ⟨w, rfl⟩
  let t : Circle := ⟨w.val, w.property⟩
  obtain ⟨s, hs⟩ := hmap t
  refine ⟨⟨s.val, s.property⟩, Subtype.ext ?_⟩
  exact hs.symm.trans (hd (sphere_subset_closedBall w.property))

/-- Each repeated-diagonal Maslov-four label is impossible for the actual
top-to-minimum one-disc fibre, even with two separate simple contacts. -/
theorem highOneDisc_ne_repeated_diagonal (a : HighOneDisc) (i : Fin 3) :
    a.val.relClass ≠ trineDiagonalBasis i + trineDiagonalBasis i := by
  intro h
  have hC := (a.val.disc 0).representative.class_eq
  rw [String.relClass, Fin.sum_univ_one] at h
  obtain ⟨v, hv, he⟩ := boundary_subset_in_round_model_of_repeated_class
    (a.val.disc 0).representative.map i (hC.trans h)
  exact highOneDisc_boundary_not_subset_of_maslovTwo a v hv he

/-- A genuine high single disc, if present, has two distinct positive diagonal labels. -/
theorem highOneDisc_distinct_diagonal_support (a : HighOneDisc) :
    ∃ i j : Fin 3, i ≠ j ∧ a.val.relClass = trineDiagonalBasis i + trineDiagonalBasis j := by
  obtain ⟨i, j, he⟩ := highOneDisc_class_support a
  refine ⟨i, j, ?_, he⟩
  intro hij
  subst j
  exact highOneDisc_ne_repeated_diagonal a i he

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary
