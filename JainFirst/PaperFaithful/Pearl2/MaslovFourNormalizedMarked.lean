module

public import JainFirst.PaperFaithful.Pearl2.MaslovFourMixedContacts
public import JainFirst.J0MarkedSourceSlice
import all JainFirst.J0MarkedSourceSlice
import all JainFirst.Floer.Triangle
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass
import all JainFirst.StableExtractionReparametrize

/-! Normalize the actual two-marked mixed disc by one labelled collision and its first mark. -/

public noncomputable section

open CategoryTheory Complex Function Metric Set TauCeti
open scoped Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

abbrev TriangleTwoMarked (B : IntegralTrineRelativeSecondHomology) :=
  MarkedDisc (L := triangle) triangleProductStructure 2 B

/-- The two point contacts of the actual round target disc are its true source points. -/
theorem triangle_mixed_collision_points
    (u : HolomorphicDisc triangleModel triangle triangleProductStructure) {i j : Fin 3}
    (hij : i ≠ j) (hB : u.val.relClass = trineDiagonalBasis i + trineDiagonalBasis j) :
    ∃ a b : ℂ, a ∈ openDisc ∧ b ∈ openDisc ∧ a ≠ b ∧
      u.val.triangleDiagonalPoints i = {a} ∧ u.val.triangleDiagonalPoints j = {b} := by
  obtain ⟨v, hv⟩ := eqOn_round u.val u.property
  have hp : v.pairMap = u.val.pairMap :=
    TopPair.hom_ext_of_fst _ (TopCat.ext fun z ↦ hv (TrineHolomorphicDisc.diskComplexParameter_mem z))
  have hclass : v.relClass = u.val.relClass := by
    rw [TrineHolomorphicDisc.relClass, hp, Disc.relClass, complexOrientedDiskClass_eq_neg_standard, map_neg]
    rfl
  obtain ⟨a, b, hab, ha, hb, -, -, -⟩ := v.distinct_diagonalContacts hij (hclass.trans hB)
  have hai : a ∈ v.diagonalPoints i := ha.symm ▸ mem_singleton a
  have hbj : b ∈ v.diagonalPoints j := hb.symm ▸ mem_singleton b
  refine ⟨a, b, hai.1, hbj.1, hab, ?_, ?_⟩
  · exact (triangleDiagonalPoints_eq_complex u v hv i).trans ha
  · exact (triangleDiagonalPoints_eq_complex u v hv j).trans hb

def TriangleTwoMarkedNormalized (i : Fin 3) {B : IntegralTrineRelativeSecondHomology}
    (u : TriangleTwoMarked B) : Prop :=
  (u.mark 0 : ℂ) = 1 ∧ u.map.val.triangleDiagonalPoints i = {0}

/-- Normalization of the actual quotient moves both marks by the very same
biholomorphism and preserves the honest disc map and integral class. -/
theorem exists_normalized_triangleTwoMarked {B : IntegralTrineRelativeSecondHomology} {i : Fin 3}
    (u : TriangleTwoMarked B) {a : ℂ} (ha : a ∈ openDisc)
    (hcol : u.map.val.triangleDiagonalPoints i = {a}) :
    ∃ v, TriangleTwoMarkedNormalized i v ∧ u.Reparametrized v := by
  let a' : Complex.UnitDisc := Complex.UnitDisc.mk a (mem_ball_zero_iff.1 ha)
  let f := DiscAutomorphism.markedNormalization a' (u.mark 0)
  have hf0 : f.toFun a = 0 := DiscAutomorphism.markedNormalization_center a' _
  have hf1 : f.toFun (u.mark 0) = 1 := DiscAutomorphism.markedNormalization_mark a' _
  have hfa : f.invFun 0 = a := by
    simpa only [hf0] using f.inverse.1 (ball_subset_closedBall ha)
  let marks : Fin 2 ↪ discBoundary :=
    ⟨fun k ↦ ⟨f.toFun (u.mark k), f.boundary (u.mark k).property⟩, by
      intro k l h
      apply u.mark.injective
      apply Subtype.ext
      exact f.inverse.1.injOn (sphere_subset_closedBall (u.mark k).property)
        (sphere_subset_closedBall (u.mark l).property) (congrArg Subtype.val h)⟩
  let v : TriangleTwoMarked B :=
    ⟨u.map.reparametrize f.symm, by
      change (u.map.val.reparametrize f.symm).relClass = B
      rw [Disc.relClass_reparametrize, u.class_eq], marks⟩
  have hvcol : v.map.val.triangleDiagonalPoints i = {0} := by
    ext z
    constructor
    · rintro ⟨hz, he⟩
      have hm : f.invFun z ∈ u.map.val.triangleDiagonalPoints i := ⟨f.interior_inv hz, he⟩
      rw [hcol, mem_singleton_iff] at hm
      have h := congrArg f.toFun hm
      rw [f.inverse.2 (ball_subset_closedBall hz), hf0] at h
      exact h
    · rintro rfl
      refine ⟨by simp, ?_⟩
      have hm : a ∈ u.map.val.triangleDiagonalPoints i := hcol.symm ▸ mem_singleton a
      change (trineDiagonalProjection i (u.map.val (f.invFun 0))).1 =
        (trineDiagonalProjection i (u.map.val (f.invFun 0))).2
      rw [hfa]
      exact hm.2
  refine ⟨v, ⟨hf1, hvcol⟩, f, ?_, fun _ ↦ rfl⟩
  intro z hz
  change u.map.val z = u.map.val (f.invFun (f.toFun z))
  rw [f.inverse.1 hz]

theorem exists_normalized_mixedTriangleTwoMarked {i j : Fin 3} (hij : i ≠ j)
    (u : TriangleTwoMarked (trineDiagonalBasis i + trineDiagonalBasis j)) :
    ∃ v, TriangleTwoMarkedNormalized i v ∧ u.Reparametrized v := by
  obtain ⟨a, _, ha, _, _, hcol, _⟩ := triangle_mixed_collision_points u.map hij u.class_eq
  exact exists_normalized_triangleTwoMarked u ha hcol

/-- Inside the normalized slice equality in the physical two-marked quotient
records precisely the closed-disc map and the second mark. -/
theorem reparametrized_triangleTwoMarkedNormalized_iff {B : IntegralTrineRelativeSecondHomology}
    {i : Fin 3} (u v : TriangleTwoMarked B) (hu : TriangleTwoMarkedNormalized i u)
    (hv : TriangleTwoMarkedNormalized i v) :
    u.Reparametrized v ↔ EqOn u.map.val v.map.val closedDisc ∧ u.mark 1 = v.mark 1 := by
  constructor
  · rintro ⟨f, he, hm⟩
    have h0 : 0 ∈ u.map.val.triangleDiagonalPoints i := hu.2.symm ▸ mem_singleton 0
    have hv0 : f.toFun 0 ∈ v.map.val.triangleDiagonalPoints i := by
      refine ⟨f.interior h0.1, ?_⟩
      have he0 : u.map.val 0 = v.map.val (f.toFun 0) := he (ball_subset_closedBall h0.1)
      have hp := congrArg (trineDiagonalProjection i) he0
      exact (congrArg Prod.fst hp).symm.trans (h0.2.trans (congrArg Prod.snd hp))
    have hf0 : f.toFun 0 = 0 := by simpa only [hv.2, mem_singleton_iff] using hv0
    have hf1 : f.toFun 1 = 1 := by
      have h := hm 0
      rwa [hu.1, hv.1] at h
    have h := f.eqOn_id_of_fixes_zero_one hf0 hf1
    refine ⟨fun z hz ↦ (he hz).trans (congrArg v.map.val (h hz)), Subtype.ext ?_⟩
    exact (h (sphere_subset_closedBall (u.mark 1).property)).symm.trans (hm 1)
  · rintro ⟨he, hsecond⟩
    refine ⟨DiscAutomorphism.refl, he, ?_⟩
    intro k
    fin_cases k
    · exact hu.1.trans hv.1.symm
    · exact congrArg Subtype.val hsecond

end JainFirst.Floer
