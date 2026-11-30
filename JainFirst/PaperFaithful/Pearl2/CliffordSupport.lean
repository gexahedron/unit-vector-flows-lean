module

public import JainFirst.PaperFaithful.Pearl2.CliffordIndices
import all JainFirst.EquatorTorusDisc

/-!
# Excluding higher-disc Clifford unary terms from untouched-coordinate monotonicity

Every disc component below is an actual product-complex holomorphic equator disc.
Its full relative class is retained. If all disc components are constant in one
coordinate, descending Morse segments cannot change that coordinate from an
index-one input to an index-zero output. This is the precise endpoint premise of
the conditional theorems in this file.

The rigid unary index equation then permits total hemisphere degree at most one.
For a reduced nonempty component list, exactly one disc remains, it is a hemisphere,
and the output subset removes precisely its active coordinate. Thus no extra
positive-Maslov terms are included in an unexplained matrix hypothesis. The native
gradient-trace realization of the displayed endpoint premise remains open.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.EquatorTorusDisc
open Metric Set
open scoped BigOperators

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {n : ℕ}

/-- AD08, adaptation. Sum the actual integral relative classes of the disc components. -/
def cliffordComponentClass (us : List (EquatorTorusDisc n)) : EquatorTorusH₂ n :=
  (us.map fun u ↦ u.relClass).sum

/-- AD08, adaptation. The total hemisphere degree in one sphere coordinate, retaining
both hemisphere signs before the Maslov sum. -/
def cliffordCoordinateDegree (us : List (EquatorTorusDisc n)) (j : Fin n) : ℤ :=
  torusHemisphereDegree (j, false) (cliffordComponentClass us) +
    torusHemisphereDegree (j, true) (cliffordComponentClass us)

/-- AD08, adaptation. The total degree of all actual hemisphere components. -/
def cliffordTotalDegree (us : List (EquatorTorusDisc n)) : ℤ :=
  ∑ j, cliffordCoordinateDegree us j

private theorem componentClass_coordinate_nonneg (us : List (EquatorTorusDisc n))
    (v : Fin n × Bool) : 0 ≤ (torusHemisphereDegree v (cliffordComponentClass us) : ℤ) := by
  induction us with
  | nil => simp [cliffordComponentClass]
  | cons u us ih =>
    have hu := equatorDisc_coordinate_nonneg u v
    simpa only [cliffordComponentClass, List.map_cons, List.sum_cons, map_add] using
      add_nonneg hu ih

/-- AD08, adaptation. Each coordinate degree of an actual component list is nonnegative. -/
theorem cliffordCoordinateDegree_nonneg (us : List (EquatorTorusDisc n)) (j : Fin n) :
    0 ≤ cliffordCoordinateDegree us j :=
  add_nonneg (componentClass_coordinate_nonneg us (j, false))
    (componentClass_coordinate_nonneg us (j, true))

/-- AD08, adaptation. If the total degree of a sphere coordinate vanishes, every
actual disc component has equal boundary values at any two marks in that coordinate. -/
theorem cliffordCoordinateDegree_zero_boundary_eq (us : List (EquatorTorusDisc n))
    (j : Fin n) (hzero : cliffordCoordinateDegree us j = 0)
    (u : EquatorTorusDisc n) (hu : u ∈ us) (w z : Circle) :
    u.boundaryValue w j = u.boundaryValue z j := by
  induction us with
  | nil => simp at hu
  | cons a us ih =>
    have hhead :
        (hemisphereDegree false (a j).relClass : ℤ) +
          (hemisphereDegree true (a j).relClass : ℤ) + cliffordCoordinateDegree us j = 0 := by
      have he : cliffordCoordinateDegree (a :: us) j =
          (hemisphereDegree false (a j).relClass : ℤ) +
            (hemisphereDegree true (a j).relClass : ℤ) +
              cliffordCoordinateDegree us j := by
        simp only [cliffordCoordinateDegree, cliffordComponentClass, List.map_cons,
          List.sum_cons, map_add]
        erw [a.degree_relClass (j, false), a.degree_relClass (j, true)]
        ring
      exact he.symm.trans hzero
    have hf := (a j).hemisphereDegree_nonneg false
    have ht := (a j).hemisphereDegree_nonneg true
    have htail := cliffordCoordinateDegree_nonneg us j
    let df : ℤ := hemisphereDegree false (a j).relClass
    let dt : ℤ := hemisphereDegree true (a j).relClass
    change df + dt + cliffordCoordinateDegree us j = 0 at hhead
    change 0 ≤ df at hf
    change 0 ≤ dt at ht
    have htail0 : cliffordCoordinateDegree us j = 0 := by omega
    have hf0 : df = 0 := by omega
    have ht0 : dt = 0 := by omega
    rcases List.mem_cons.mp hu with hua | hu
    · rw [hua]
      obtain ⟨c, hc⟩ := (a j).exists_eqOn_const hf0 ht0
      have hw := congrFun (a.inclusion_boundaryValue w) j
      have hz := congrFun (a.inclusion_boundaryValue z) j
      change (((a.boundaryValue w j : Circle) : ℂ) : OnePoint ℂ) = a j w at hw
      change (((a.boundaryValue z j : Circle) : ℂ) : OnePoint ℂ) = a j z at hz
      have he : a j w = a j z := (hc (sphere_subset_closedBall w.property)).trans
        (hc (sphere_subset_closedBall z.property)).symm
      exact Circle.ext (OnePoint.coe_injective (hw.trans (he.trans hz.symm)))
    · exact ih htail0 hu

/-- AD08, adaptation. Total degree is nonnegative for every actual component list. -/
theorem cliffordTotalDegree_nonneg (us : List (EquatorTorusDisc n)) :
    0 ≤ cliffordTotalDegree us :=
  Finset.sum_nonneg fun j _ ↦ cliffordCoordinateDegree_nonneg us j

/-- AD08, adaptation. The actual Maslov index is twice the total hemisphere degree
of the full component class. -/
theorem cliffordComponentClass_maslov (us : List (EquatorTorusDisc n)) :
    (equatorTorusRelativeMaslov n (cliffordComponentClass us) : ℤ) =
      2 * cliffordTotalDegree us := by
  rw [equatorTorusRelativeMaslov_eq_sum, Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_bool]
  exact add_comm _ _

/-- AD08, adaptation. Precise native endpoint obligation: a sphere coordinate with
zero total disc degree cannot go from an index-one input to an index-zero output.
For a realized pearl trace this follows from constant discs and descending flow. -/
def UntouchedCoordinateMonotonicity (us : List (EquatorTorusDisc n))
    (S T : Finset (Fin n)) : Prop :=
  ∀ j, cliffordCoordinateDegree us j = 0 → j ∈ S → j ∈ T

/-- AD08, adaptation. Every removed Morse coordinate costs at least one unit of
actual hemisphere degree, conditional on the precise untouched-coordinate premise. -/
theorem clifford_removed_card_le_totalDegree (us : List (EquatorTorusDisc n))
    (S T : Finset (Fin n)) (h : UntouchedCoordinateMonotonicity us S T) :
    ((S \ T).card : ℤ) ≤ cliffordTotalDegree us := by
  classical
  have hpos (j : Fin n) (hj : j ∈ S \ T) : 1 ≤ cliffordCoordinateDegree us j := by
    have hn := cliffordCoordinateDegree_nonneg us j
    have hne : cliffordCoordinateDegree us j ≠ 0 := fun hz ↦
      (Finset.mem_sdiff.mp hj).2 (h j hz (Finset.mem_sdiff.mp hj).1)
    omega
  calc
    ((S \ T).card : ℤ) = ∑ _j ∈ S \ T, (1 : ℤ) := by simp
    _ ≤ ∑ j ∈ S \ T, cliffordCoordinateDegree us j :=
      Finset.sum_le_sum fun j hj ↦ hpos j hj
    _ ≤ cliffordTotalDegree us := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun j _ _ ↦ cliffordCoordinateDegree_nonneg us j)

/-- AD08, adaptation. The rigid unary dimension equation and untouched-coordinate
monotonicity exclude all total hemisphere degrees greater than one. -/
theorem cliffordUnary_totalDegree_le_one (us : List (EquatorTorusDisc n))
    (S T : Finset (Fin n)) (h : UntouchedCoordinateMonotonicity us S T)
    (hdim : (T.card : ℤ) + equatorTorusRelativeMaslov n (cliffordComponentClass us) =
      (S.card : ℤ) + 1) : cliffordTotalDegree us ≤ 1 := by
  have hrem := clifford_removed_card_le_totalDegree us S T h
  have hcard : (S.card : ℤ) ≤ ((S \ T).card : ℤ) + (T.card : ℤ) := by
    exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := S) (t := T))
  rw [cliffordComponentClass_maslov] at hdim
  omega

/-- AD08, adaptation. The same precise endpoint condition excludes every unary
Maslov index above two, without assuming a full unary incidence formula. -/
theorem cliffordUnary_maslov_le_two (us : List (EquatorTorusDisc n))
    (S T : Finset (Fin n)) (h : UntouchedCoordinateMonotonicity us S T)
    (hdim : (T.card : ℤ) + equatorTorusRelativeMaslov n (cliffordComponentClass us) =
      (S.card : ℤ) + 1) :
    (equatorTorusRelativeMaslov n (cliffordComponentClass us) : ℤ) ≤ 2 := by
  have hd := cliffordUnary_totalDegree_le_one us S T h hdim
  calc
    (equatorTorusRelativeMaslov n (cliffordComponentClass us) : ℤ) =
        2 * cliffordTotalDegree us := cliffordComponentClass_maslov us
    _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hd (by decide)
    _ = 2 := by ring

/-- AD08, adaptation. A reduced rigid unary list has at most one nonzero disc in
every number of Clifford factors, under the precise endpoint premise. -/
theorem cliffordUnary_length_le_one (us : List (EquatorTorusDisc n))
    (hreduced : ∀ u ∈ us, u.relClass ≠ 0) (S T : Finset (Fin n))
    (h : UntouchedCoordinateMonotonicity us S T)
    (hdim : (T.card : ℤ) + equatorTorusRelativeMaslov n (cliffordComponentClass us) =
      (S.card : ℤ) + 1) : us.length ≤ 1 := by
  have hl := equatorComponents_maslov_lower_bound us hreduced
  have hm := cliffordUnary_maslov_le_two us S T h hdim
  let m : ℤ := equatorTorusRelativeMaslov n (cliffordComponentClass us)
  change 2 * (us.length : ℤ) ≤ m at hl
  change m ≤ 2 at hm
  omega

/-- AD08, adaptation. Every nonempty reduced rigid unary component list is a single
actual hemisphere removing its active Morse coordinate. The only additional premise
is the displayed untouched-coordinate endpoint monotonicity for that actual list. -/
theorem cliffordUnary_nonempty_classification (us : List (EquatorTorusDisc n))
    (hreduced : ∀ u ∈ us, u.relClass ≠ 0) (hne : us ≠ []) (S T : Finset (Fin n))
    (h : UntouchedCoordinateMonotonicity us S T)
    (hdim : (T.card : ℤ) + equatorTorusRelativeMaslov n (cliffordComponentClass us) =
      (S.card : ℤ) + 1) :
    ∃ (u : EquatorTorusDisc n) (v : Fin n × Bool),
      us = [u] ∧ u.relClass = hemisphereClass v ∧ v.1 ∈ S ∧ T = S.erase v.1 := by
  classical
  have hl := cliffordUnary_length_le_one us hreduced S T h hdim
  obtain ⟨u, rfl⟩ : ∃ u, us = [u] := by
    cases us with
    | nil => exact (hne rfl).elim
    | cons u tail =>
      have he : tail = [] := List.length_eq_zero_iff.mp
        (by simp only [List.length_cons] at hl; omega)
      exact ⟨u, by rw [he]⟩
  have hm := cliffordUnary_maslov_le_two [u] S T h hdim
  have hp := equatorDisc_two_le_maslov u (hreduced u (by simp))
  have he : cliffordComponentClass [u] = u.relClass := by simp [cliffordComponentClass]
  rw [he] at hm hdim
  let m : ℤ := equatorTorusRelativeMaslov n u.relClass
  change m ≤ 2 at hm
  change 2 ≤ m at hp
  change (T.card : ℤ) + m = (S.card : ℤ) + 1 at hdim
  have hmu' : m = 2 := by omega
  have hmu : (equatorTorusRelativeMaslov n u.relClass : ℤ) = 2 := hmu'
  obtain ⟨v, hv⟩ := u.maslov_eq_two_iff.mp hmu
  have hsub : S.erase v.1 ⊆ T := by
    intro j hj
    apply h j _ (Finset.mem_erase.mp hj).2
    have hji := (Finset.mem_erase.mp hj).1
    simp only [cliffordCoordinateDegree, he, hv]
    erw [torusHemisphereDegree_hemisphereClass, torusHemisphereDegree_hemisphereClass]
    simp [Prod.ext_iff, hji]
  have hcard : T.card + 1 = S.card := by omega
  have hi : v.1 ∈ S := by
    by_contra hi
    rw [Finset.erase_eq_of_notMem hi] at hsub
    have hc := Finset.card_le_card hsub
    omega
  refine ⟨u, v, rfl, hv, hi, (Finset.eq_of_subset_of_card_le hsub ?_).symm⟩
  rw [Finset.card_erase_of_mem hi]
  omega

end JainFirst.PaperFaithful.Pearl2
