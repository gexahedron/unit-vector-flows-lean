module

public import JainFirst.DiscBoundaryExpansionBoundary
import all JainFirst.DiscBoundaryExpansionBoundary
import all JainFirst.Floer.Polygon

/-!
The original and expanded boundary gaps partition their respective punctured
circles. The explicit side maps therefore give the full boundary image and
injectivity on the whole boundary.
-/

public noncomputable section

open Complex Function Metric Set
open scoped BigOperators Topology

namespace JainFirst.DiscBoundaryExpansion

open Floer

set_option backward.isDefEq.respectTransparency false

private def phase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * I)

private theorem phase_periodic : Periodic phase (2 * Real.pi) :=
  fun t ↦ congrArg Subtype.val (Circle.exp_add_two_pi t)

private theorem phase_image_window (x : ℝ) :
    phase '' Ico x (x + 2 * Real.pi) = discBoundary := by
  have hrange : range phase = discBoundary := Complex.range_exp_mul_I
  rw [← hrange]
  refine Set.Subset.antisymm (image_subset_range _ _) ?_
  rintro _ ⟨t, rfl⟩
  obtain ⟨u, hu, he⟩ := phase_periodic.exists_mem_Ico Real.two_pi_pos t x
  exact ⟨u, hu, he.symm⟩

private theorem phase_injOn_Ico {a b : ℝ} (h : b - a ≤ 2 * Real.pi) : InjOn phase (Ico a b) :=
  fun _ hx _ hy he ↦ Circle.exp_injOn_Ico h hx hy (Subtype.ext he)

private def cyclicGap {n : ℕ} (A B : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : Set ℝ :=
  Ioo (if i.val = 0 then B (Fin.last n) - 2 * Real.pi else B (previousIndex i)) (A i)

private def liftedGap {n : ℕ} (A B : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : Set ℝ :=
  if i.val = 0 then Ioo (B (Fin.last n)) (A 0 + 2 * Real.pi) else Ioo (B (previousIndex i)) (A i)

private theorem image_cyclicGap_eq_lifted {n : ℕ} (A B : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    phase '' cyclicGap A B i = phase '' liftedGap A B i := by
  by_cases hi : i.val = 0
  · have he : i = 0 := Fin.ext hi
    subst i
    change phase '' Ioo (B (Fin.last n) - 2 * Real.pi) (A 0) =
      phase '' Ioo (B (Fin.last n)) (A 0 + 2 * Real.pi)
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t + 2 * Real.pi, ⟨by linarith [ht.1], by linarith [ht.2]⟩, phase_periodic t⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t - 2 * Real.pi, ⟨by linarith [ht.1], by linarith [ht.2]⟩, phase_periodic.sub_eq t⟩
  · rw [cyclicGap, liftedGap, ite_eq_right hi, ite_eq_right hi]

private theorem monotone_endpoints {n : ℕ} {A B : Fin (n + 1) → ℝ}
    (hwidth : ∀ i, A i ≤ B i) (hord : ∀ ⦃i j⦄, i < j → B i < A j) :
    Monotone A ∧ Monotone B := by
  constructor
  · intro i j hij
    rcases lt_or_eq_of_le hij with h | rfl
    · exact (hwidth i).trans (hord h).le
    · exact le_rfl
  · intro i j hij
    rcases lt_or_eq_of_le hij with h | rfl
    · exact (hord h).le.trans (hwidth j)
    · exact le_rfl

private theorem interval_subset_window {n : ℕ} {A B : Fin (n + 1) → ℝ}
    (hA : Monotone A) (hB : Monotone B) (hwrap : B (Fin.last n) < A 0 + 2 * Real.pi)
    (i : Fin (n + 1)) : Icc (A i) (B i) ⊆ Ico (A 0) (A 0 + 2 * Real.pi) :=
  fun _ ht ↦ ⟨(hA (Fin.zero_le i)).trans ht.1, (ht.2.trans (hB (Fin.le_last i))).trans_lt hwrap⟩

private theorem liftedGap_subset_window {n : ℕ} {A B : Fin (n + 1) → ℝ}
    (hwidth : ∀ i, A i ≤ B i) (hA : Monotone A) (hB : Monotone B)
    (hwrap : B (Fin.last n) < A 0 + 2 * Real.pi)
    (i : Fin (n + 1)) : liftedGap A B i ⊆ Ico (A 0) (A 0 + 2 * Real.pi) := by
  intro t ht
  by_cases hi : i.val = 0
  · rw [liftedGap, ite_eq_left hi] at ht
    exact ⟨(hwidth 0).trans ((hB (Fin.zero_le _)).trans ht.1.le), ht.2⟩
  · rw [liftedGap, ite_eq_right hi] at ht
    refine ⟨(hA (Fin.zero_le _)).trans ((hwidth _).trans ht.1.le), ?_⟩
    exact ht.2.trans_le ((hwidth i).trans (hB (Fin.le_last i))) |>.trans hwrap

private theorem le_previousIndex {n : ℕ} {i j : Fin (n + 1)} (h : j < i) : j ≤ previousIndex i := by
  change j.val ≤ i.val - 1
  exact Nat.le_sub_one_of_lt h

private theorem realGap_partition {n : ℕ} (A B : Fin (n + 1) → ℝ)
    (hwidth : ∀ i, A i ≤ B i) (hord : ∀ ⦃i j⦄, i < j → B i < A j)
    (hwrap : B (Fin.last n) < A 0 + 2 * Real.pi) :
    (⋃ i, liftedGap A B i) = Ico (A 0) (A 0 + 2 * Real.pi) \ ⋃ i, Icc (A i) (B i) := by
  obtain ⟨hA, hB⟩ := monotone_endpoints hwidth hord
  ext t
  constructor
  · intro ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp ht
    refine ⟨liftedGap_subset_window hwidth hA hB hwrap i hi, ?_⟩
    rintro hj
    obtain ⟨j, hj⟩ := mem_iUnion.mp hj
    by_cases hi0 : i.val = 0
    · rw [liftedGap, ite_eq_left hi0] at hi
      exact (not_lt_of_ge (hj.2.trans (hB (Fin.le_last j)))) hi.1
    · rw [liftedGap, ite_eq_right hi0] at hi
      by_cases hjlt : j < i
      · exact (not_lt_of_ge (hj.2.trans (hB (le_previousIndex hjlt)))) hi.1
      · exact (not_lt_of_ge ((hA (le_of_not_gt hjlt)).trans hj.1)) hi.2
  · rintro ⟨ht, havoid⟩
    let S := Finset.univ.filter (fun i : Fin (n + 1) ↦ t < A i)
    by_cases hS : S.Nonempty
    · let i := S.min' hS
      have hi : t < A i := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
      have hi0 : i.val ≠ 0 := by
        intro hv
        have he : i = 0 := Fin.ext hv
        exact (not_lt_of_ge ht.1) (he ▸ hi)
      have hp : A (previousIndex i) ≤ t := by
        by_contra! h
        have hm : previousIndex i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        exact (not_le_of_gt (previousIndex_lt hi0)) (Finset.min'_le S _ hm)
      have hlt : B (previousIndex i) < t := by
        by_contra! h
        exact havoid (mem_iUnion.mpr ⟨previousIndex i, hp, h⟩)
      refine mem_iUnion.mpr ⟨i, ?_⟩
      rw [liftedGap, ite_eq_right hi0]
      exact ⟨hlt, hi⟩
    · have hl : A (Fin.last n) ≤ t := by
        by_contra! h
        exact hS ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      have hlt : B (Fin.last n) < t := by
        by_contra! h
        exact havoid (mem_iUnion.mpr ⟨Fin.last n, hl, h⟩)
      exact mem_iUnion.mpr ⟨0, hlt, ht.2⟩

private theorem liftedGap_disjoint {n : ℕ} (A B : Fin (n + 1) → ℝ)
    (hwidth : ∀ i, A i ≤ B i) (hord : ∀ ⦃i j⦄, i < j → B i < A j) :
    Pairwise fun i j ↦ Disjoint (liftedGap A B i) (liftedGap A B j) := by
  obtain ⟨_, hB⟩ := monotone_endpoints hwidth hord
  intro i j hij
  rw [Set.disjoint_left]
  intro t hi hj
  by_cases hi0 : i.val = 0
  · by_cases hj0 : j.val = 0
    · exact hij (Fin.ext (hi0.trans hj0.symm))
    · rw [liftedGap, ite_eq_left hi0] at hi
      rw [liftedGap, ite_eq_right hj0] at hj
      exact (not_lt_of_ge ((hj.2.le.trans (hwidth j)).trans (hB (Fin.le_last j)))) hi.1
  · by_cases hj0 : j.val = 0
    · rw [liftedGap, ite_eq_right hi0] at hi
      rw [liftedGap, ite_eq_left hj0] at hj
      exact (not_lt_of_ge ((hi.2.le.trans (hwidth i)).trans (hB (Fin.le_last i)))) hj.1
    · rw [liftedGap, ite_eq_right hi0] at hi
      rw [liftedGap, ite_eq_right hj0] at hj
      rcases lt_or_gt_of_ne hij with h | h
      · exact (not_lt_of_ge ((hi.2.le.trans (hwidth i)).trans (hB (le_previousIndex h)))) hj.1
      · exact (not_lt_of_ge ((hj.2.le.trans (hwidth j)).trans (hB (le_previousIndex h)))) hi.1

private theorem circle_gap_partition {n : ℕ} (A B : Fin (n + 1) → ℝ)
    (hwidth : ∀ i, A i ≤ B i) (hord : ∀ ⦃i j⦄, i < j → B i < A j)
    (hwrap : B (Fin.last n) < A 0 + 2 * Real.pi) :
    (⋃ i, phase '' cyclicGap A B i) = discBoundary \ ⋃ i, phase '' Icc (A i) (B i) := by
  obtain ⟨hA, hB⟩ := monotone_endpoints hwidth hord
  have hlen : A 0 + 2 * Real.pi - A 0 ≤ 2 * Real.pi := by linarith
  have hsub : (⋃ i, Icc (A i) (B i)) ⊆ Ico (A 0) (A 0 + 2 * Real.pi) :=
    iUnion_subset (interval_subset_window hA hB hwrap)
  calc
    (⋃ i, phase '' cyclicGap A B i) = phase '' (⋃ i, liftedGap A B i) := by
      rw [Set.image_iUnion]
      exact iUnion_congr (image_cyclicGap_eq_lifted A B)
    _ = phase '' (Ico (A 0) (A 0 + 2 * Real.pi) \ ⋃ i, Icc (A i) (B i)) := by
      rw [realGap_partition A B hwidth hord hwrap]
    _ = discBoundary \ ⋃ i, phase '' Icc (A i) (B i) := by
      rw [(phase_injOn_Ico hlen).image_sdiff_subset hsub, phase_image_window, Set.image_iUnion]

private theorem circle_gap_disjoint {n : ℕ} (A B : Fin (n + 1) → ℝ)
    (hwidth : ∀ i, A i ≤ B i) (hord : ∀ ⦃i j⦄, i < j → B i < A j)
    (hwrap : B (Fin.last n) < A 0 + 2 * Real.pi) :
    Pairwise fun i j ↦ Disjoint (phase '' cyclicGap A B i) (phase '' cyclicGap A B j) := by
  obtain ⟨hA, hB⟩ := monotone_endpoints hwidth hord
  have hlen : A 0 + 2 * Real.pi - A 0 ≤ 2 * Real.pi := by linarith
  intro i j hij
  rw [image_cyclicGap_eq_lifted A B i, image_cyclicGap_eq_lifted A B j]
  exact (liftedGap_disjoint A B hwidth hord hij).image (phase_injOn_Ico hlen)
    (liftedGap_subset_window hwidth hA hB hwrap i) (liftedGap_subset_window hwidth hA hB hwrap j)

/-- The closed arc at a puncture in the explicit compactification. -/
def expandedEndArc {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) : Set ℂ :=
  (fun t : ℝ ↦ Complex.exp ((t : ℂ) * I)) '' Icc (beginAngle d i) (endAngle d i)

/-- The open gap indexed by the corresponding original side. -/
def expandedSideGap {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) : Set ℂ :=
  (fun t : ℝ ↦ Complex.exp ((t : ℂ) * I)) '' Ioo (expandedSideLowerAngle d i) (beginAngle d i)

private theorem expanded_wrap {n : ℕ} (d : PolygonDomain n) :
    endAngle d (Fin.last n) < beginAngle d 0 + 2 * Real.pi := by
  linarith [(angleRange d (Fin.last n)).2.2, (angleRange d 0).1]

/-- The unpunctured original boundary is exhausted by the indexed open
sides, including the wrapped output side. -/
theorem originalSides_partition {n : ℕ} (d : PolygonDomain n) :
    (⋃ i, d.side i) = d.surface ∩ discBoundary := by
  have hwrap : d.angle (Fin.last n) < d.angle 0 + 2 * Real.pi := by
    linarith [d.angle_nonneg 0, d.angle_lt (Fin.last n)]
  have h := circle_gap_partition d.angle d.angle (fun _ ↦ le_rfl) d.ordered hwrap
  change (⋃ i, d.side i) = discBoundary \ ⋃ i, phase '' Icc (d.angle i) (d.angle i) at h
  have hp : (⋃ i, phase '' Icc (d.angle i) (d.angle i)) = range d.puncture := by
    ext z
    simp only [Set.mem_iUnion, Icc_self, image_singleton, mem_singleton_iff, mem_range, phase,
      PolygonDomain.puncture, eq_comm]
  rw [h, hp]
  ext z
  constructor
  · rintro ⟨hz, hz'⟩
    exact ⟨⟨sphere_subset_closedBall hz, hz'⟩, hz⟩
  · rintro ⟨hz, hz'⟩
    exact ⟨hz', hz.2⟩

/-- The complementary open gaps exhaust the circle off the closed end arcs. -/
theorem expandedSideGap_partition {n : ℕ} (d : PolygonDomain n) :
    (⋃ i, expandedSideGap d i) = discBoundary \ ⋃ i, expandedEndArc d i :=
  circle_gap_partition (beginAngle d) (endAngle d) (fun i ↦ (angleRange d i).2.1.le)
    (fun {_ _} h ↦ endAngle_lt_beginAngle d h) (expanded_wrap d)

theorem expandedSideGap_separated {n : ℕ} (d : PolygonDomain n) :
    Pairwise fun i j ↦ Disjoint (expandedSideGap d i) (expandedSideGap d j) :=
  circle_gap_disjoint (beginAngle d) (endAngle d) (fun i ↦ (angleRange d i).2.1.le)
    (fun {_ _} h ↦ endAngle_lt_beginAngle d h) (expanded_wrap d)

/-- The actual boundary image is the complement of the closed arcs replacing
the punctures. -/
theorem expandPoint_image_boundary {n : ℕ} (d : PolygonDomain n) :
    expandPoint d '' (d.surface ∩ discBoundary) = discBoundary \ ⋃ i, expandedEndArc d i := by
  rw [← originalSides_partition d, Set.image_iUnion, ← expandedSideGap_partition d]
  exact iUnion_congr (expandPoint_image_side d)

private theorem expanded_gap_width_le_two_pi {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) :
    beginAngle d i - expandedSideLowerAngle d i ≤ 2 * Real.pi := by
  by_cases hi : i.val = 0
  · rw [expandedSideLowerAngle, ite_eq_left hi]
    have h : beginAngle d i ≤ endAngle d (Fin.last n) := by
      rcases lt_or_eq_of_le (Fin.le_last i) with hl | hl
      · exact ((angleRange d i).2.1.trans (endAngle_lt_beginAngle d hl)).le.trans
          (angleRange d (Fin.last n)).2.1.le
      · rw [hl]
        exact (angleRange d (Fin.last n)).2.1.le
    linarith
  · rw [expandedSideLowerAngle, ite_eq_right hi]
    linarith [(angleRange d i).2.1, (angleRange d i).2.2,
      (angleRange d (previousIndex i)).1, (angleRange d (previousIndex i)).2.1]

private theorem expandPoint_injOn_side {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) :
    InjOn (expandPoint d) (d.side i) := by
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ h
  have he : phase (sideLift d i s) = phase (sideLift d i t) :=
    (expandPoint_on_side_angle d i hs).symm.trans (h.trans (expandPoint_on_side_angle d i ht))
  have hfit {u : ℝ} (hu : u ∈ Ioo (sideLowerAngle d i) (d.angle i)) :
      sideLift d i u ∈ Ico (expandedSideLowerAngle d i) (beginAngle d i) := by
    have hmem := mem_image_of_mem (sideLift d i) hu
    rw [sideLift_image d i] at hmem
    exact Ioo_subset_Ico_self hmem
  have hl := phase_injOn_Ico (expanded_gap_width_le_two_pi d i) (hfit hs) (hfit ht) he
  have he' : s = t := by unfold sideLift at hl; linarith
  rw [he']

/-- Distinct points on the original punctured boundary have distinct images. -/
theorem expandPoint_injOn_boundary {n : ℕ} (d : PolygonDomain n) :
    InjOn (expandPoint d) (d.surface ∩ discBoundary) := by
  intro x hx y hy he
  rw [← originalSides_partition d, Set.mem_iUnion] at hx hy
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  by_cases hij : i = j
  · subst j
    exact expandPoint_injOn_side d i hi hj he
  · have hix : expandPoint d x ∈ expandedSideGap d i := by
      unfold expandedSideGap
      rw [← expandPoint_image_side d i]
      exact mem_image_of_mem (expandPoint d) hi
    have hjy : expandPoint d y ∈ expandedSideGap d j := by
      unfold expandedSideGap
      rw [← expandPoint_image_side d j]
      exact mem_image_of_mem (expandPoint d) hj
    exact (Set.disjoint_left.mp (expandedSideGap_separated d hij) hix (he.symm ▸ hjy)).elim

end JainFirst.DiscBoundaryExpansion
