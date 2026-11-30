module

public import JainFirst.NativeInterface.V2.AffineSewingCoordinates
public import JainFirst.NativeInterface.V2.TrackedCornerPlumbing
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.StableExtraction3Automorphisms
import all JainFirst.Floer.Disc
import all JainFirst.Floer.Polygon

/-!
# Ordered affine sewing at an arbitrary input

Rotate each component output to infinity. Place the child's first mark at
the parent seam and its remaining finite marks inside the next parent gap.
The input bijection is the ordered splice used by edge contraction.
-/

open Complex Function Metric Set

public noncomputable section

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

open Floer EdgeContraction

set_option backward.isDefEq.respectTransparency false

variable {p c : ℕ}

/-- Finite coordinates of a domain in the frame of its output. -/
@[expose] def finiteCoordinate (d : Domain p) (i : Fin p) : ℝ :=
  boundaryCayleyCoordinate (d.angle i.succ - d.angle 0)

private theorem angle_gap_mem (d : Domain p) (i : Fin p) :
    d.angle i.succ - d.angle 0 ∈ Ioo 0 (2 * Real.pi) :=
  ⟨sub_pos.mpr (d.ordered (Fin.succ_pos i)),
    (sub_le_self _ (d.angle_nonneg 0)).trans_lt (d.angle_lt _)⟩

theorem coordinate_strictMono (d : Domain p) : StrictMono (finiteCoordinate d) := by
  intro i j hij
  exact strictMonoOn_boundaryCayleyCoordinate (angle_gap_mem d i) (angle_gap_mem d j)
    (sub_lt_sub_right (d.ordered (Fin.succ_lt_succ_iff.mpr hij)) _)

private theorem output_norm (d : Domain p) : ‖d.puncture 0‖ = 1 := by
  have h := d.puncture_mem_discBoundary 0
  rwa [discBoundary, mem_sphere_zero_iff_norm] at h

/-- The disc rotation putting the inherited output at infinity. -/
def outputFrame (d : Domain p) : DiscAutomorphism :=
  (StableExtraction.rotationDisc (d.puncture 0) (output_norm d)).symm

theorem outputFrame_output (d : Domain p) : (outputFrame d).toFun (d.puncture 0) = 1 := by
  unfold outputFrame DiscAutomorphism.symm StableExtraction.rotationDisc
  apply inv_mul_cancel₀
  intro hz
  have h := output_norm d
  rw [hz, norm_zero] at h
  exact zero_ne_one h

theorem outputFrame_input (d : Domain p) (i : Fin p) :
    (outputFrame d).toFun (d.puncture i.succ) = realBoundaryPoint (finiteCoordinate d i) := by
  change (d.puncture 0)⁻¹ * d.puncture i.succ = realBoundaryPoint (finiteCoordinate d i)
  rw [show (d.puncture 0)⁻¹ * d.puncture i.succ = d.puncture i.succ / d.puncture 0 by
    rw [div_eq_mul_inv, mul_comm]]
  change phase (d.angle i.succ) / phase (d.angle 0) = _
  rw [← phase_sub]
  exact phase_eq_cayley (angle_gap_mem d i)

private def nextGap (d : Domain p) (a : Fin p) : ℝ :=
  if h : a.val + 1 < p then finiteCoordinate d ⟨a.val + 1, h⟩ - finiteCoordinate d a else 1

private theorem nextGap_pos (d : Domain p) (a : Fin p) : 0 < nextGap d a := by
  unfold nextGap
  split
  · exact sub_pos.mpr (coordinate_strictMono d (Nat.lt_succ_self _))
  · exact one_pos

private def first (hc : 1 ≤ c) : Fin c := ⟨0, hc⟩
private def last (hc : 1 ≤ c) : Fin c := ⟨c - 1, by omega⟩

private def width (e : Domain c) (hc : 1 ≤ c) : ℝ :=
  finiteCoordinate e (last hc) - finiteCoordinate e (first hc)

private theorem width_nonneg (e : Domain c) (hc : 1 ≤ c) : 0 ≤ width e hc :=
  sub_nonneg.mpr ((coordinate_strictMono e).monotone (Nat.zero_le _))

/-- The child's finite marks fit inside the parent's next gap. -/
def childAffine (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c) (r : ℝ) (hr : 0 < r) :
    BoundaryAffine where
  scale := (2 * r) * nextGap d a / (nextGap d a + width e hc)
  scale_pos := div_pos (mul_pos (mul_pos (by norm_num) hr) (nextGap_pos d a))
    (add_pos_of_pos_of_nonneg (nextGap_pos d a) (width_nonneg e hc))
  offset := finiteCoordinate d a - ((2 * r) * nextGap d a / (nextGap d a + width e hc)) * finiteCoordinate e (first hc)

/-- The child disc gauge into the common output frame. -/
def childGauge (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c) (r : ℝ) (hr : 0 < r) :
    DiscAutomorphism :=
  (outputFrame e).trans (childAffine d e a hc r hr).gauge

theorem childGauge_output (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c) (r : ℝ) (hr : 0 < r) :
    (childGauge d e a hc r hr).toFun (e.puncture 0) = 1 := by
  change (childAffine d e a hc r hr).gauge.toFun ((outputFrame e).toFun (e.puncture 0)) = 1
  rw [outputFrame_output, BoundaryAffine.gauge_one]

theorem childAffine_first (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c) (r : ℝ) (hr : 0 < r) :
    (childAffine d e a hc r hr).apply (finiteCoordinate e ⟨0, hc⟩) = finiteCoordinate d a := by
  unfold childAffine BoundaryAffine.apply first
  ring

private theorem child_before_next (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c) {r : ℝ}
    (hr : 0 < r) (hr' : r < 1 / 2) (j : Fin c) :
    (childAffine d e a hc r hr).apply (finiteCoordinate e j) < finiteCoordinate d a + nextGap d a := by
  let f := childAffine d e a hc r hr
  have hs := f.scale_pos
  have hY : finiteCoordinate e j - finiteCoordinate e (first hc) ≤ width e hc := by
    unfold width
    apply sub_le_sub_right
    exact (coordinate_strictMono e).monotone (show j.val ≤ (last hc).val by
      have hj := j.isLt
      change j.val ≤ c - 1
      omega)
  have hden : nextGap d a + width e hc ≠ 0 :=
    (add_pos_of_pos_of_nonneg (nextGap_pos d a) (width_nonneg e hc)).ne'
  have hEq : f.scale * (nextGap d a + width e hc) = (2 * r) * nextGap d a := div_mul_cancel₀ _ hden
  have hLt := mul_lt_of_lt_one_left (nextGap_pos d a) (show 2 * r < 1 by linarith)
  have hScale := mul_le_mul_of_nonneg_left (hY.trans (le_add_of_nonneg_left (nextGap_pos d a).le)) hs.le
  have hh : f.apply (finiteCoordinate e j) =
      finiteCoordinate d a + f.scale * (finiteCoordinate e j - finiteCoordinate e (first hc)) := by
    unfold f childAffine BoundaryAffine.apply
    ring
  rw [hh]
  nlinarith

private theorem previous_before_child (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c) {r : ℝ}
    (hr : 0 < r) {i : Fin p} (hi : i < a) (j : Fin c) :
    finiteCoordinate d i < (childAffine d e a hc r hr).apply (finiteCoordinate e j) := by
  have h := (childAffine d e a hc r hr).strictMono_apply.monotone
    ((coordinate_strictMono e).monotone (show first hc ≤ j from Nat.zero_le _))
  dsimp only [first] at h
  rw [childAffine_first] at h
  exact ((coordinate_strictMono d) hi).trans_le h

private theorem child_before_later (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c) {r : ℝ}
    (hr : 0 < r) (hr' : r < 1 / 2) {i : Fin p} (hi : a < i) (j : Fin c) :
    (childAffine d e a hc r hr).apply (finiteCoordinate e j) < finiteCoordinate d i := by
  have hn : a.val + 1 < p := (Nat.succ_le_of_lt hi).trans_lt i.isLt
  let next : Fin p := ⟨a.val + 1, hn⟩
  have hCoord : finiteCoordinate d next ≤ finiteCoordinate d i :=
    (coordinate_strictMono d).monotone (Nat.succ_le_of_lt hi)
  have hLt := child_before_next d e a hc hr hr' j
  rw [nextGap, dite_eq_left hn] at hLt
  change _ < finiteCoordinate d a + (finiteCoordinate d next - finiteCoordinate d a) at hLt
  linarith

private def sourceMark (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c) (r : ℝ) (hr : 0 < r) :
    ({i : Fin p // i ≠ a} ⊕ Fin c) → ℝ :=
  Sum.elim (finiteCoordinate d ∘ Subtype.val) ((childAffine d e a hc r hr).apply ∘ finiteCoordinate e)

/-- The exact finite marks of the merger, indexed by the ordered flag splice. -/
def mergedCoordinate (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c) (r : ℝ) (hr : 0 < r) :
    Fin (p + c - 1) → ℝ :=
  sourceMark d e a hc r hr ∘ (spliceInputEquiv a hc).symm

private theorem sourceMark_lt (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c) (r : ℝ)
    (hr : 0 < r) (hr' : r < 1 / 2) (x y : {i : Fin p // i ≠ a} ⊕ Fin c)
    (h : spliceInput a hc x < spliceInput a hc y) :
    sourceMark d e a hc r hr x < sourceMark d e a hc r hr y := by
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      change finiteCoordinate d x.val < finiteCoordinate d y.val
      apply coordinate_strictMono
      change (spliceInput a hc (.inl x)).val < (spliceInput a hc (.inl y)).val at h
      simp only [spliceInput_parent_val] at h
      exact (DomainTree.spliceParentIndex_strictMono hc).lt_iff_lt.mp h
    | inr y =>
      apply previous_before_child d e a hc hr
      have hy := y.isLt
      change (spliceInput a hc (.inl x)).val < (spliceInput a hc (.inr y)).val at h
      simp only [spliceInput_parent_val, spliceInput_child_val, spliceParentIndex] at h
      have hx : x.val.val ≠ a.val := fun he ↦ x.property (Fin.ext he)
      split_ifs at h <;> omega
  | inr x =>
    cases y with
    | inl y =>
      apply child_before_later d e a hc hr hr'
      change (spliceInput a hc (.inr x)).val < (spliceInput a hc (.inl y)).val at h
      simp only [spliceInput_parent_val, spliceInput_child_val, spliceParentIndex] at h
      have hy : y.val.val ≠ a.val := fun he ↦ y.property (Fin.ext he)
      split_ifs at h <;> omega
    | inr y =>
      apply (childAffine d e a hc r hr).strictMono_apply
      apply coordinate_strictMono
      change (spliceInput a hc (.inr x)).val < (spliceInput a hc (.inr y)).val at h
      simp only [spliceInput_child_val] at h
      change x.val < y.val
      omega

theorem mergedCoordinate_strictMono (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c) (r : ℝ)
    (hr : 0 < r) (hr' : r < 1 / 2) : StrictMono (mergedCoordinate d e a hc r hr) := by
  intro i j hij
  let E := spliceInputEquiv a hc
  change sourceMark d e a hc r hr (E.symm i) < sourceMark d e a hc r hr (E.symm j)
  apply sourceMark_lt d e a hc r hr hr'
  change E (E.symm i) < E (E.symm j)
  simpa only [Equiv.apply_symm_apply] using hij

private def ofCoordinates {n : ℕ} (xs : Fin n → ℝ) (h : StrictMono xs) : Domain n :=
  match n with
  | 0 =>
      { angle := fun _ ↦ 0
        angle_nonneg := fun _ ↦ le_rfl
        angle_lt := fun _ ↦ Real.two_pi_pos
        ordered := by
          intro i j hij
          have hi := i.isLt
          have hj := j.isLt
          change i.val < j.val at hij
          omega }
  | n + 1 => (⟨xs, h⟩ : RealBoundaryMarks n).domain

private theorem ofCoordinates_puncture {n : ℕ} (xs : Fin n → ℝ) (h : StrictMono xs) (i : Fin n) :
    (ofCoordinates xs h).puncture i.succ = realBoundaryPoint (xs i) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => exact (⟨xs, h⟩ : RealBoundaryMarks n).puncture_succ i

/-- The actual marked domain after sewing this input. -/
def mergedDomain (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) : Domain (p + c - 1) :=
  ofCoordinates (mergedCoordinate d e a hc r hr) (mergedCoordinate_strictMono d e a hc r hr hr')

private theorem ofCoordinates_output {n : ℕ} (xs : Fin n → ℝ) (h : StrictMono xs) :
    (ofCoordinates xs h).puncture 0 = 1 := by
  cases n with
  | zero =>
    change Complex.exp ((0 : ℂ) * I) = 1
    simp
  | succ n => exact (⟨xs, h⟩ : RealBoundaryMarks n).puncture_zero

theorem mergedDomain_output (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) : (mergedDomain d e a hc r hr hr').puncture 0 = 1 :=
  ofCoordinates_output _ _

theorem mergedDomain_parent_input (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (i : {i : Fin p // i ≠ a}) :
    (mergedDomain d e a hc r hr hr').puncture (spliceInput a hc (.inl i)).succ =
      (outputFrame d).toFun (d.puncture i.val.succ) := by
  rw [mergedDomain, ofCoordinates_puncture, outputFrame_input]
  change realBoundaryPoint
    (sourceMark d e a hc r hr ((spliceInputEquiv a hc).symm ((spliceInputEquiv a hc) (.inl i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem mergedDomain_child_input (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (i : Fin c) :
    (mergedDomain d e a hc r hr hr').puncture (spliceInput a hc (.inr i)).succ =
      (childGauge d e a hc r hr).toFun (e.puncture i.succ) := by
  rw [mergedDomain, ofCoordinates_puncture]
  change realBoundaryPoint
    (sourceMark d e a hc r hr ((spliceInputEquiv a hc).symm ((spliceInputEquiv a hc) (.inr i)))) =
      (childAffine d e a hc r hr).gauge.toFun ((outputFrame e).toFun (e.puncture i.succ))
  rw [Equiv.symm_apply_apply, outputFrame_input, BoundaryAffine.gauge_real]
  rfl

end JainFirst.NativeInterface.V2.MarkedAffineSplice

