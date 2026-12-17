module

public import JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.Floer.Polygon

/-!
# Coordinates preserved by the ordered splice

The first point of a child block is the old seam. This preserves the next
gap at every surviving parent input. The first parent point stays fixed.
Only surgery at the last input changes the width of the real marks.
-/

open Function Set

public noncomputable section

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

open EdgeContraction

set_option backward.isDefEq.respectTransparency false

variable {p c : ℕ}

/-- The gap at an input, with a unit reference interval at the last input. -/
def inputGap (d : Domain p) (i : Fin p) : ℝ := nextGap d i

/-- Width of the finite marks in their output frame. -/
def inputWidth (d : Domain p) (hp : 1 ≤ p) : ℝ := width d hp

theorem inputGap_pos (d : Domain p) (i : Fin p) : 0 < inputGap d i := nextGap_pos d i

theorem inputWidth_nonneg (d : Domain p) (hp : 1 ≤ p) : 0 ≤ inputWidth d hp := width_nonneg d hp

theorem childAffine_scale_eq (d : Domain p) (e : Domain c) (i : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) :
    (childAffine d e i hc r hr).scale = (2 * r) * inputGap d i / (inputGap d i + inputWidth e hc) := by
  unfold childAffine inputGap inputWidth
  rfl

private theorem ofCoordinates_finiteCoordinate {n : ℕ} (xs : Fin n → ℝ) (h : StrictMono xs)
    (i : Fin n) : finiteCoordinate (ofCoordinates xs h) i = xs i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    change boundaryCayleyCoordinate (boundaryCayleyAngle (xs i) - 0) = xs i
    rw [sub_zero, boundaryCayleyCoordinate_angle]

theorem finiteCoordinate_mergedDomain (d : Domain p) (e : Domain c) (b : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (j : Fin (p + c - 1)) :
    finiteCoordinate (mergedDomain d e b hc r hr hr') j = mergedCoordinate d e b hc r hr j :=
  ofCoordinates_finiteCoordinate _ _ j

theorem finiteCoordinate_merged_parent (d : Domain p) (e : Domain c) (b : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (i : {i : Fin p // i ≠ b}) :
    finiteCoordinate (mergedDomain d e b hc r hr hr') (spliceInput b hc (.inl i)) =
      finiteCoordinate d i.val := by
  rw [finiteCoordinate_mergedDomain]
  change sourceMark d e b hc r hr ((spliceInputEquiv b hc).symm ((spliceInputEquiv b hc) (.inl i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem finiteCoordinate_merged_child (d : Domain p) (e : Domain c) (b : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (i : Fin c) :
    finiteCoordinate (mergedDomain d e b hc r hr hr') (spliceInput b hc (.inr i)) =
      (childAffine d e b hc r hr).apply (finiteCoordinate e i) := by
  rw [finiteCoordinate_mergedDomain]
  change sourceMark d e b hc r hr ((spliceInputEquiv b hc).symm ((spliceInputEquiv b hc) (.inr i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem merged_child_first (d : Domain p) (e : Domain c) (b : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) :
    finiteCoordinate (mergedDomain d e b hc r hr hr') (spliceInput b hc (.inr ⟨0, hc⟩)) =
      finiteCoordinate d b :=
  (finiteCoordinate_merged_child d e b hc r hr hr' _).trans (childAffine_first d e b hc r hr)

theorem finiteCoordinate_merged_first (d : Domain p) (e : Domain c) (b : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) {i : Fin (p + c - 1)} {j : Fin p}
    (hi : i.val = 0) (hj : j.val = 0) :
    finiteCoordinate (mergedDomain d e b hc r hr hr') i = finiteCoordinate d j := by
  by_cases hb : j = b
  · have he : i = spliceInput b hc (.inr ⟨0, hc⟩) := by
      apply Fin.ext
      rw [spliceInput_child_val, hi, ← hb, hj]
      rfl
    rw [he, merged_child_first, hb]
  · have he : i = spliceInput b hc (.inl ⟨j, hb⟩) := by
      apply Fin.ext
      have hlt : j.val < b.val := by
        have hne : j.val ≠ b.val := fun hv ↦ hb (Fin.ext hv)
        omega
      rw [spliceInput_parent_val, spliceParentIndex, ite_eq_left hlt, hi, hj]
    rw [he, finiteCoordinate_merged_parent]

private theorem nextSource_mergedCoordinate (d : Domain p) (e : Domain c) (b : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (i : {i : Fin p // i ≠ b}) {j : Fin p}
    (hj : j.val = i.val.val + 1) :
    ∃ k : Fin (p + c - 1), k.val = (spliceInput b hc (.inl i)).val + 1 ∧
      finiteCoordinate (mergedDomain d e b hc r hr hr') k = finiteCoordinate d j := by
  by_cases h : j = b
  · refine ⟨spliceInput b hc (.inr ⟨0, hc⟩), ?_, ?_⟩
    · have hB : b.val = i.val.val + 1 := (congrArg (fun f : Fin p ↦ f.val) h).symm.trans hj
      have hlt : i.val.val < b.val := by omega
      rw [spliceInput_parent_val, spliceInput_child_val, spliceParentIndex, ite_eq_left hlt, Nat.add_zero, hB]
    · rw [merged_child_first, h]
  · refine ⟨spliceInput b hc (.inl ⟨j, h⟩), ?_, finiteCoordinate_merged_parent d e b hc r hr hr' _⟩
    have hne : j.val ≠ b.val := fun he ↦ h (Fin.ext he)
    have hine : i.val.val ≠ b.val := fun he ↦ i.property (Fin.ext he)
    simp only [spliceInput_parent_val, spliceParentIndex]
    split_ifs <;> omega

/-- A different parent branch keeps its physical available interval through a splice. -/
theorem inputGap_merged_parent (d : Domain p) (e : Domain c) (b : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (i : {i : Fin p // i ≠ b}) :
    inputGap (mergedDomain d e b hc r hr hr') (spliceInput b hc (.inl i)) = inputGap d i.val := by
  let j := spliceInput b hc (.inl i)
  let m := mergedDomain d e b hc r hr hr'
  change nextGap m j = nextGap d i.val
  by_cases hi : i.val.val + 1 < p
  · let next : Fin p := ⟨i.val.val + 1, hi⟩
    obtain ⟨k, hk, hkcoord⟩ := nextSource_mergedCoordinate d e b hc r hr hr' i (j := next) rfl
    have hj : j.val + 1 < p + c - 1 := hk ▸ k.isLt
    have he : (⟨j.val + 1, hj⟩ : Fin (p + c - 1)) = k := Fin.ext hk.symm
    unfold nextGap
    rw [dite_eq_left hj, dite_eq_left hi, he, hkcoord]
    rw [finiteCoordinate_merged_parent d e b hc r hr hr' i]
  · have hB := b.isLt
    have hI := i.val.isLt
    have hne : i.val.val ≠ b.val := fun he ↦ i.property (Fin.ext he)
    have hnot : ¬i.val.val < b.val := by omega
    have hj : ¬ j.val + 1 < p + c - 1 := by
      simp only [j, spliceInput_parent_val, spliceParentIndex, ite_eq_right hnot]
      omega
    rw [nextGap, nextGap, dite_eq_right hi, dite_eq_right hj]

private theorem widthComparison (d : Domain p) (e : Domain c) (b : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (hp : 1 ≤ p) (hm : 1 ≤ p + c - 1) :
    inputWidth (mergedDomain d e b hc r hr hr') hm =
      if b.val + 1 < p then inputWidth d hp
      else inputWidth d hp + (childAffine d e b hc r hr).scale * inputWidth e hc := by
  let D := mergedDomain d e b hc r hr hr'
  have hFirst : finiteCoordinate D (⟨0, hm⟩ : Fin (p + c - 1)) =
      finiteCoordinate d (⟨0, hp⟩ : Fin p) :=
    finiteCoordinate_merged_first d e b hc r hr hr' rfl rfl
  have hSpan : inputWidth D hm = finiteCoordinate D ⟨p + c - 1 - 1, by omega⟩ -
      finiteCoordinate d ⟨0, hp⟩ := by
    change finiteCoordinate D ⟨p + c - 1 - 1, _⟩ - finiteCoordinate D ⟨0, hm⟩ = _
    rw [hFirst]
  rw [hSpan]
  by_cases hb : b.val + 1 < p
  · let lastParent : Fin p := ⟨p - 1, by omega⟩
    have hne : lastParent ≠ b := fun h ↦ by have := congrArg Fin.val h; change p - 1 = b.val at this; omega
    have hlt : ¬lastParent.val < b.val := by change ¬p - 1 < b.val; omega
    have hIndex : (⟨p + c - 1 - 1, by omega⟩ : Fin (p + c - 1)) =
        spliceInput b hc (.inl ⟨lastParent, hne⟩) := by
      apply Fin.ext
      simp only [spliceInput_parent_val, spliceParentIndex, ite_eq_right hlt, lastParent]
      omega
    rw [ite_eq_left hb, hIndex, finiteCoordinate_merged_parent]
    rfl
  · let lastChild : Fin c := ⟨c - 1, by omega⟩
    have hB := b.isLt
    have hBLast : b = (⟨p - 1, by omega⟩ : Fin p) := Fin.ext (by simp; omega)
    have hIndex : (⟨p + c - 1 - 1, by omega⟩ : Fin (p + c - 1)) =
        spliceInput b hc (.inr lastChild) := by
      apply Fin.ext
      simp only [spliceInput_child_val, lastChild]
      omega
    rw [ite_eq_right hb, hIndex, finiteCoordinate_merged_child]
    let A := childAffine d e b hc r hr
    have hCenter : A.offset = finiteCoordinate d b - A.scale * finiteCoordinate e ⟨0, hc⟩ := rfl
    change A.apply (finiteCoordinate e lastChild) - finiteCoordinate d ⟨0, hp⟩ =
      inputWidth d hp + A.scale * inputWidth e hc
    unfold BoundaryAffine.apply
    rw [hCenter, hBLast]
    change _ = (finiteCoordinate d ⟨p - 1, _⟩ - finiteCoordinate d ⟨0, hp⟩) +
      A.scale * (finiteCoordinate e lastChild - finiteCoordinate e ⟨0, hc⟩)
    ring

/-- A child block changes the width only at the rightmost parent input. -/
theorem inputWidth_merged (d : Domain p) (e : Domain c) (b : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (hp : 1 ≤ p) (hm : 1 ≤ p + c - 1) :
    inputWidth (mergedDomain d e b hc r hr hr') hm = inputWidth d hp +
      if b.val + 1 < p then 0 else (childAffine d e b hc r hr).scale * inputWidth e hc := by
  rw [widthComparison d e b hc r hr hr' hp hm]
  split <;> simp_all

end JainFirst.NativeInterface.V2.MarkedAffineSplice

