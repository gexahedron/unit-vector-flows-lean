module

public import JainFirst.NativeInterface.V2.AffineRawSplice
import all JainFirst.NativeInterface.V2.AffineRawSplice
import all JainFirst.NativeInterface.V2.AffineSpliceCuts
import all JainFirst.NativeInterface.V2.AffineSpliceCoordinates
import all JainFirst.NativeInterface.V2.MarkedAffineSplice

/-!
Enlarge the inner cut by the scale times the existing positive padding.
Every inherited child input now lies strictly inside the inner cut. The
outer cut and the affine sewing remain the same.
-/

open Complex Function Metric Set

public noncomputable section

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {p c : ℕ}

private theorem coordinatePadding_finite (d : Domain p) (a : Fin p) :
    coordinatePadding (finiteCoordinate d) a = padding d a := rfl

/-- The inner radius with a strict scaled margin at the inherited child marks. -/
def innerRadiusWithMargin (d : Domain p) (a : Fin p) (r : ℝ) : ℝ :=
  innerRadius d a r + r * coordinatePadding (finiteCoordinate d) a

theorem innerRadiusWithMargin_zero (d : Domain p) (a : Fin p) : innerRadiusWithMargin d a 0 = 0 := by
  simp only [innerRadiusWithMargin, innerRadius, zero_mul, add_zero]

theorem innerRadius_lt_withMargin (d : Domain p) (a : Fin p) (r : ℝ) (hr : 0 < r) :
    innerRadius d a r < innerRadiusWithMargin d a r := by
  rw [innerRadiusWithMargin, coordinatePadding_finite]
  exact lt_add_of_pos_right _ (mul_pos hr (padding_pos d a))

theorem innerRadiusWithMargin_lt_outer (d : Domain p) (a : Fin p) (r : ℝ) (hr : r < 1) :
    innerRadiusWithMargin d a r < outerRadius d a r := by
  rw [innerRadiusWithMargin, outerRadius, coordinatePadding_finite]
  have h := mul_lt_of_lt_one_left (padding_pos d a) hr
  linarith only [h]

theorem child_mark_inside_margin (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (j : Fin c) :
    ‖rootOffset d a r ((childGauge d e a hc r hr).toFun (e.puncture j.succ))‖ < innerRadiusWithMargin d a r :=
  (child_mark_inside d e a hc r hr j).trans_lt (innerRadius_lt_withMargin d a r hr)

/-- A uniform radius in the child's finite coordinate before dilation. -/
def childInputMargin (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c) : ℝ :=
  (inputGap d a + inputWidth e hc) * coordinatePadding (finiteCoordinate d) a / (2 * inputGap d a)

theorem childInputMargin_pos (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c) :
    0 < childInputMargin d e a hc := by
  rw [childInputMargin, coordinatePadding_finite]
  exact div_pos (mul_pos (add_pos_of_pos_of_nonneg (inputGap_pos d a) (inputWidth_nonneg e hc)) (padding_pos d a))
    (mul_pos (by norm_num) (inputGap_pos d a))

theorem childAffine_scale_mul_inputMargin (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) :
    (childAffine d e a hc r hr).scale * childInputMargin d e a hc = r * coordinatePadding (finiteCoordinate d) a := by
  rw [childAffine_scale_eq, childInputMargin]
  have hg := (inputGap_pos d a).ne'
  have hW := (add_pos_of_pos_of_nonneg (inputGap_pos d a) (inputWidth_nonneg e hc)).ne'
  field_simp [hg, hW]

/-- The more restricted parent piece, using the same actual coordinate map. -/
def parentCutWithMargin (d : Domain p) (a : Fin p) (r : ℝ) : Set ℂ :=
  {z | z ∈ d.surface ∧ innerRadiusWithMargin d a r < ‖rootOffset d a r ((outputFrame d).toFun z)‖}

theorem parentCutWithMargin_subset (d : Domain p) (a : Fin p) (r : ℝ) (hr : 0 < r) :
    parentCutWithMargin d a r ⊆ parentCut d a r := by
  intro z hz
  exact ⟨hz.1, (innerRadius_lt_withMargin d a r hr).trans hz.2⟩

/-- Image of the restricted parent piece in the actual joined surface. -/
def parentCutImageWithMargin (d : Domain p) (a : Fin p) (r : ℝ) : Set ℂ :=
  (outputFrame d).toFun '' parentCutWithMargin d a r

theorem mem_parentCutImageWithMargin_iff (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) {z : ℂ} :
    z ∈ parentCutImageWithMargin d a r ↔
      z ∈ (mergedDomain d e a hc r hr (hr'.trans (by norm_num))).surface ∧
        innerRadiusWithMargin d a r < ‖rootOffset d a r z‖ := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨parentCut_mapsTo d e a hc r hr hr' (parentCutWithMargin_subset d a r hr hw), hw.2⟩
  · rintro ⟨hz, hcut⟩
    have hOld := (mem_parentCutImage_iff d e a hc r hr hr').mpr
      ⟨hz, (innerRadius_lt_withMargin d a r hr).trans hcut⟩
    obtain ⟨w, hw, he⟩ := hOld
    exact ⟨w, ⟨hw.1, he.symm ▸ hcut⟩, he⟩

theorem cutImages_withMargin_cover (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) :
    parentCutImageWithMargin d a r ∪ childCutImage d e a hc r hr =
      (mergedDomain d e a hc r hr (hr'.trans (by norm_num))).surface := by
  ext z
  rw [mem_union, mem_parentCutImageWithMargin_iff d e a hc r hr hr', mem_childCutImage_iff d e a hc r hr hr']
  constructor
  · rintro (h | h) <;> exact h.1
  · intro hz
    rcases lt_or_ge (innerRadiusWithMargin d a r) ‖rootOffset d a r z‖ with h | h
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, h.trans_lt (innerRadiusWithMargin_lt_outer d a r (hr'.trans (by norm_num)))⟩

/-- The actual common neck with the positive margin at the child inputs. -/
def cutNeckWithMargin (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) : Set ℂ :=
  {z | z ∈ (mergedDomain d e a hc r hr (hr'.trans (by norm_num))).surface ∧
    innerRadiusWithMargin d a r < ‖rootOffset d a r z‖ ∧ ‖rootOffset d a r z‖ < outerRadius d a r}

theorem cutImages_withMargin_overlap (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) :
    parentCutImageWithMargin d a r ∩ childCutImage d e a hc r hr = cutNeckWithMargin d e a hc r hr hr' := by
  ext z
  rw [mem_inter_iff, mem_parentCutImageWithMargin_iff d e a hc r hr hr', mem_childCutImage_iff d e a hc r hr hr']
  change _ ↔ z ∈ (mergedDomain d e a hc r hr (hr'.trans (by norm_num))).surface ∧
    innerRadiusWithMargin d a r < ‖rootOffset d a r z‖ ∧ ‖rootOffset d a r z‖ < outerRadius d a r
  tauto

theorem cutNeckWithMargin_subset_old (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) : cutNeckWithMargin d e a hc r hr hr' ⊆ cutNeck d e a hc r hr hr' := by
  intro z hz
  exact ⟨hz.1, (innerRadius_lt_withMargin d a r hr).trans hz.2.1, hz.2.2⟩

theorem rootOffset_image_neckWithMargin (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) :
    rootOffset d a r '' cutNeckWithMargin d e a hc r hr hr' =
      {u : ℂ | 0 ≤ u.im ∧ innerRadiusWithMargin d a r < ‖u‖ ∧ ‖u‖ < outerRadius d a r} := by
  ext u
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h : rootOffset d a r z ∈ rootOffset d a r '' cutNeck d e a hc r hr hr' :=
      mem_image_of_mem _ (cutNeckWithMargin_subset_old d e a hc r hr hr' hz)
    rw [rootOffset_image_neck] at h
    exact ⟨h.1, hz.2⟩
  · rintro ⟨hu, hL, hR⟩
    have h : u ∈ rootOffset d a r '' cutNeck d e a hc r hr hr' := by
      rw [rootOffset_image_neck]
      exact ⟨hu, (innerRadius_lt_withMargin d a r hr).trans hL, hR⟩
    obtain ⟨z, hz, rfl⟩ := h
    exact ⟨z, ⟨hz.1, hL, hR⟩, rfl⟩

end JainFirst.NativeInterface.V2.MarkedAffineSplice
