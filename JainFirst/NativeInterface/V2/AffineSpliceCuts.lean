module

public import JainFirst.NativeInterface.V2.AffineSpliceCoordinates
import all JainFirst.NativeInterface.V2.AffineSpliceCoordinates
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Polygon
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
Cut geometry for an actual marked affine splice. A disc centered halfway
across the allowed inserted block contains all child marks. A larger
concentric disc stays between the neighboring unsewn marks, even when
the two neighboring gaps have very different lengths.
-/

open Complex Filter Function Metric Set TauCeti Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

open Floer EdgeContraction

set_option backward.isDefEq.respectTransparency false

variable {p c : ℕ}

private def previousGap (d : Domain p) (a : Fin p) : ℝ :=
  if _h : 0 < a.val then finiteCoordinate d a - finiteCoordinate d ⟨a.val - 1, (Nat.sub_le _ _).trans_lt a.isLt⟩ else 1

private theorem previousGap_pos (d : Domain p) (a : Fin p) : 0 < previousGap d a := by
  unfold previousGap
  split
  · rename_i h
    exact sub_pos.mpr (coordinate_strictMono d (Nat.sub_lt h Nat.zero_lt_one))
  · exact one_pos

private def padding (d : Domain p) (a : Fin p) : ℝ :=
  previousGap d a * inputGap d a / (4 * (previousGap d a + inputGap d a))

private theorem padding_pos (d : Domain p) (a : Fin p) : 0 < padding d a :=
  div_pos (mul_pos (previousGap_pos d a) (inputGap_pos d a))
    (mul_pos (by norm_num) ((previousGap_pos d a).trans_le (le_add_of_nonneg_right (inputGap_pos d a).le)))

private theorem padding_le_previous (d : Domain p) (a : Fin p) :
    padding d a ≤ previousGap d a / 4 := by
  unfold padding
  have hd : 0 < 4 * (previousGap d a + inputGap d a) := by
    positivity [previousGap_pos d a, inputGap_pos d a]
  apply (div_le_iff₀ hd).mpr
  nlinarith only [sq_nonneg (previousGap d a)]

private theorem padding_le_next (d : Domain p) (a : Fin p) :
    padding d a ≤ inputGap d a / 4 := by
  unfold padding
  have hd : 0 < 4 * (previousGap d a + inputGap d a) := by
    positivity [previousGap_pos d a, inputGap_pos d a]
  apply (div_le_iff₀ hd).mpr
  nlinarith only [sq_nonneg (inputGap d a)]

/-- Center of both circular cuts in the merged output frame. -/
def cutCenter (d : Domain p) (a : Fin p) (r : ℝ) : ℝ :=
  finiteCoordinate d a + r * inputGap d a

/-- The inner cut surrounds the entire inserted block. -/
def innerRadius (d : Domain p) (a : Fin p) (r : ℝ) : ℝ := r * inputGap d a

/-- The outer cut stays inside the adjacent unsewn marks. -/
def outerRadius (d : Domain p) (a : Fin p) (r : ℝ) : ℝ := innerRadius d a r + padding d a

theorem innerRadius_pos (d : Domain p) (a : Fin p) {r : ℝ} (hr : 0 < r) :
    0 < innerRadius d a r := mul_pos hr (inputGap_pos d a)

theorem innerRadius_lt_outer (d : Domain p) (a : Fin p) (r : ℝ) :
    innerRadius d a r < outerRadius d a r :=
  lt_add_of_pos_right _ (padding_pos d a)

/-- Centered upper-half-plane coordinate in the merged output frame. -/
def rootOffset (d : Domain p) (a : Fin p) (r : ℝ) (z : ℂ) : ℂ :=
  inverseCayley z - (cutCenter d a r : ℂ)

private theorem norm_rootOffset_real (d : Domain p) (a : Fin p) (r x : ℝ) :
    ‖rootOffset d a r (realBoundaryPoint x)‖ = |x - cutCenter d a r| := by
  change ‖inverseCayley (cayley (x : ℂ)) - (cutCenter d a r : ℂ)‖ = _
  rw [inverseCayley_cayley (show 0 ≤ (x : ℂ).im by simp), ← ofReal_sub, norm_real, Real.norm_eq_abs]

private theorem parent_mark_outside (d : Domain p) (a : Fin p) (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4)
    (i : {j : Fin p // j ≠ a}) :
    outerRadius d a r < ‖rootOffset d a r ((outputFrame d).toFun (d.puncture i.val.succ))‖ := by
  rw [outputFrame_input, norm_rootOffset_real]
  unfold cutCenter outerRadius innerRadius
  rcases lt_or_gt_of_ne i.property with hl | hr₁
  · have ha : 0 < a.val := (Nat.zero_le i.val.val).trans_lt hl
    have hgap : previousGap d a ≤ finiteCoordinate d a - finiteCoordinate d i.val := by
      rw [previousGap, dite_eq_left ha]
      have hi : i.val ≤ (⟨a.val - 1, (Nat.sub_le _ _).trans_lt a.isLt⟩ : Fin p) := Nat.le_sub_one_of_lt hl
      exact sub_le_sub_left ((coordinate_strictMono d).monotone hi) _
    have hsign : finiteCoordinate d i.val - (finiteCoordinate d a + r * inputGap d a) < 0 := by
      linarith [(coordinate_strictMono d) hl, mul_pos hr (inputGap_pos d a)]
    rw [abs_of_neg hsign]
    linarith only [hgap, padding_le_previous d a, previousGap_pos d a]
  · have hn : a.val + 1 < p := (Nat.succ_le_of_lt hr₁).trans_lt i.val.isLt
    have hgap : inputGap d a ≤ finiteCoordinate d i.val - finiteCoordinate d a := by
      change nextGap d a ≤ _
      rw [nextGap, dite_eq_left hn]
      have hi : (⟨a.val + 1, hn⟩ : Fin p) ≤ i.val := Nat.succ_le_of_lt hr₁
      exact sub_le_sub_right ((coordinate_strictMono d).monotone hi) _
    have hs := mul_lt_mul_of_pos_right hr' (inputGap_pos d a)
    have hsign : 0 < finiteCoordinate d i.val - (finiteCoordinate d a + r * inputGap d a) := by
      linarith only [hgap, hs, inputGap_pos d a]
    rw [abs_of_pos hsign]
    linarith only [hgap, hs, padding_le_next d a, inputGap_pos d a]

private theorem child_mark_inside (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (j : Fin c) :
    ‖rootOffset d a r ((childGauge d e a hc r hr).toFun (e.puncture j.succ))‖ ≤ innerRadius d a r := by
  let f := childAffine d e a hc r hr
  have hf : (childGauge d e a hc r hr).toFun (e.puncture j.succ) =
      realBoundaryPoint (f.apply (finiteCoordinate e j)) := by
    change f.gauge.toFun ((outputFrame e).toFun (e.puncture j.succ)) = _
    rw [outputFrame_input, BoundaryAffine.gauge_real]
  rw [hf, norm_rootOffset_real, cutCenter, innerRadius, abs_le]
  have hmono := f.strictMono_apply.monotone ((coordinate_strictMono e).monotone
    (show (⟨0, hc⟩ : Fin c) ≤ j from Nat.zero_le _))
  rw [show f.apply (finiteCoordinate e ⟨0, hc⟩) = finiteCoordinate d a from childAffine_first d e a hc r hr]
    at hmono
  have hY : finiteCoordinate e j - finiteCoordinate e (first hc) ≤ width e hc := by
    unfold width
    apply sub_le_sub_right
    exact (coordinate_strictMono e).monotone (show j ≤ last hc from Nat.le_sub_one_of_lt j.isLt)
  have hden : nextGap d a + width e hc ≠ 0 :=
    (add_pos_of_pos_of_nonneg (nextGap_pos d a) (width_nonneg e hc)).ne'
  have hmul : f.scale * (nextGap d a + width e hc) = (2 * r) * nextGap d a :=
    div_mul_cancel₀ _ hden
  have hbound := mul_le_mul_of_nonneg_left
    (hY.trans (le_add_of_nonneg_left (nextGap_pos d a).le)) f.scale_pos.le
  have hdiff : f.apply (finiteCoordinate e j) =
      finiteCoordinate d a + f.scale * (finiteCoordinate e j - finiteCoordinate e (first hc)) := by
    unfold f childAffine BoundaryAffine.apply first
    ring
  change -(r * inputGap d a) ≤ f.apply (finiteCoordinate e j) - (finiteCoordinate d a + r * inputGap d a) ∧ _
  refine ⟨by linarith only [hmono], ?_⟩
  rw [hdiff]
  change finiteCoordinate d a + f.scale * (finiteCoordinate e j - finiteCoordinate e (first hc)) -
      (finiteCoordinate d a + r * nextGap d a) ≤ r * nextGap d a
  change f.scale * (finiteCoordinate e j - finiteCoordinate e (first hc)) ≤
    f.scale * (nextGap d a + width e hc) at hbound
  linarith only [hbound, hmul]

private theorem parent_node_image_eq_first_child (d : Domain p) (e : Domain c)
    (a : Fin p) (hc : 1 ≤ c) (r : ℝ) (hr : 0 < r) :
    (outputFrame d).toFun (d.puncture a.succ) =
      (childGauge d e a hc r hr).toFun (e.puncture (first hc).succ) := by
  change (outputFrame d).toFun (d.puncture a.succ) =
    (childAffine d e a hc r hr).gauge.toFun ((outputFrame e).toFun (e.puncture (first hc).succ))
  rw [outputFrame_input, outputFrame_input, BoundaryAffine.gauge_real]
  exact congrArg realBoundaryPoint (childAffine_first d e a hc r hr).symm

private theorem merged_mark_cases (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) {z : ℂ}
    (hz : z ∈ range (mergedDomain d e a hc r hr hr').puncture) :
    (1 : ℂ) = z ∨ (∃ i : {j : Fin p // j ≠ a}, (outputFrame d).toFun (d.puncture i.val.succ) = z) ∨
      ∃ j : Fin c, (childGauge d e a hc r hr).toFun (e.puncture j.succ) = z := by
  rcases hz with ⟨i, hi⟩
  cases i using Fin.cases with
  | zero => exact Or.inl ((mergedDomain_output d e a hc r hr hr').symm.trans hi)
  | succ i =>
    let E := spliceInputEquiv a hc
    rcases hE : E.symm i with j | j
    · have h : i = spliceInput a hc (.inl j) := by
        change i = E (.inl j)
        rw [← hE, Equiv.apply_symm_apply]
      rw [h, mergedDomain_parent_input] at hi
      exact Or.inr (Or.inl ⟨j, hi⟩)
    · have h : i = spliceInput a hc (.inr j) := by
        change i = E (.inr j)
        rw [← hE, Equiv.apply_symm_apply]
      rw [h, mergedDomain_child_input] at hi
      exact Or.inr (Or.inr ⟨j, hi⟩)

private theorem parent_mark_mapsTo_merged (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) :
    MapsTo (outputFrame d).toFun (range d.puncture) (range (mergedDomain d e a hc r hr hr').puncture) := by
  rintro _ ⟨i, rfl⟩
  cases i using Fin.cases with
  | zero => exact ⟨0, (mergedDomain_output d e a hc r hr hr').trans (outputFrame_output d).symm⟩
  | succ i =>
    by_cases hi : i = a
    · subst i
      exact ⟨(spliceInput a hc (.inr (first hc))).succ,
        (mergedDomain_child_input d e a hc r hr hr' (first hc)).trans
          (parent_node_image_eq_first_child d e a hc r hr).symm⟩
    · exact ⟨(spliceInput a hc (.inl ⟨i, hi⟩)).succ, mergedDomain_parent_input d e a hc r hr hr' ⟨i, hi⟩⟩

private theorem child_mark_mapsTo_merged (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) :
    MapsTo (childGauge d e a hc r hr).toFun (range e.puncture) (range (mergedDomain d e a hc r hr hr').puncture) := by
  rintro _ ⟨i, rfl⟩
  cases i using Fin.cases with
  | zero => exact ⟨0, (mergedDomain_output d e a hc r hr hr').trans (childGauge_output d e a hc r hr).symm⟩
  | succ j => exact ⟨(spliceInput a hc (.inr j)).succ, mergedDomain_child_input d e a hc r hr hr' j⟩

private theorem inv_mem_surface_of_mark_image {n m : ℕ} (d : Domain n) (e : Domain m)
    (f : DiscAutomorphism) (h : MapsTo f.toFun (range d.puncture) (range e.puncture))
    {z : ℂ} (hz : z ∈ e.surface) : f.invFun z ∈ d.surface := by
  refine ⟨f.mapsTo_closed_inv hz.1, ?_⟩
  rintro ⟨i, hi⟩
  have hm := h (mem_range_self i)
  rw [hi, f.inverse.2 hz.1] at hm
  exact hz.2 hm

/-- The retained parent piece outside the closed inner cut. -/
def parentCut (d : Domain p) (a : Fin p) (r : ℝ) : Set ℂ :=
  {z | z ∈ d.surface ∧ innerRadius d a r < ‖rootOffset d a r ((outputFrame d).toFun z)‖}

/-- The retained child piece inside the open outer cut in the common frame. -/
def childCut (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) : Set ℂ :=
  {z | z ∈ e.surface ∧ ‖rootOffset d a r ((childGauge d e a hc r hr).toFun z)‖ < outerRadius d a r}

def parentCutImage (d : Domain p) (a : Fin p) (r : ℝ) : Set ℂ :=
  (outputFrame d).toFun '' parentCut d a r

def childCutImage (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) : Set ℂ :=
  (childGauge d e a hc r hr).toFun '' childCut d e a hc r hr

private theorem puncture_mem_closedDisc {n : ℕ} (d : Domain n) (i : Fin (n + 1)) :
    d.puncture i ∈ closedDisc := sphere_subset_closedBall (d.puncture_mem_discBoundary i)

theorem parentCut_mapsTo (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) :
    MapsTo (outputFrame d).toFun (parentCut d a r)
      (mergedDomain d e a hc r hr (hr'.trans (by norm_num))).surface := by
  intro z hz
  refine ⟨(outputFrame d).mapsTo_closed hz.1.1, ?_⟩
  intro hb
  rcases merged_mark_cases d e a hc r hr (hr'.trans (by norm_num)) hb with h | ⟨i, hi⟩ | ⟨j, hj⟩
  · exact hz.1.2 ⟨0, (outputFrame d).inverse.1.injOn (puncture_mem_closedDisc d 0) hz.1.1
      ((outputFrame_output d).trans h)⟩
  · exact hz.1.2 ⟨i.val.succ, (outputFrame d).inverse.1.injOn (puncture_mem_closedDisc d i.val.succ)
      hz.1.1 hi⟩
  · have hcut := hz.2
    rw [← hj] at hcut
    exact (not_lt_of_ge (child_mark_inside d e a hc r hr j)) hcut

theorem childCut_mapsTo (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) :
    MapsTo (childGauge d e a hc r hr).toFun (childCut d e a hc r hr)
      (mergedDomain d e a hc r hr (hr'.trans (by norm_num))).surface := by
  intro z hz
  let g := childGauge d e a hc r hr
  refine ⟨g.mapsTo_closed hz.1.1, ?_⟩
  intro hb
  rcases merged_mark_cases d e a hc r hr (hr'.trans (by norm_num)) hb with h | ⟨i, hi⟩ | ⟨j, hj⟩
  · exact hz.1.2 ⟨0, g.inverse.1.injOn (puncture_mem_closedDisc e 0) hz.1.1
      ((childGauge_output d e a hc r hr).trans h)⟩
  · have hcut := hz.2
    rw [← hi] at hcut
    exact (parent_mark_outside d a r hr hr' i).not_gt hcut
  · exact hz.1.2 ⟨j.succ, g.inverse.1.injOn (puncture_mem_closedDisc e j.succ) hz.1.1 hj⟩

theorem mem_parentCutImage_iff (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) {z : ℂ} :
    z ∈ parentCutImage d a r ↔ z ∈ (mergedDomain d e a hc r hr (hr'.trans (by norm_num))).surface ∧
      innerRadius d a r < ‖rootOffset d a r z‖ := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨parentCut_mapsTo d e a hc r hr hr' hw, hw.2⟩
  · rintro ⟨hz, hcut⟩
    let f := outputFrame d
    let w := f.invFun z
    have hw : w ∈ d.surface :=
      inv_mem_surface_of_mark_image d _ f (parent_mark_mapsTo_merged d e a hc r hr _) hz
    have he : f.toFun w = z := f.inverse.2 hz.1
    have hreg : w ∈ parentCut d a r := by
      refine ⟨hw, ?_⟩
      change innerRadius d a r < ‖rootOffset d a r (f.toFun w)‖
      rwa [he]
    exact ⟨w, hreg, he⟩

theorem mem_childCutImage_iff (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) {z : ℂ} :
    z ∈ childCutImage d e a hc r hr ↔ z ∈ (mergedDomain d e a hc r hr (hr'.trans (by norm_num))).surface ∧
      ‖rootOffset d a r z‖ < outerRadius d a r := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨childCut_mapsTo d e a hc r hr hr' hw, hw.2⟩
  · rintro ⟨hz, hcut⟩
    let f := childGauge d e a hc r hr
    let w := f.invFun z
    have hw : w ∈ e.surface :=
      inv_mem_surface_of_mark_image e _ f (child_mark_mapsTo_merged d e a hc r hr _) hz
    have he : f.toFun w = z := f.inverse.2 hz.1
    have hreg : w ∈ childCut d e a hc r hr := by
      refine ⟨hw, ?_⟩
      change ‖rootOffset d a r (f.toFun w)‖ < outerRadius d a r
      rwa [he]
    exact ⟨w, hreg, he⟩

/-- The two actual affine cut-chart images cover the merged surface. -/
theorem cutImages_cover (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) :
    parentCutImage d a r ∪ childCutImage d e a hc r hr =
      (mergedDomain d e a hc r hr (hr'.trans (by norm_num))).surface := by
  ext z
  rw [mem_union, mem_parentCutImage_iff d e a hc r hr hr', mem_childCutImage_iff d e a hc r hr hr']
  constructor
  · rintro (h | h) <;> exact h.1
  · intro hz
    rcases lt_or_ge (innerRadius d a r) ‖rootOffset d a r z‖ with h | h
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, h.trans_lt (innerRadius_lt_outer d a r)⟩

/-- The exact radial overlap in the merged output frame. -/
def cutNeck (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) : Set ℂ :=
  {z | z ∈ (mergedDomain d e a hc r hr (hr'.trans (by norm_num))).surface ∧
    innerRadius d a r < ‖rootOffset d a r z‖ ∧ ‖rootOffset d a r z‖ < outerRadius d a r}

theorem cutImages_overlap (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) :
    parentCutImage d a r ∩ childCutImage d e a hc r hr = cutNeck d e a hc r hr hr' := by
  ext z
  rw [mem_inter_iff, mem_parentCutImage_iff d e a hc r hr hr', mem_childCutImage_iff d e a hc r hr hr']
  change _ ↔ z ∈ (mergedDomain d e a hc r hr (hr'.trans (by norm_num))).surface ∧
    innerRadius d a r < ‖rootOffset d a r z‖ ∧ ‖rootOffset d a r z‖ < outerRadius d a r
  tauto

/-- In the centered Cayley coordinate the exact overlap is the full
half-annulus between the two cut radii, including its boundary rays. -/
theorem rootOffset_image_neck (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) :
    rootOffset d a r '' cutNeck d e a hc r hr hr' =
      {u : ℂ | 0 ≤ u.im ∧ innerRadius d a r < ‖u‖ ∧ ‖u‖ < outerRadius d a r} := by
  let D := mergedDomain d e a hc r hr (hr'.trans (by norm_num))
  have h1 : D.puncture 0 = 1 := mergedDomain_output _ _ _ _ _ _ _
  ext u
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hne : z ≠ 1 := fun he ↦ hz.1.2 ⟨0, h1.trans he.symm⟩
    have him := inverseCayley_im_nonneg hz.1.1 hne
    refine ⟨?_, hz.2⟩
    simpa only [rootOffset, sub_im, ofReal_im, sub_zero] using him
  · rintro ⟨huI, hlo, hhi⟩
    let W : ℂ := (cutCenter d a r : ℂ) + u
    let z := cayley W
    have hW : 0 ≤ W.im := by simpa only [W, add_im, ofReal_im, zero_add] using huI
    have hz : z ∈ closedDisc ∧ z ≠ 1 := bijOn_sub_I_div_add_I_im_nonneg.mapsTo hW
    have hoff : rootOffset d a r z = u := by
      rw [rootOffset, show z = cayley W from rfl, inverseCayley_cayley hW]
      dsimp only [W]
      ring
    have hzS : z ∈ D.surface := by
      refine ⟨hz.1, ?_⟩
      intro hb
      rcases merged_mark_cases d e a hc r hr (hr'.trans (by norm_num)) hb with h | ⟨i, hi⟩ | ⟨j, hj⟩
      · exact hz.2 h.symm
      · have ho := parent_mark_outside d a r hr hr' i
        rw [hi, hoff] at ho
        exact ho.not_gt hhi
      · have hi := child_mark_inside d e a hc r hr j
        rw [hj, hoff] at hi
        exact (not_lt_of_ge hi) hlo
    exact ⟨z, ⟨hzS, by rwa [hoff], by rwa [hoff]⟩, hoff⟩

/-- Child half-plane coordinate centered at the inverse image of the two
concentric cut circles' center. -/
def childOffset (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (z : ℂ) : ℂ :=
  inverseCayley ((outputFrame e).toFun z) -
    (((cutCenter d a r - (childAffine d e a hc r hr).offset) / (childAffine d e a hc r hr).scale : ℝ) : ℂ)

theorem childGauge_offset (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) {z : ℂ} (hz : z ∈ e.surface) :
    rootOffset d a r ((childGauge d e a hc r hr).toFun z) =
      ((childAffine d e a hc r hr).scale : ℂ) * childOffset d e a hc r hr z := by
  let F := childAffine d e a hc r hr
  let f := outputFrame e
  let x := f.toFun z
  have hx : x ∈ closedDisc := f.mapsTo_closed hz.1
  have hx1 : x ≠ 1 := by
    intro h
    exact hz.2 ⟨0, f.inverse.1.injOn (puncture_mem_closedDisc e 0) hz.1
      ((outputFrame_output e).trans h.symm)⟩
  have hX := inverseCayley_im_nonneg hx hx1
  have hF : 0 ≤ (((F.scale : ℂ) * inverseCayley x) + (F.offset : ℂ)).im := by
    simpa only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] using
      mul_nonneg F.scale_pos.le hX
  have hg : F.gauge.toFun x = cayley ((F.scale : ℂ) * inverseCayley x + (F.offset : ℂ)) := by
    calc
      _ = F.gauge.toFun (cayley (inverseCayley x)) :=
        congrArg F.gauge.toFun (cayley_inverseCayley hx1).symm
      _ = _ := BoundaryAffine.gauge_cayley F hX
  change inverseCayley (F.gauge.toFun x) - (cutCenter d a r : ℂ) =
    (F.scale : ℂ) * (inverseCayley x - (((cutCenter d a r - F.offset) / F.scale : ℝ) : ℂ))
  rw [hg, inverseCayley_cayley hF, ofReal_div, ofReal_sub]
  have hne : (F.scale : ℂ) ≠ 0 := ofReal_ne_zero.mpr F.scale_pos.ne'
  field_simp
  ring

/-- The product of the two nodal coordinates on the actual neck is the
negative affine dilation. -/
theorem neck_plumbing_relation (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) {z : ℂ} (hz : z ∈ e.surface)
    (hn : (childGauge d e a hc r hr).toFun z ∈ cutNeck d e a hc r hr hr') :
    rootOffset d a r ((childGauge d e a hc r hr).toFun z) *
      (-1 / childOffset d e a hc r hr z) = -((childAffine d e a hc r hr).scale : ℂ) := by
  have h := childGauge_offset d e a hc r hr hz
  have hu : childOffset d e a hc r hr z ≠ 0 := by
    intro he
    have hrad := hn.2.1
    rw [h, he, mul_zero, norm_zero] at hrad
    exact (innerRadius_pos d a hr).not_gt hrad
  rw [h]
  field_simp

end JainFirst.NativeInterface.V2.MarkedAffineSplice
