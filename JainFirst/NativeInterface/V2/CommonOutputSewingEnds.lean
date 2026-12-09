module

public import JainFirst.NativeInterface.V2.CommonOutputSewingNeck
public import JainFirst.NativeInterface.V2.CommonOutputSewingSurface
public import JainFirst.NativeInterface.V2.OneNodeWideInheritedEnds
import all JainFirst.NativeInterface.V2.CommonOutputSewing
import all JainFirst.NativeInterface.V2.OneNodeSecondNodalEnd
import all JainFirst.NativeInterface.V2.OneNodeNeckGeometry
import all JainFirst.NativeInterface.V2.OneNodeWideCollars
import all JainFirst.NativeInterface.V2.OneNodeCollarSupports
import all JainFirst.NativeInterface.V2.OneNodeWideInheritedEnds
import all JainFirst.NativeInterface.V2.OneNodeInheritedEnds
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-! Transport the selected external half-strips under the second affine sewing. -/

open Complex Function Metric Set TauCeti

public noncomputable section

namespace JainFirst.NativeInterface.V2.CommonOutputSewing

open Floer

set_option backward.isDefEq.respectTransparency false

private theorem outputCollar_secondCoordinate_large {z : ℂ} (hz : z ∈ oneNodeOuterCollar 0)
    (h1 : z ≠ 1) : separation < ‖oneNodeSecondRootCoordinate z‖ := by
  have hden : ‖1 - z‖ ≤ 3 * triangleRadius := by
    simpa only [triangle_puncture_0, dist_comm z 1, dist_eq_norm] using mem_closedBall.mp hz.1
  have hsep : |a - b| = separation := by rw [abs_sub_comm]; exact abs_of_pos separation_pos
  have hrel := gap_relation (by decide : (1 : Fin 3) ≠ 0) triangle_puncture_1 triangle_puncture_2 hsep
  have hupper : separation * ‖1 - z‖ ≤ (3 / 16 : ℝ) * (‖(b : ℂ) + I‖ * gap 0 2) := by
    calc
      separation * ‖1 - z‖ ≤ separation * (3 * triangleRadius) :=
        mul_le_mul_of_nonneg_left hden separation_pos.le
      _ = (3 / 32 : ℝ) * separation * (32 * triangleRadius) := by ring
      _ ≤ (3 / 32 : ℝ) * separation * (gap 0 2 * gap 1 0) :=
        mul_le_mul_of_nonneg_left (radius_le_gap_mul (by decide) (by decide)) (by positivity [separation_pos])
      _ = (3 / 32 : ℝ) * (‖(b : ℂ) + I‖ * gap 0 2) * gap 1 2 := by
        rw [show (3 / 32 : ℝ) * separation * (gap 0 2 * gap 1 0) =
          (3 / 32 : ℝ) * gap 0 2 * (separation * gap 1 0) by ring, hrel]
        ring
      _ ≤ (3 / 32 : ℝ) * (‖(b : ℂ) + I‖ * gap 0 2) * 2 :=
        mul_le_mul_of_nonneg_left (gap_le_two 1 2) (by positivity [gap_pos (by decide : (0 : Fin 3) ≠ 2)])
      _ = (3 / 16 : ℝ) * (‖(b : ℂ) + I‖ * gap 0 2) := by ring
  have hdist := scaled_gap_le_dist (by decide : (0 : Fin 3) ≠ 2) hz
  have hlower : (13 / 16 : ℝ) * (‖(b : ℂ) + I‖ * gap 0 2) ≤
      ‖oneNodeSecondRootCoordinate z‖ * ‖1 - z‖ := by
    rw [secondRootCoordinate_center, centered_norm_mul b h1, ← triangle_puncture_2]
    simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left hdist (norm_nonneg ((b : ℂ) + I))
  have hpos : 0 < ‖(b : ℂ) + I‖ * gap 0 2 :=
    mul_pos (zero_lt_one.trans_le (one_le_norm_real_add_I b)) (gap_pos (by decide))
  exact lt_of_mul_lt_mul_right (hupper.trans_lt (lt_of_lt_of_le (by linarith) hlower)) (norm_nonneg _)

/-- Both root exterior supports are away from the second input neck. -/
theorem secondInputRootOuterCollar_above_neck {i : Fin 3} (hi : i ≠ 2) {z : ℂ}
    (hz : z ∈ oneNodeOuterCollar i) (h1 : z ≠ 1) :
    3 * oneNodeCayleyGap / 4 < ‖oneNodeSecondRootCoordinate z‖ := by
  have hi' : i = 0 ∨ i = 1 := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hi rfl).elim
  rcases hi' with rfl | rfl
  · change 3 * separation / 4 < ‖oneNodeSecondRootCoordinate z‖
    linarith [outputCollar_secondCoordinate_large hz h1, separation_pos]
  · have ht := norm_sub_le (oneNodeRootCoordinate z) (oneNodeSecondRootCoordinate z)
    have hgap : ‖(oneNodeCayleyGap : ℂ)‖ = oneNodeCayleyGap := by
      rw [norm_real, Real.norm_eq_abs, abs_of_pos oneNodeCayleyGap_pos]
    have heq : oneNodeRootCoordinate z - oneNodeSecondRootCoordinate z = (oneNodeCayleyGap : ℂ) := by
      rw [oneNodeSecondRootCoordinate_apply, sub_sub_cancel]
    rw [heq, hgap] at ht
    have hc : ‖oneNodeRootCoordinate z‖ < oneNodeCayleyGap / 4 := collar_one_offset_small hz
    linarith

/-- The contribution of each surviving mark in the second sewing. -/
def secondInputEndVertex : Fin 4 → Fin 2 := ![0, 0, 1, 1]

/-- A parent mark's index in its contributing triangle. -/
def secondInputEndMark : Fin 4 → Fin 3 := ![0, 1, 1, 2]

def secondInputEndGauge (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (v : Fin 2) : DiscAutomorphism :=
  ![secondInputRootGauge r hr hr', secondInputChildGauge r hr hr'] v

theorem secondInputEndGauge_puncture (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (i : Fin 4) :
    (secondInputEndGauge r hr hr' (secondInputEndVertex i)).toFun
      (normalizedTriangle.puncture (secondInputEndMark i)) =
        (secondInputParent r hr hr').val.puncture i := by
  fin_cases i
  · exact secondInputRootGauge_output r hr hr'
  · exact secondInputRootGauge_input r hr hr'
  · exact secondInputChildGauge_input r hr hr' 0
  · exact secondInputChildGauge_input r hr hr' 1

private theorem secondEndMark_output (i : Fin 4) : (secondInputEndMark i = 0) ↔ i = 0 :=
  (by decide : ∀ i, (secondInputEndMark i = 0) ↔ i = 0) i

private theorem secondRootEndMark_external {i : Fin 4} (hi : secondInputEndVertex i = 0) :
    secondInputEndMark i ≠ 2 :=
  (by decide : ∀ i, secondInputEndVertex i = 0 → secondInputEndMark i ≠ 2) i hi

private theorem secondChildEndMark_external {i : Fin 4} (hi : secondInputEndVertex i = 1) :
    secondInputEndMark i ≠ 0 :=
  (by decide : ∀ i, secondInputEndVertex i = 1 → secondInputEndMark i ≠ 0) i hi

private theorem secondEndMarks_ne_of_same_vertex {i j : Fin 4} (hij : i ≠ j)
    (h : secondInputEndVertex i = secondInputEndVertex j) :
    secondInputEndMark i ≠ secondInputEndMark j :=
  (by decide : ∀ i j, i ≠ j → secondInputEndVertex i = secondInputEndVertex j →
    secondInputEndMark i ≠ secondInputEndMark j) i j hij h

def secondInputInheritedOuterCollar (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) (i : Fin 4) :
    Set ℂ :=
  (secondInputEndGauge r hr hr' (secondInputEndVertex i)).toFun '' oneNodeOuterCollar (secondInputEndMark i)

theorem secondInputInheritedOuterCollar_isCompact (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2)
    (i : Fin 4) : IsCompact (secondInputInheritedOuterCollar r hr hr' i) :=
  (oneNodeOuterCollar_isCompact _).image_of_continuousOn
    ((secondInputEndGauge r hr hr' (secondInputEndVertex i)).continuous.mono (fun _ hz ↦ hz.2))

private theorem secondChildImage_below_root_exterior (r : ℝ) (hr : 0 < r)
    (hs : secondInputDilation r hr < 1 / 16)
    {j : Fin 3} (hj : j ≠ 0) {z : ℂ} (hz : z ∈ oneNodeOuterCollar j) :
    ‖oneNodeSecondRootCoordinate
      ((oneNodeSecondNeckGauge (secondInputDilation r hr) (secondInputDilation_pos r hr)).toFun z)‖ <
        3 * oneNodeCayleyGap / 4 := by
  let s := secondInputDilation r hr
  have hspos : 0 < s := secondInputDilation_pos r hr
  have hgap := oneNodeCayleyGap_pos
  calc
    ‖oneNodeSecondRootCoordinate ((oneNodeSecondNeckGauge s hspos).toFun z)‖ =
        s * ‖oneNodeRootCoordinate z‖ := by
      rw [oneNodeSecondNeckGauge_offset _ _ hz.2 (childCollar_ne_one hj hz), norm_mul, norm_real,
        Real.norm_eq_abs, abs_of_pos hspos]
    _ < s * (5 * oneNodeCayleyGap / 4) :=
      mul_lt_mul_of_pos_left (oneNodeChildOuterCollar_below_neck hj hz) hspos
    _ < (1 / 16) * (5 * oneNodeCayleyGap / 4) :=
      mul_lt_mul_of_pos_right hs (by positivity)
    _ < 3 * oneNodeCayleyGap / 4 := by linarith

private theorem secondOuterCollar_cross_disjoint (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2)
    (hs : secondInputDilation r hr < 1 / 16) {i j : Fin 4}
    (hi : secondInputEndVertex i = 0) (hj : secondInputEndVertex j = 1) :
    Disjoint (secondInputInheritedOuterCollar r hr hr' i) (secondInputInheritedOuterCollar r hr hr' j) := by
  rw [Set.disjoint_left]
  rintro z ⟨w, hw, hwe⟩ ⟨v, hv, hve⟩
  let R := secondInputRootGauge r hr hr'
  let C := secondInputChildGauge r hr hr'
  let f := oneNodeSecondNeckGauge (secondInputDilation r hr) (secondInputDilation_pos r hr)
  rw [hi] at hwe
  rw [hj] at hve
  have hRC : R.toFun w = C.toFun v := hwe.trans hve.symm
  have hwv : w = f.toFun v := calc
    w = R.invFun (R.toFun w) := (R.inverse.1 hw.2).symm
    _ = R.invFun (C.toFun v) := congrArg R.invFun hRC
    _ = f.toFun v := secondInputRelativeGauge_matches_neckGauge r hr hr' hv.2
  have hfix : f.toFun 1 = 1 := by
    have h := oneNodeSecondNeckGauge_punctures _ (secondInputDilation_pos r hr) 0
    rw [oneNodeNeck_puncture_zero, oneNodeSecondNeckDomain_puncture_zero] at h
    exact h
  have hne : w ≠ 1 := by
    intro he
    apply childCollar_ne_one (secondChildEndMark_external hj) hv
    exact f.inverse.1.injOn hv.2 (show (1 : ℂ) ∈ closedDisc by simp)
      (hwv.symm.trans (he.trans hfix.symm))
  have hlo := secondInputRootOuterCollar_above_neck (secondRootEndMark_external hi) hw hne
  have hhi := secondChildImage_below_root_exterior r hr hs (secondChildEndMark_external hj) hv
  rw [hwv] at hlo
  exact (not_lt_of_ge hlo.le) hhi

theorem secondInputInheritedOuterCollar_separated (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2)
    (hs : secondInputDilation r hr < 1 / 16) :
    Pairwise fun i j : Fin 4 ↦ Disjoint (secondInputInheritedOuterCollar r hr hr' i)
      (secondInputInheritedOuterCollar r hr hr' j) := by
  intro i j hij
  by_cases h : secondInputEndVertex i = secondInputEndVertex j
  · rw [Set.disjoint_left]
    rintro z ⟨w, hw, hwe⟩ ⟨v, hv, hve⟩
    rw [← h] at hve
    have he := (secondInputEndGauge r hr hr' (secondInputEndVertex i)).inverse.1.injOn hw.2 hv.2
      (hwe.trans hve.symm)
    exact (Set.disjoint_left.mp (oneNodeOuterCollar_separated (secondEndMarks_ne_of_same_vertex hij h)))
      hw (he.symm ▸ hv)
  · rcases vertex_zero_or_one (secondInputEndVertex i) with hi | hi
    · have hj : secondInputEndVertex j = 1 := (vertex_zero_or_one _).resolve_left
        (fun hj ↦ h (hi.trans hj.symm))
      exact secondOuterCollar_cross_disjoint r hr hr' hs hi hj
    · have hj : secondInputEndVertex j = 0 := (vertex_zero_or_one _).resolve_right
        (fun hj ↦ h (hi.trans hj.symm))
      exact (secondOuterCollar_cross_disjoint r hr hr' hs hj hi).symm

variable (A : Fin 2 → ∀ i : Fin 3, StripLikeEnd normalizedTriangle i)
  (hA : ∀ v i, MapsTo (A v i).toFun (endHalfStrip (decide (i = 0))) (oneNodeOuterCollar i))

include hA in
private theorem secondTransferredEnd_mapsTo_surface (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2)
    (hs : secondInputDilation r hr < 1 / 16) (i : Fin 4) :
    MapsTo ((secondInputEndGauge r hr hr' (secondInputEndVertex i)).toFun ∘
      (A (secondInputEndVertex i) (secondInputEndMark i)).toFun)
      (endHalfStrip (decide (secondInputEndMark i = 0))) (secondInputParent r hr hr').val.surface := by
  intro q hq
  let g := secondInputEndGauge r hr hr' (secondInputEndVertex i)
  have hsurface := (A (secondInputEndVertex i) (secondInputEndMark i)).mapsTo_surface hq
  refine ⟨g.mapsTo_closed hsurface.1, ?_⟩
  rintro ⟨j, hj⟩
  have hj' := (secondInputEndGauge_puncture r hr hr' j).trans hj
  by_cases hv : secondInputEndVertex i = secondInputEndVertex j
  · rw [← hv] at hj'
    have he := g.inverse.1.injOn
      (sphere_subset_closedBall (normalizedTriangle.puncture_mem_discBoundary (secondInputEndMark j)))
      hsurface.1 hj'
    exact hsurface.2 ⟨secondInputEndMark j, he⟩
  · have hij : i ≠ j := fun h ↦ hv (congrArg secondInputEndVertex h)
    exact (Set.disjoint_left.mp (secondInputInheritedOuterCollar_separated r hr hr' hs hij))
      ⟨_, hA _ _ hq, rfl⟩ ⟨_, puncture_mem_outerCollar (secondInputEndMark j), hj'⟩

/-- The actual selected exterior chart in the normalized second-input parent. -/
def secondInputTransportedEndChart (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2)
    (hs : secondInputDilation r hr < 1 / 16) (i : Fin 4) :
    StripLikeEnd (secondInputParent r hr hr').val i :=
  (A (secondInputEndVertex i) (secondInputEndMark i)).transportMarked
    (secondInputEndGauge r hr hr' (secondInputEndVertex i)) (secondInputEndGauge_puncture r hr hr' i)
    (secondEndMark_output i) (secondTransferredEnd_mapsTo_surface A hA r hr hr' hs i)

theorem secondInputTransportedEndChart_apply (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2)
    (hs : secondInputDilation r hr < 1 / 16) (i : Fin 4) (q : ℝ × ℝ) :
    (secondInputTransportedEndChart A hA r hr hr' hs i).toFun q =
      (secondInputEndGauge r hr hr' (secondInputEndVertex i)).toFun
        ((A (secondInputEndVertex i) (secondInputEndMark i)).toFun q) := by
  rw [secondInputTransportedEndChart, Floer.StripLikeEnd.transportMarked_apply]

theorem secondInputTransportedEndChart_mapsTo_outerCollar (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2)
    (hs : secondInputDilation r hr < 1 / 16) (i : Fin 4) :
    MapsTo (secondInputTransportedEndChart A hA r hr hr' hs i).toFun
      (endHalfStrip (decide (i = 0))) (secondInputInheritedOuterCollar r hr hr' i) := by
  intro q hq
  have hqi : q ∈ endHalfStrip (decide (secondInputEndMark i = 0)) :=
    (decide_eq_decide.mpr (secondEndMark_output i)).symm ▸ hq
  rw [secondInputTransportedEndChart_apply]
  exact ⟨_, hA _ _ hqi, rfl⟩

theorem secondInputTransportedEndChart_separated (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2)
    (hs : secondInputDilation r hr < 1 / 16) :
    Pairwise fun i j : Fin 4 ↦
      Disjoint ((secondInputTransportedEndChart A hA r hr hr' hs i).toFun ''
          endHalfStrip (decide (i = 0)))
        ((secondInputTransportedEndChart A hA r hr hr' hs j).toFun '' endHalfStrip (decide (j = 0))) := by
  intro i j hij
  exact (secondInputInheritedOuterCollar_separated r hr hr' hs hij).mono
    (secondInputTransportedEndChart_mapsTo_outerCollar A hA r hr hr' hs i).image_subset
    (secondInputTransportedEndChart_mapsTo_outerCollar A hA r hr hr' hs j).image_subset

theorem secondInputTransportedEndChart_pullback (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2)
    (hs : secondInputDilation r hr < 1 / 16) (i : Fin 4) {q : ℝ × ℝ}
    (hq : q ∈ endHalfStrip (decide (i = 0))) :
    (secondInputEndGauge r hr hr' (secondInputEndVertex i)).invFun
      ((secondInputTransportedEndChart A hA r hr hr' hs i).toFun q) =
        (A (secondInputEndVertex i) (secondInputEndMark i)).toFun q := by
  have hqi : q ∈ endHalfStrip (decide (secondInputEndMark i = 0)) :=
    (decide_eq_decide.mpr (secondEndMark_output i)).symm ▸ hq
  rw [secondInputTransportedEndChart_apply]
  exact (secondInputEndGauge r hr hr' (secondInputEndVertex i)).inverse.1
    ((A (secondInputEndVertex i) (secondInputEndMark i)).mapsTo_surface hqi).1

end JainFirst.NativeInterface.V2.CommonOutputSewing
