module

public import JainFirst.NativeInterface.V2.OneNodeWideInheritedEnds
public import JainFirst.Floer.OneNodeHamiltonianCoordinates
import all JainFirst.NativeInterface.V2.OneNodeWideInheritedEnds
import all JainFirst.NativeInterface.V2.OneNodeCollarSupports
import all JainFirst.NativeInterface.V2.OneNodeInheritedEnds
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-!
The first-input collars and inverse gauges extend beyond the range of the
positive sewing chart. The physical dilation is used directly on this larger
interval, and restriction recovers the original transported half-strips.
-/

open Complex Function Metric Set TauCeti
open scoped ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

/-- The actual marked smoothing on the enlarged first-input interval. -/
def oneNodeRawParentDomain (s : ℝ) (hs : 0 < s) (hlim : s < 1 / 3) : Domain 3 :=
  gluedQuadrilateral s hs (hlim.trans (by norm_num))

theorem oneNodeRawParentDomain_normalized (s : ℝ) (hs : 0 < s) (hlim : s < 1 / 3) :
    oneNodeRawParentDomain s hs hlim ∈ NormalizedDomain 3 :=
  quadrilateral_mem _ (movingMark_mem hs (hlim.trans (by norm_num)))

theorem oneNodeScale_lt_oneThird (t : ℝ) : oneNodeScale t < 1 / 3 :=
  (oneNodeScale_lt t).trans (by norm_num)

theorem oneNodeRawParentDomain_atParameter (u : SewingParameters 1 0) (hu : SewingPositive u) :
    oneNodeRawParentDomain (oneNodeScale (u.1 0)) (oneNodePositiveScale u hu) (oneNodeScale_lt_oneThird _) =
      oneNodeParentDomain u :=
  (oneNodeParentDomain_pos u hu).symm

theorem oneNodeRawGauge_atParameter (v : Fin 2) (u : SewingParameters 1 0) (hu : SewingPositive u) :
    oneNodeGauge v (oneNodeScale (u.1 0)) (oneNodePositiveScale u hu) = oneNodeSewingGauge v u := by
  rw [oneNodeSewingGauge, dite_eq_left hu]
  rfl

/-- The physical first-input scale, defined across the entire normalized interval. -/
def oneNodeNormalizedScale (d : NormalizedDomain 3) : ℝ := recoverScale d

theorem oneNodeNormalizedScale_continuous : Continuous oneNodeNormalizedScale :=
  continuous_recoverScale

theorem oneNodeNormalizedScale_family_contDiff {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {U : Set A} {d : A → NormalizedDomain 3}
    (hd : ContDiffOn ℝ ∞ (fun x ↦ (d x).val.angle 2) U) :
    ContDiffOn ℝ ∞ (fun x ↦ oneNodeNormalizedScale (d x)) U := by
  have hcoordinate : ContDiffOn ℝ ∞ (fun t : ℝ ↦ (boundaryCayleyCoordinate t - a) / separation)
      (Ioo 0 (2 * Real.pi)) := by
    intro t ht
    apply ContDiffAt.contDiffWithinAt
    have hhalf : ContDiffAt ℝ ∞ (fun x : ℝ ↦ x / 2) t := (contDiff_id.div_const _).contDiffAt
    have hsin : Real.sin (t / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])).ne'
    unfold boundaryCayleyCoordinate
    exact ((((Real.contDiff_cos.contDiffAt.comp t hhalf).neg.div
      (Real.contDiff_sin.contDiffAt.comp t hhalf) hsin).sub contDiffAt_const).div_const _)
  exact hcoordinate.comp hd (fun x _ ↦ normalized_angle_two_mem (d x))

theorem oneNodeNormalizedScale_pos (d : NormalizedDomain 3) : 0 < oneNodeNormalizedScale d :=
  recoverScale_pos d

theorem oneNodeNormalizedScale_atChart (u : SewingParameters 1 0) (hu : SewingPositive u) :
    oneNodeNormalizedScale (oneNodeSewingChart u) = oneNodeScale (u.1 0) :=
  recoverScale_normalizedOneNodeDomain hu

theorem oneNodeNormalizedScale_lt_quarter {d : NormalizedDomain 3} (hd : d ∈ oneNodeSewingChart.target) :
    oneNodeNormalizedScale d < 1 / 4 := recoverScale_lt hd

theorem oneNodeRawParentDomain_recover (d : NormalizedDomain 3) (hd : oneNodeNormalizedScale d < 1 / 3) :
    oneNodeRawParentDomain (oneNodeNormalizedScale d) (oneNodeNormalizedScale_pos d) hd = d.val := by
  have hc : movingMark (oneNodeNormalizedScale d) = boundaryCayleyCoordinate (d.val.angle 2) := by
    unfold oneNodeNormalizedScale recoverScale movingMark
    rw [div_mul_cancel₀ _ separation_pos.ne']
    ring
  have ha : (oneNodeRawParentDomain (oneNodeNormalizedScale d) (oneNodeNormalizedScale_pos d) hd).angle =
      d.val.angle := by
    funext i
    fin_cases i
    · exact d.property.1.symm
    · exact (d.property.2.2 1 rfl).symm
    · change boundaryCayleyAngle (movingMark (oneNodeNormalizedScale d)) = d.val.angle 2
      rw [hc, boundaryCayleyAngle_coordinate (normalized_angle_two_mem d)]
    · exact d.property.2.1.symm
  generalize oneNodeRawParentDomain (oneNodeNormalizedScale d) (oneNodeNormalizedScale_pos d) hd = e at ha ⊢
  rcases d with ⟨⟨angleD, _, _, _⟩, _⟩
  rcases e with ⟨angleE, _, _, _⟩
  change angleE = angleD at ha
  cases ha
  rfl

variable (s : ℝ) (hs : 0 < s) (hlim : s < 1 / 3)

private theorem raw_root_puncture_into_parent (i : Fin 3) :
    normalizedTriangle.puncture i = (oneNodeRawParentDomain s hs hlim).puncture (rootParentFlag i) := by
  fin_cases i
  · change normalizedTriangle.puncture 0 = (gluedQuadrilateral _ _ _).puncture 0
    rw [gluedQuadrilateral, triangle_puncture_0, quadrilateral_puncture_0]
  · change normalizedTriangle.puncture 1 = (gluedQuadrilateral _ _ _).puncture 1
    rw [gluedQuadrilateral, triangle_puncture_1, quadrilateral_puncture_1]
  · change normalizedTriangle.puncture 2 = (gluedQuadrilateral _ _ _).puncture 3
    rw [gluedQuadrilateral, triangle_puncture_2, quadrilateral_puncture_3]

private theorem raw_child_puncture_into_parent (i : Fin 3) :
    (oneNodeChildGauge s hs).toFun (normalizedTriangle.puncture i) =
      (oneNodeRawParentDomain s hs hlim).puncture (childParentFlag i) := by
  fin_cases i
  · change (oneNodeChildGauge _ _).toFun (normalizedTriangle.puncture 0) =
      (gluedQuadrilateral _ _ _).puncture 0
    rw [gluedQuadrilateral, triangle_puncture_0, quadrilateral_puncture_0, childGauge_one]
  · change (oneNodeChildGauge _ _).toFun (normalizedTriangle.puncture 1) =
      (gluedQuadrilateral _ _ _).puncture 1
    rw [gluedQuadrilateral, triangle_puncture_1, quadrilateral_puncture_1,
      childGauge_realCayley, sub_self, mul_zero, add_zero]
  · change (oneNodeChildGauge _ _).toFun (normalizedTriangle.puncture 2) =
      (gluedQuadrilateral _ _ _).puncture 2
    rw [gluedQuadrilateral, triangle_puncture_2, quadrilateral_puncture_2, childGauge_realCayley]
    rfl

theorem oneNodeRawParent_surface_subset_root :
    (oneNodeRawParentDomain s hs hlim).surface ⊆ normalizedTriangle.surface := by
  intro z hz
  refine ⟨hz.1, ?_⟩
  rintro ⟨i, hi⟩
  exact hz.2 ⟨rootParentFlag i, (raw_root_puncture_into_parent s hs hlim i).symm.trans hi⟩

theorem oneNodeRawChild_inv_mapsTo_surface :
    MapsTo (oneNodeChildGauge s hs).invFun (oneNodeRawParentDomain s hs hlim).surface
      normalizedTriangle.surface := by
  let g := oneNodeChildGauge s hs
  intro z hz
  refine ⟨g.mapsTo_closed_inv hz.1, ?_⟩
  rintro ⟨i, hi⟩
  exact hz.2 ⟨childParentFlag i, (raw_child_puncture_into_parent s hs hlim i).symm.trans
    ((congrArg g.toFun hi).trans (g.inverse.2 hz.1))⟩

private theorem raw_gauge_external_puncture (i : Fin 4) :
    (oneNodeGauge (oneNodeEndVertex i) s hs).toFun (normalizedTriangle.puncture (oneNodeEndMark i)) =
      (oneNodeRawParentDomain s hs hlim).puncture i := by
  fin_cases i
  · exact raw_root_puncture_into_parent s hs hlim 0
  · exact raw_child_puncture_into_parent s hs hlim 1
  · exact raw_child_puncture_into_parent s hs hlim 2
  · exact raw_root_puncture_into_parent s hs hlim 2

/-- The enlarged inherited support in raw parent coordinates. -/
def oneNodeRawOuterCollar (s : ℝ) (hs : 0 < s) (i : Fin 4) : Set ℂ :=
  (oneNodeGauge (oneNodeEndVertex i) s hs).toFun '' oneNodeOuterCollar (oneNodeEndMark i)

include hlim in
private theorem raw_childImage_below_root_external {j : Fin 3} (hj : j ≠ 0) {z : ℂ}
    (hz : z ∈ oneNodeOuterCollar j) :
    ‖oneNodeRootCoordinate ((oneNodeChildGauge s hs).toFun z)‖ < 3 * oneNodeCayleyGap / 4 := by
  calc
    ‖oneNodeRootCoordinate ((oneNodeChildGauge s hs).toFun z)‖ = s * ‖oneNodeRootCoordinate z‖ := by
      rw [← oneNodeCayleyOffset_eq_rootCoordinate,
        oneNodeChildGauge_offset s hs hz.2 (childCollar_ne_one hj hz), norm_mul, norm_real,
        Real.norm_eq_abs, abs_of_pos hs]
    _ < s * (5 * oneNodeCayleyGap / 4) :=
      mul_lt_mul_of_pos_left (oneNodeChildOuterCollar_below_neck hj hz) hs
    _ < (1 / 3) * (5 * oneNodeCayleyGap / 4) :=
      mul_lt_mul_of_pos_right hlim (by linarith [oneNodeCayleyGap_pos])
    _ < 3 * oneNodeCayleyGap / 4 := by linarith [oneNodeCayleyGap_pos]

include hlim in
private theorem raw_outerCollar_cross_disjoint {i j : Fin 4}
    (hi : oneNodeEndVertex i = 0) (hj : oneNodeEndVertex j = 1) :
    Disjoint (oneNodeRawOuterCollar s hs i) (oneNodeRawOuterCollar s hs j) := by
  rw [Set.disjoint_left]
  rintro z ⟨w, hw, hew⟩ ⟨v, hv, hev⟩
  rw [hi] at hew
  have hew' : w = z := hew
  subst w
  rw [hj] at hev
  have hev' : (oneNodeChildGauge s hs).toFun v = z := hev
  have hne := hev' ▸ child_image_collar_ne_one s hs (childEndMark_ne_nodal hj) hv
  exact (not_lt_of_ge (oneNodeRootOuterCollar_above_neck (rootEndMark_ne_nodal hi) hw hne).le)
    (hev' ▸ raw_childImage_below_root_external s hs hlim (childEndMark_ne_nodal hj) hv)

include hlim in
theorem oneNodeRawOuterCollar_separated :
    Pairwise fun i j : Fin 4 ↦ Disjoint (oneNodeRawOuterCollar s hs i) (oneNodeRawOuterCollar s hs j) := by
  intro i j hij
  by_cases h : oneNodeEndVertex i = oneNodeEndVertex j
  · rw [Set.disjoint_left]
    rintro z ⟨w, hw, hwe⟩ ⟨v, hv, hve⟩
    rw [← h] at hve
    have he := (oneNodeGauge (oneNodeEndVertex i) s hs).inverse.1.injOn hw.2 hv.2 (hwe.trans hve.symm)
    exact (Set.disjoint_left.mp (oneNodeOuterCollar_separated (marks_ne_of_same_vertex hij h)))
      hw (he.symm ▸ hv)
  · rcases vertex_zero_or_one (oneNodeEndVertex i) with hi | hi
    · have hj := (vertex_zero_or_one (oneNodeEndVertex j)).resolve_left (fun hj ↦ h (hi.trans hj.symm))
      exact raw_outerCollar_cross_disjoint s hs hlim hi hj
    · have hj := (vertex_zero_or_one (oneNodeEndVertex j)).resolve_right (fun hj ↦ h (hi.trans hj.symm))
      exact (raw_outerCollar_cross_disjoint s hs hlim hj hi).symm

variable (A : Fin 2 → ∀ i : Fin 3, StripLikeEnd normalizedTriangle i)
  (hA : ∀ v i, MapsTo (A v i).toFun (endHalfStrip (decide (i = 0))) (oneNodeOuterCollar i))

include hA in
private theorem raw_transferredEnd_mapsTo_surface (i : Fin 4) :
    MapsTo ((oneNodeGauge (oneNodeEndVertex i) s hs).toFun ∘
      (A (oneNodeEndVertex i) (oneNodeEndMark i)).toFun)
      (endHalfStrip (decide (oneNodeEndMark i = 0))) (oneNodeRawParentDomain s hs hlim).surface := by
  intro q hq
  have hsurface := (A (oneNodeEndVertex i) (oneNodeEndMark i)).mapsTo_surface hq
  refine ⟨(oneNodeGauge (oneNodeEndVertex i) s hs).mapsTo_closed hsurface.1, ?_⟩
  rintro ⟨j, hj⟩
  have hj' := (raw_gauge_external_puncture s hs hlim j).trans hj
  by_cases hv : oneNodeEndVertex i = oneNodeEndVertex j
  · rw [← hv] at hj'
    have he := (oneNodeGauge (oneNodeEndVertex i) s hs).inverse.1.injOn
      (sphere_subset_closedBall (normalizedTriangle.puncture_mem_discBoundary (oneNodeEndMark j)))
      hsurface.1 hj'
    exact hsurface.2 ⟨oneNodeEndMark j, he⟩
  · have hij : i ≠ j := fun h ↦ hv (congrArg oneNodeEndVertex h)
    exact (Set.disjoint_left.mp (oneNodeRawOuterCollar_separated s hs hlim hij))
      ⟨_, hA _ _ hq, rfl⟩ ⟨_, puncture_mem_outerCollar (oneNodeEndMark j), hj'⟩

/-- The four transported charts on a smoothing in the larger interval. -/
def oneNodeRawTransportedEndChart (i : Fin 4) : StripLikeEnd (oneNodeRawParentDomain s hs hlim) i :=
  (A (oneNodeEndVertex i) (oneNodeEndMark i)).transportMarked (oneNodeGauge (oneNodeEndVertex i) s hs)
    (raw_gauge_external_puncture s hs hlim i) (endMark_output i)
    (raw_transferredEnd_mapsTo_surface s hs hlim A hA i)

theorem oneNodeRawTransportedEndChart_apply (i : Fin 4) (q : ℝ × ℝ) :
    (oneNodeRawTransportedEndChart s hs hlim A hA i).toFun q =
      (oneNodeGauge (oneNodeEndVertex i) s hs).toFun ((A (oneNodeEndVertex i) (oneNodeEndMark i)).toFun q) := by
  rw [oneNodeRawTransportedEndChart, StripLikeEnd.transportMarked_apply]

theorem oneNodeRawTransportedEndChart_mapsTo_outerCollar (i : Fin 4) :
    MapsTo (oneNodeRawTransportedEndChart s hs hlim A hA i).toFun (endHalfStrip (decide (i = 0)))
      (oneNodeRawOuterCollar s hs i) := by
  intro q hq
  have hqi : q ∈ endHalfStrip (decide (oneNodeEndMark i = 0)) :=
    (decide_eq_decide.mpr (endMark_output i)).symm ▸ hq
  rw [oneNodeRawTransportedEndChart_apply]
  exact ⟨_, hA _ _ hqi, rfl⟩

theorem oneNodeRawTransportedEndChart_separated :
    Pairwise fun i j : Fin 4 ↦
      Disjoint ((oneNodeRawTransportedEndChart s hs hlim A hA i).toFun '' endHalfStrip (decide (i = 0)))
        ((oneNodeRawTransportedEndChart s hs hlim A hA j).toFun '' endHalfStrip (decide (j = 0))) := by
  intro i j hij
  exact (oneNodeRawOuterCollar_separated s hs hlim hij).mono
    (oneNodeRawTransportedEndChart_mapsTo_outerCollar s hs hlim A hA i).image_subset
    (oneNodeRawTransportedEndChart_mapsTo_outerCollar s hs hlim A hA j).image_subset

theorem oneNodeRawTransportedEndChart_root_above_neck {i : Fin 4} (hi : oneNodeEndVertex i = 0)
    {q : ℝ × ℝ} (hq : q ∈ endHalfStrip (decide (i = 0))) :
    3 * oneNodeCayleyGap / 4 < ‖oneNodeRootCoordinate
      ((oneNodeRawTransportedEndChart s hs hlim A hA i).toFun q)‖ := by
  let B := oneNodeRawTransportedEndChart s hs hlim A hA i
  have hne := contour_ne_one (oneNodeRawParent_surface_subset_root s hs hlim (B.mapsTo_surface hq))
  obtain ⟨z, hz, he⟩ := oneNodeRawTransportedEndChart_mapsTo_outerCollar s hs hlim A hA i hq
  rw [hi] at he
  have he' : z = B.toFun q := he
  rw [← he']
  exact oneNodeRootOuterCollar_above_neck (rootEndMark_ne_nodal hi) hz (he'.symm ▸ hne)

theorem oneNodeRawTransportedEndChart_child_below_neck {i : Fin 4} (hi : oneNodeEndVertex i = 1)
    {q : ℝ × ℝ} (hq : q ∈ endHalfStrip (decide (i = 0))) :
    ‖oneNodeRootCoordinate ((oneNodeRawTransportedEndChart s hs hlim A hA i).toFun q)‖ <
      oneNodeCayleyGap / 2 := by
  obtain ⟨z, hz, he⟩ := oneNodeRawTransportedEndChart_mapsTo_outerCollar s hs hlim A hA i hq
  rw [hi] at he
  have he' : (oneNodeChildGauge s hs).toFun z = (oneNodeRawTransportedEndChart s hs hlim A hA i).toFun q := he
  rw [← he', ← oneNodeCayleyOffset_eq_rootCoordinate,
    oneNodeChildGauge_offset s hs hz.2 (childCollar_ne_one (childEndMark_ne_nodal hi) hz), norm_mul,
    norm_real, Real.norm_eq_abs, abs_of_pos hs, oneNodeCayleyOffset_eq_rootCoordinate]
  have hb := mul_lt_mul_of_pos_left (oneNodeChildOuterCollar_below_neck (childEndMark_ne_nodal hi) hz) hs
  have hsmall := mul_lt_mul_of_pos_right hlim
    (by linarith [oneNodeCayleyGap_pos] : 0 < 5 * oneNodeCayleyGap / 4)
  linarith [oneNodeCayleyGap_pos]

theorem oneNodeRawTransportedEndChart_atParameter
    (u : SewingParameters 1 0) (hu : SewingPositive u) (i : Fin 4) :
    HEq (oneNodeRawTransportedEndChart (oneNodeScale (u.1 0)) (oneNodePositiveScale u hu)
      (oneNodeScale_lt_oneThird _)
      A hA i) (oneNodeTransportedEndChart A hA u hu i) := by
  have he {d e : Domain 3} (h : d = e) (B : StripLikeEnd d i) (C : StripLikeEnd e i)
      (hf : B.toFun = C.toFun) : HEq B C := by
    subst e
    apply heq_of_eq
    cases B
    cases C
    cases hf
    rfl
  apply he (oneNodeRawParentDomain_atParameter u hu)
  funext q
  rw [oneNodeRawTransportedEndChart_apply, oneNodeTransportedEndChart_apply, oneNodeRawGauge_atParameter _ u hu]

end JainFirst.NativeInterface.V2
