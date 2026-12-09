module

public import JainFirst.NativeInterface.V2.OneNodeWideCollars
import all JainFirst.NativeInterface.V2.OneNodeWideCollars
import all JainFirst.NativeInterface.V2.OneNodeCollarSupports
import all JainFirst.NativeInterface.V2.OneNodeInheritedEnds
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-!
The fixed-width collar separation applies on the full positive sewing
interval. Thus the inherited charts can be used on every smooth fibre of
the existing first-input patch.
-/

open Complex Function Metric Set TauCeti

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.StableStrip

set_option backward.isDefEq.respectTransparency false

/-- The enlarged inherited support in the parent coordinates. -/
def oneNodeInheritedOuterCollar (u : SewingParameters 1 0) (i : Fin 4) : Set ℂ :=
  (oneNodeSewingGauge (oneNodeEndVertex i) u).toFun '' oneNodeOuterCollar (oneNodeEndMark i)

theorem oneNodeInheritedOuterCollar_isCompact (u : SewingParameters 1 0) (i : Fin 4) :
    IsCompact (oneNodeInheritedOuterCollar u i) :=
  (oneNodeOuterCollar_isCompact _).image_of_continuousOn
    ((oneNodeSewingGauge (oneNodeEndVertex i) u).continuous.mono (fun _ hz ↦ hz.2))

private theorem rootEndMark_ne_nodal {i : Fin 4} (h : oneNodeEndVertex i = 0) :
    oneNodeEndMark i ≠ 1 :=
  (by decide : ∀ i, oneNodeEndVertex i = 0 → oneNodeEndMark i ≠ 1) i h

private theorem childEndMark_ne_nodal {i : Fin 4} (h : oneNodeEndVertex i = 1) :
    oneNodeEndMark i ≠ 0 :=
  (by decide : ∀ i, oneNodeEndVertex i = 1 → oneNodeEndMark i ≠ 0) i h

private theorem vertex_zero_or_one (v : Fin 2) : v = 0 ∨ v = 1 := by
  fin_cases v
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem childImage_below_root_external (u : SewingParameters 1 0)
    (hu : SewingPositive u) {j : Fin 3} (hj : j ≠ 0) {z : ℂ} (hz : z ∈ oneNodeOuterCollar j) :
    ‖oneNodeRootCoordinate ((oneNodeChildGauge (scaleAt u) (scaleAt_pos hu)).toFun z)‖ <
      3 * oneNodeCayleyGap / 4 := by
  let s := scaleAt u
  have hs : 0 < s := scaleAt_pos hu
  have hgap := oneNodeCayleyGap_pos
  calc
    ‖oneNodeRootCoordinate ((oneNodeChildGauge s hs).toFun z)‖ =
        s * ‖oneNodeRootCoordinate z‖ := by
      rw [← oneNodeCayleyOffset_eq_rootCoordinate,
        oneNodeChildGauge_offset s hs hz.2 (childCollar_ne_one hj hz), norm_mul, norm_real,
        Real.norm_eq_abs, abs_of_pos hs]
    _ < s * (5 * oneNodeCayleyGap / 4) :=
      mul_lt_mul_of_pos_left (oneNodeChildOuterCollar_below_neck hj hz) hs
    _ < (1 / 4) * (5 * oneNodeCayleyGap / 4) :=
      mul_lt_mul_of_pos_right (scaleAt_lt u) (by positivity)
    _ < 3 * oneNodeCayleyGap / 4 := by linarith

private theorem inheritedOuterCollar_cross_disjoint (u : SewingParameters 1 0)
    (hu : SewingPositive u) {i j : Fin 4} (hi : oneNodeEndVertex i = 0) (hj : oneNodeEndVertex j = 1) :
    Disjoint (oneNodeInheritedOuterCollar u i) (oneNodeInheritedOuterCollar u j) := by
  rw [Set.disjoint_left]
  rintro z ⟨w, hw, hew⟩ ⟨v, hv, hev⟩
  rw [hi, oneNodeSewingGauge, dite_eq_left hu] at hew
  have hew' : w = z := hew
  subst w
  rw [hj, oneNodeSewingGauge, dite_eq_left hu] at hev
  have hev' : (oneNodeChildGauge (scaleAt u) (scaleAt_pos hu)).toFun v = z := hev
  have hzne : z ≠ 1 := hev' ▸ child_image_collar_ne_one _ _ (childEndMark_ne_nodal hj) hv
  have hlo := oneNodeRootOuterCollar_above_neck (rootEndMark_ne_nodal hi) hw hzne
  have hhi := childImage_below_root_external u hu (childEndMark_ne_nodal hj) hv
  exact (not_lt_of_ge hlo.le) (hev' ▸ hhi)

/-- All four enlarged inherited supports are pairwise disjoint at every
positive sewing parameter. -/
theorem oneNodeInheritedOuterCollar_separated (u : SewingParameters 1 0) (hu : SewingPositive u) :
    Pairwise fun i j : Fin 4 ↦ Disjoint (oneNodeInheritedOuterCollar u i)
      (oneNodeInheritedOuterCollar u j) := by
  intro i j hij
  by_cases h : oneNodeEndVertex i = oneNodeEndVertex j
  · rw [Set.disjoint_left]
    rintro z ⟨w, hw, hwe⟩ ⟨v, hv, hve⟩
    rw [← h] at hve
    have he := (oneNodeSewingGauge (oneNodeEndVertex i) u).inverse.1.injOn hw.2 hv.2
      (hwe.trans hve.symm)
    exact (Set.disjoint_left.mp (oneNodeOuterCollar_separated (marks_ne_of_same_vertex hij h)))
      hw (he.symm ▸ hv)
  · rcases vertex_zero_or_one (oneNodeEndVertex i) with hi | hi
    · have hj : oneNodeEndVertex j = 1 := (vertex_zero_or_one _).resolve_left
        (fun hj ↦ h (hi.trans hj.symm))
      exact inheritedOuterCollar_cross_disjoint u hu hi hj
    · have hj : oneNodeEndVertex j = 0 := (vertex_zero_or_one _).resolve_right
        (fun hj ↦ h (hi.trans hj.symm))
      exact (inheritedOuterCollar_cross_disjoint u hu hj hi).symm

private theorem puncture_mem_outerCollar (i : Fin 3) : normalizedTriangle.puncture i ∈ oneNodeOuterCollar i :=
  ⟨mem_closedBall_self (by positivity [triangleRadius_pos]),
    sphere_subset_closedBall (normalizedTriangle.puncture_mem_discBoundary i)⟩

variable (A : Fin 2 → ∀ i : Fin 3, StripLikeEnd normalizedTriangle i)
  (hA : ∀ v i, MapsTo (A v i).toFun (endHalfStrip (decide (i = 0))) (oneNodeOuterCollar i))

include hA in
private theorem wideTransferredEnd_mapsTo_surface (u : SewingParameters 1 0)
    (hu : SewingPositive u) (i : Fin 4) :
    MapsTo ((oneNodeSewingGauge (oneNodeEndVertex i) u).toFun ∘
      (A (oneNodeEndVertex i) (oneNodeEndMark i)).toFun)
      (endHalfStrip (decide (oneNodeEndMark i = 0))) (oneNodeParentDomain u).surface := by
  intro q hq
  have hsurface := (A (oneNodeEndVertex i) (oneNodeEndMark i)).mapsTo_surface hq
  refine ⟨(oneNodeSewingGauge (oneNodeEndVertex i) u).mapsTo_closed hsurface.1, ?_⟩
  rintro ⟨j, hj⟩
  have hj' := (gauge_external_puncture u hu j).trans hj
  by_cases hv : oneNodeEndVertex i = oneNodeEndVertex j
  · rw [← hv] at hj'
    have he := (oneNodeSewingGauge (oneNodeEndVertex i) u).inverse.1.injOn
      (sphere_subset_closedBall (normalizedTriangle.puncture_mem_discBoundary (oneNodeEndMark j)))
      hsurface.1 hj'
    exact hsurface.2 ⟨oneNodeEndMark j, he⟩
  · have hij : i ≠ j := fun h ↦ hv (congrArg oneNodeEndVertex h)
    exact (Set.disjoint_left.mp (oneNodeInheritedOuterCollar_separated u hu hij))
      ⟨_, hA _ _ hq, rfl⟩ ⟨_, puncture_mem_outerCollar (oneNodeEndMark j), hj'⟩

/-- Transport the selected collar-local half-strip at every positive smoothing scale. -/
def oneNodeTransportedEndChart (u : SewingParameters 1 0) (hu : SewingPositive u) (i : Fin 4) :
    StripLikeEnd (oneNodeParentDomain u) i :=
  (A (oneNodeEndVertex i) (oneNodeEndMark i)).transportMarked
    (oneNodeSewingGauge (oneNodeEndVertex i) u) (gauge_external_puncture u hu i) (endMark_output i)
    (wideTransferredEnd_mapsTo_surface A hA u hu i)

theorem oneNodeTransportedEndChart_apply (u : SewingParameters 1 0) (hu : SewingPositive u)
    (i : Fin 4) (q : ℝ × ℝ) :
    (oneNodeTransportedEndChart A hA u hu i).toFun q =
      (oneNodeSewingGauge (oneNodeEndVertex i) u).toFun
        ((A (oneNodeEndVertex i) (oneNodeEndMark i)).toFun q) := by
  rw [oneNodeTransportedEndChart, Floer.StripLikeEnd.transportMarked_apply]

theorem oneNodeTransportedEndChart_mapsTo_outerCollar (u : SewingParameters 1 0)
    (hu : SewingPositive u) (i : Fin 4) :
    MapsTo (oneNodeTransportedEndChart A hA u hu i).toFun (endHalfStrip (decide (i = 0)))
      (oneNodeInheritedOuterCollar u i) := by
  intro q hq
  have hqi : q ∈ endHalfStrip (decide (oneNodeEndMark i = 0)) :=
    (decide_eq_decide.mpr (endMark_output i)).symm ▸ hq
  rw [oneNodeTransportedEndChart_apply]
  exact ⟨_, hA _ _ hqi, rfl⟩

theorem oneNodeTransportedEndChart_separated (u : SewingParameters 1 0) (hu : SewingPositive u) :
    Pairwise fun i j : Fin 4 ↦
      Disjoint ((oneNodeTransportedEndChart A hA u hu i).toFun '' endHalfStrip (decide (i = 0)))
        ((oneNodeTransportedEndChart A hA u hu j).toFun '' endHalfStrip (decide (j = 0))) := by
  intro i j hij
  exact (oneNodeInheritedOuterCollar_separated u hu hij).mono
    (oneNodeTransportedEndChart_mapsTo_outerCollar A hA u hu i).image_subset
    (oneNodeTransportedEndChart_mapsTo_outerCollar A hA u hu j).image_subset

theorem oneNodeTransportedEndChart_pullback (u : SewingParameters 1 0) (hu : SewingPositive u)
    (i : Fin 4) {q : ℝ × ℝ} (hq : q ∈ endHalfStrip (decide (i = 0))) :
    (oneNodeSewingGauge (oneNodeEndVertex i) u).invFun
      ((oneNodeTransportedEndChart A hA u hu i).toFun q) =
      (A (oneNodeEndVertex i) (oneNodeEndMark i)).toFun q := by
  have hqi : q ∈ endHalfStrip (decide (oneNodeEndMark i = 0)) :=
    (decide_eq_decide.mpr (endMark_output i)).symm ▸ hq
  rw [oneNodeTransportedEndChart_apply]
  exact (oneNodeSewingGauge (oneNodeEndVertex i) u).inverse.1
    ((A (oneNodeEndVertex i) (oneNodeEndMark i)).mapsTo_surface hqi).1

/-- The radial component chart specialization on the full positive interval. -/
def oneNodeWideInheritedEndChart (u : SewingParameters 1 0) (hu : SewingPositive u) (i : Fin 4) :
    StripLikeEnd (oneNodeParentDomain u) i :=
  oneNodeTransportedEndChart (fun _ ↦ stableEndChart normalizedTriangle)
    (fun _ ↦ oneNodeStableEnd_mapsTo_outerCollar) u hu i

theorem oneNodeWideInheritedEndChart_eq (u : SewingParameters 1 0) (hu : SewingPositive u)
    (hsmall : oneNodeScale (u.1 0) < oneNodeEndScale) (i : Fin 4) :
    oneNodeWideInheritedEndChart u hu i = oneNodeInheritedEndChart u hu hsmall i := by
  unfold oneNodeWideInheritedEndChart oneNodeTransportedEndChart oneNodeInheritedEndChart
  rfl

end JainFirst.NativeInterface.V2
