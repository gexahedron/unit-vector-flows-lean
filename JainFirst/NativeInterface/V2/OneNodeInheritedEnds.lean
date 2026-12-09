module

public import JainFirst.NativeInterface.V2.OneNodeRecovery
public import JainFirst.Floer.StableStripEnds
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.Floer.Cards.ClassInvariantEnds
import JainFirst.Floer.Cards.MinimalDiscCompactnessClass

/-!
Choose the four external end charts of the first-input one-node smoothing by
transporting the fixed charts of its two triangles. The root charts are not
shortened when the child marks collide.
-/

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.Floer.StripLikeEnd

set_option backward.isDefEq.respectTransparency false

/-- Transport a single marked end into another marked disc. The surface
condition is local to this end and permits the other punctures to change. -/
def transportMarked {n m : ℕ} {d : PolygonDomain n} {e : PolygonDomain m}
    {i : Fin (n + 1)} {j : Fin (m + 1)} (A : StripLikeEnd d i) (g : DiscAutomorphism)
    (hmark : g.toFun (d.puncture i) = e.puncture j) (hout : (i = 0) ↔ (j = 0))
    (hmap : MapsTo (g.toFun ∘ A.toFun) (endHalfStrip (decide (i = 0))) e.surface) :
    StripLikeEnd e j := by
  have hb : decide (i = 0) = decide (j = 0) := decide_eq_decide.mpr hout
  have hclosed : MapsTo A.toFun (endHalfStrip (decide (i = 0))) closedDisc :=
    fun _ hp ↦ (A.mapsTo_surface hp).1
  refine
    { toFun := g.toFun ∘ A.toFun
      smooth := hb ▸ g.contDiffOn_closedDisc.comp A.smooth hclosed
      inj := hb ▸ g.inverse.1.injOn.comp A.inj hclosed
      boundary := ?_
      mapsTo_surface := hb ▸ hmap
      mapsTo_interior := ?_
      conformal := ?_
      tendsTo_puncture := ?_
      neighborhood := ?_ }
  · intro p hp ht
    exact g.boundary (A.boundary p (hb.symm ▸ hp) ht)
  · intro p hp
    exact g.interior (A.mapsTo_interior p (hb.symm ▸ hp))
  · intro p hp
    have hq : p ∈ interior (endHalfStrip (decide (i = 0))) := hb.symm ▸ hp
    have ha : DifferentiableAt ℝ A.toFun p :=
      (A.smooth.contDiffAt (mem_interior_iff_mem_nhds.mp hq)).differentiableAt (by simp)
    have hg := (g.holomorphic.differentiableAt
      (isOpen_ball.mem_nhds (A.mapsTo_interior p hq))).hasDerivAt.hasFDerivAt
    have hd := (hg.restrictScalars ℝ).comp p ha.hasFDerivAt
    rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      A.conformal p hq]
    simp [smul_eq_mul, mul_assoc]
  · rw [← hb, ← hmark]
    refine UniformContinuousOn.comp_tendstoUniformlyOn_eventually ?_
      (fun _ _ ↦ sphere_subset_closedBall (d.puncture_mem_discBoundary i))
      (isCompact_closedBall _ _ |>.uniformContinuousOn_of_continuous g.continuous)
      A.tendsTo_puncture
    exact (eventually_mem_endHalfStrip (decide (i = 0))).mono fun s hs t ht ↦
      hclosed (hs t ht)
  · have hinv : g.invFun (e.puncture j) = d.puncture i := by
      rw [← hmark, g.inverse.1 (sphere_subset_closedBall (d.puncture_mem_discBoundary i))]
    let T : Set ℂ := range d.puncture \ {d.puncture i}
    have hT : IsClosed T := ((finite_range d.puncture).subset sdiff_subset).isClosed
    have hiT : d.puncture i ∉ T := by simp [T]
    have hg : Tendsto g.invFun (𝓝[e.surface] (e.puncture j)) (𝓝 (d.puncture i)) := by
      rw [← hinv]
      exact ((g.continuous_inv _ (sphere_subset_closedBall (e.puncture_mem_discBoundary j))).mono
        (show e.surface ⊆ closedDisc from fun _ hz ↦ hz.1)).tendsto
    have hmem : ∀ᶠ z in 𝓝[e.surface] (e.puncture j), g.invFun z ∈ d.surface := by
      filter_upwards [hg.eventually (hT.isOpen_compl.mem_nhds hiT), self_mem_nhdsWithin]
        with z hzT hz
      refine ⟨g.mapsTo_closed_inv hz.1, ?_⟩
      intro hp
      have he : g.invFun z = d.puncture i := by
        by_contra hn
        exact hzT ⟨hp, hn⟩
      have he' := g.inverse.2 hz.1
      rw [he, hmark] at he'
      exact hz.2 ⟨j, he'⟩
    have hwithin := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hg hmem
    filter_upwards [hwithin.eventually A.neighborhood, self_mem_nhdsWithin] with z hz hze
    obtain ⟨q, hq, he⟩ := hz
    exact ⟨q, hb ▸ hq, (congrArg g.toFun he).trans (g.inverse.2 hze.1)⟩

theorem transportMarked_apply {n m : ℕ} {d : PolygonDomain n} {e : PolygonDomain m}
    {i : Fin (n + 1)} {j : Fin (m + 1)} (A : StripLikeEnd d i) (g : DiscAutomorphism)
    (hmark : g.toFun (d.puncture i) = e.puncture j) (hout : (i = 0) ↔ (j = 0))
    (hmap : MapsTo (g.toFun ∘ A.toFun) (endHalfStrip (decide (i = 0))) e.surface) (p : ℝ × ℝ) :
    (A.transportMarked g hmark hout hmap).toFun p = g.toFun (A.toFun p) := by
  unfold transportMarked
  rfl

end JainFirst.Floer.StripLikeEnd

namespace JainFirst.NativeInterface.V2

open Floer Floer.StableStrip

set_option backward.isDefEq.respectTransparency false

private abbrev triangleEnd (i : Fin 3) : StripLikeEnd normalizedTriangle i :=
  stableEndChart normalizedTriangle i

private abbrev trianglePuncture (i : Fin 3) : ℂ := normalizedTriangle.puncture i

private abbrev triangleRadius : ℝ := stableEndRadius normalizedTriangle

private def collarBall (i : Fin 3) : Set ℂ := closedBall (trianglePuncture i) (2 * triangleRadius) ∩ closedDisc

private theorem collarBall_compact (i : Fin 3) : IsCompact (collarBall i) :=
  (isCompact_closedBall _ _).inter_right isClosed_closedBall

private theorem puncture_mem_collarBall (i : Fin 3) : trianglePuncture i ∈ collarBall i :=
  ⟨mem_closedBall_self (by positivity [stableEndRadius_pos normalizedTriangle]),
    sphere_subset_closedBall (normalizedTriangle.puncture_mem_discBoundary i)⟩

private theorem collarBall_disjoint {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (collarBall i) (collarBall j) := by
  rw [Set.disjoint_left]
  intro z hzi hzj
  have hli := mem_closedBall.mp hzi.1
  have hlj := mem_closedBall.mp hzj.1
  have htri := dist_triangle (trianglePuncture i) z (trianglePuncture j)
  rw [dist_comm (trianglePuncture i) z] at htri
  linarith [stableEndRadius_chord normalizedTriangle hij, stableEndRadius_pos normalizedTriangle]

private theorem end_mapsTo_collarBall (i : Fin 3) :
    MapsTo (triangleEnd i).toFun (endHalfStrip (decide (i = 0))) (collarBall i) := by
  intro z hz
  refine ⟨mem_closedBall.mpr ?_, ((triangleEnd i).mapsTo_surface hz).1⟩
  rw [dist_comm]
  exact stableEndChart_dist normalizedTriangle i hz

private def childCollars : Set ℂ := collarBall 1 ∪ collarBall 2

private theorem childCollars_ne_one {z : ℂ} (hz : z ∈ childCollars) : z ≠ 1 := by
  rw [← triangle_puncture_0]
  intro h
  rcases hz with hz | hz
  · exact (Set.disjoint_left.mp (collarBall_disjoint (i := 1) (j := 0) (by decide)))
      hz (h ▸ puncture_mem_collarBall 0)
  · exact (Set.disjoint_left.mp (collarBall_disjoint (i := 2) (j := 0) (by decide)))
      hz (h ▸ puncture_mem_collarBall 0)

private theorem childCollars_closedDisc : childCollars ⊆ closedDisc :=
  union_subset (fun _ h ↦ h.2) (fun _ h ↦ h.2)

private theorem childCollars_contracted :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s (hs : 0 < s), s < ε →
      MapsTo (oneNodeChildGauge s hs).toFun childCollars (collarBall 1) := by
  let W : Set (ℝ × ℂ) := forwardFormula ⁻¹' ball (trianglePuncture 1) (2 * triangleRadius)
  have hK : IsCompact childCollars := (collarBall_compact 1).union (collarBall_compact 2)
  have hW : ({0} : Set ℝ) ×ˢ childCollars ⊆ interior W := by
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    have he : s = 0 := Set.mem_singleton_iff.mp hs
    subst s
    apply mem_interior_iff_mem_nhds.mpr
    have hg := (forwardFormula_continuousAt_zero (childCollars_ne_one hz)).tendsto
    have heq : forwardFormula (0, z) = trianglePuncture 1 := (forwardFormula_zero z).trans triangle_puncture_1.symm
    rw [heq] at hg
    exact hg (ball_mem_nhds (trianglePuncture 1) (by positivity [stableEndRadius_pos normalizedTriangle]))
  obtain ⟨U, V, hU, _, h0, hV, huv⟩ := generalized_tube_lemma isCompact_singleton hK isOpen_interior hW
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (h0 (mem_singleton 0)))
  refine ⟨ε, hε, fun s hs hsmall z hz ↦ ?_⟩
  have hsU : s ∈ U := hball (by
    rw [mem_ball, Real.dist_0_eq_abs, abs_of_pos hs]
    exact hsmall)
  have hinterior : (s, z) ∈ interior W := huv ⟨hsU, hV hz⟩
  have hW' : (s, z) ∈ W := interior_subset hinterior
  have hf : forwardFormula (s, z) ∈ ball (trianglePuncture 1) (2 * triangleRadius) := hW'
  have hclosed := childCollars_closedDisc hz
  refine ⟨ball_subset_closedBall ?_, (oneNodeChildGauge s hs).mapsTo_closed hclosed⟩
  rw [childGauge_apply s hs hclosed (childCollars_ne_one hz)]
  exact hf

/-- A positive range of sewing scales on which all four external collars fit. -/
def oneNodeEndScale : ℝ := Classical.choose childCollars_contracted

theorem oneNodeEndScale_pos : 0 < oneNodeEndScale :=
  (Classical.choose_spec childCollars_contracted).1

/-- The component that contributes each external mark of the smoothing. -/
def oneNodeEndVertex : Fin 4 → Fin 2 := ![0, 1, 1, 0]

/-- The index of a smoothing mark on its contributing triangle. -/
def oneNodeEndMark : Fin 4 → Fin 3 := ![0, 1, 2, 2]

/-- The ordered clusters of the two actual one-node component gauges. -/
def oneNodeCluster (v : Fin 2) : Fin 4 → Fin 3 :=
  Fin.cases rootCluster (fun _ ↦ childCluster) v

theorem oneNodeCluster_singleton_iff (v : Fin 2) (i : Fin 4) :
    (∀ j, oneNodeCluster v j = oneNodeCluster v i → j = i) ↔ v = oneNodeEndVertex i :=
  (by decide : ∀ v i, (∀ j, oneNodeCluster v j = oneNodeCluster v i → j = i) ↔
    v = oneNodeEndVertex i) v i

theorem oneNodeCluster_endMark (i : Fin 4) :
    oneNodeCluster (oneNodeEndVertex i) i = oneNodeEndMark i :=
  (by decide : ∀ i, oneNodeCluster (oneNodeEndVertex i) i = oneNodeEndMark i) i

private theorem endMark_output (i : Fin 4) : (oneNodeEndMark i = 0) ↔ (i = 0) :=
  (by decide : ∀ i, (oneNodeEndMark i = 0) ↔ (i = 0)) i

private def endZone (i : Fin 4) : Fin 3 :=
  if oneNodeEndVertex i = 0 then oneNodeEndMark i else 1

private theorem endZone_ne {i j : Fin 4} (h : oneNodeEndVertex i ≠ oneNodeEndVertex j) :
    endZone i ≠ endZone j :=
  (by decide : ∀ i j, oneNodeEndVertex i ≠ oneNodeEndVertex j → endZone i ≠ endZone j) i j h

private theorem marks_ne_of_same_vertex {i j : Fin 4}
    (hij : i ≠ j) (h : oneNodeEndVertex i = oneNodeEndVertex j) :
    oneNodeEndMark i ≠ oneNodeEndMark j :=
  (by decide : ∀ i j, i ≠ j → oneNodeEndVertex i = oneNodeEndVertex j →
    oneNodeEndMark i ≠ oneNodeEndMark j) i j hij h

private theorem gauge_external_puncture (u : SewingParameters 1 0) (hu : SewingPositive u) (i : Fin 4) :
    (oneNodeSewingGauge (oneNodeEndVertex i) u).toFun (trianglePuncture (oneNodeEndMark i)) =
      (oneNodeParentDomain u).puncture i := by
  rw [oneNodeParentDomain_pos u hu, oneNodeSewingGauge, dite_eq_left hu]
  fin_cases i
  · rfl
  · change (oneNodeChildGauge (scaleAt u) (scaleAt_pos hu)).toFun (normalizedTriangle.puncture 1) =
      (gluedQuadrilateral (scaleAt u) (scaleAt_pos hu) (scaleAt_lt_one u)).puncture 1
    rw [triangle_puncture_1, childGauge_realCayley, sub_self, mul_zero, add_zero]
    exact (quadrilateral_puncture_1 _ _).symm
  · change (oneNodeChildGauge (scaleAt u) (scaleAt_pos hu)).toFun (normalizedTriangle.puncture 2) =
      (gluedQuadrilateral (scaleAt u) (scaleAt_pos hu) (scaleAt_lt_one u)).puncture 2
    rw [triangle_puncture_2, childGauge_realCayley]
    exact (quadrilateral_puncture_2 _ _).symm
  · rfl

private theorem gauge_maps_collar_to_zone (u : SewingParameters 1 0) (hu : SewingPositive u)
    (hsmall : oneNodeScale (u.1 0) < oneNodeEndScale) (i : Fin 4) :
    MapsTo (oneNodeSewingGauge (oneNodeEndVertex i) u).toFun (collarBall (oneNodeEndMark i))
      (collarBall (endZone i)) := by
  have hc := (Classical.choose_spec childCollars_contracted).2 (scaleAt u) (scaleAt_pos hu) hsmall
  rw [oneNodeSewingGauge, dite_eq_left hu]
  fin_cases i
  · exact mapsTo_id _
  · exact fun _ hz ↦ hc (Or.inl hz)
  · exact fun _ hz ↦ hc (Or.inr hz)
  · exact mapsTo_id _

private theorem transferred_end_mapsTo_surface (u : SewingParameters 1 0) (hu : SewingPositive u)
    (hsmall : oneNodeScale (u.1 0) < oneNodeEndScale) (i : Fin 4) :
    MapsTo ((oneNodeSewingGauge (oneNodeEndVertex i) u).toFun ∘ (triangleEnd (oneNodeEndMark i)).toFun)
      (endHalfStrip (decide (oneNodeEndMark i = 0))) (oneNodeParentDomain u).surface := by
  intro q hq
  have hsurface := (triangleEnd (oneNodeEndMark i)).mapsTo_surface hq
  refine ⟨(oneNodeSewingGauge (oneNodeEndVertex i) u).mapsTo_closed hsurface.1, ?_⟩
  rintro ⟨j, hj⟩
  have hj' := (gauge_external_puncture u hu j).trans hj
  by_cases hv : oneNodeEndVertex i = oneNodeEndVertex j
  · rw [← hv] at hj'
    have he := (oneNodeSewingGauge (oneNodeEndVertex i) u).inverse.1.injOn
      (sphere_subset_closedBall (normalizedTriangle.puncture_mem_discBoundary (oneNodeEndMark j)))
      hsurface.1 hj'
    exact hsurface.2 ⟨oneNodeEndMark j, he⟩
  · have hi := gauge_maps_collar_to_zone u hu hsmall i (end_mapsTo_collarBall (oneNodeEndMark i) hq)
    have hjz := gauge_maps_collar_to_zone u hu hsmall j (puncture_mem_collarBall (oneNodeEndMark j))
    rw [hj'] at hjz
    exact (Set.disjoint_left.mp (collarBall_disjoint (endZone_ne hv))) hi hjz

/-- One actual inherited half-strip at each external mark of the positive
smoothing. The cutoff and parametrization come from its component chart. -/
def oneNodeInheritedEndChart (u : SewingParameters 1 0) (hu : SewingPositive u)
    (hsmall : oneNodeScale (u.1 0) < oneNodeEndScale) (i : Fin 4) :
    StripLikeEnd (oneNodeParentDomain u) i :=
  (triangleEnd (oneNodeEndMark i)).transportMarked
    (oneNodeSewingGauge (oneNodeEndVertex i) u) (gauge_external_puncture u hu i) (endMark_output i)
    (transferred_end_mapsTo_surface u hu hsmall i)

theorem oneNodeInheritedEndChart_apply (u : SewingParameters 1 0) (hu : SewingPositive u)
    (hsmall : oneNodeScale (u.1 0) < oneNodeEndScale) (i : Fin 4) (q : ℝ × ℝ) :
    (oneNodeInheritedEndChart u hu hsmall i).toFun q =
      (oneNodeSewingGauge (oneNodeEndVertex i) u).toFun
        ((stableEndChart normalizedTriangle (oneNodeEndMark i)).toFun q) := by
  rw [oneNodeInheritedEndChart, Floer.StripLikeEnd.transportMarked_apply]

theorem oneNodeInheritedEndChart_separated (u : SewingParameters 1 0) (hu : SewingPositive u)
    (hsmall : oneNodeScale (u.1 0) < oneNodeEndScale) :
    Pairwise fun i j : Fin 4 ↦
      Disjoint ((oneNodeInheritedEndChart u hu hsmall i).toFun '' endHalfStrip (decide (i = 0)))
        ((oneNodeInheritedEndChart u hu hsmall j).toFun '' endHalfStrip (decide (j = 0))) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro z ⟨q, hq, hqz⟩ ⟨w, hw, hwz⟩
  have hqi : q ∈ endHalfStrip (decide (oneNodeEndMark i = 0)) :=
    (decide_eq_decide.mpr (endMark_output i)).symm ▸ hq
  have hwj : w ∈ endHalfStrip (decide (oneNodeEndMark j = 0)) :=
    (decide_eq_decide.mpr (endMark_output j)).symm ▸ hw
  rw [oneNodeInheritedEndChart_apply] at hqz hwz
  by_cases hv : oneNodeEndVertex i = oneNodeEndVertex j
  · rw [← hv] at hwz
    have he := (oneNodeSewingGauge (oneNodeEndVertex i) u).inverse.1.injOn
      ((triangleEnd (oneNodeEndMark i)).mapsTo_surface hqi).1
      ((triangleEnd (oneNodeEndMark j)).mapsTo_surface hwj).1 (hqz.trans hwz.symm)
    exact (Set.disjoint_left.mp (stableEndChart_separated normalizedTriangle (marks_ne_of_same_vertex hij hv)))
      ⟨q, hqi, rfl⟩ ⟨w, hwj, he.symm⟩
  · have hi := gauge_maps_collar_to_zone u hu hsmall i (end_mapsTo_collarBall (oneNodeEndMark i) hqi)
    have hj := gauge_maps_collar_to_zone u hu hsmall j (end_mapsTo_collarBall (oneNodeEndMark j) hwj)
    rw [hqz] at hi
    rw [hwz] at hj
    exact (Set.disjoint_left.mp (collarBall_disjoint (endZone_ne hv))) hi hj

/-- In the canonical component coordinates, every inherited chart is exactly
the original chart on its whole closed half-strip. -/
theorem oneNodeInheritedEndChart_pullback (u : SewingParameters 1 0) (hu : SewingPositive u)
    (hsmall : oneNodeScale (u.1 0) < oneNodeEndScale) (i : Fin 4) {q : ℝ × ℝ}
    (hq : q ∈ endHalfStrip (decide (i = 0))) :
    (oneNodeSewingGauge (oneNodeEndVertex i) u).invFun ((oneNodeInheritedEndChart u hu hsmall i).toFun q) =
      (stableEndChart normalizedTriangle (oneNodeEndMark i)).toFun q := by
  have hqi : q ∈ endHalfStrip (decide (oneNodeEndMark i = 0)) :=
    (decide_eq_decide.mpr (endMark_output i)).symm ▸ hq
  rw [oneNodeInheritedEndChart_apply]
  exact (oneNodeSewingGauge (oneNodeEndVertex i) u).inverse.1
    ((triangleEnd (oneNodeEndMark i)).mapsTo_surface hqi).1

end JainFirst.NativeInterface.V2
