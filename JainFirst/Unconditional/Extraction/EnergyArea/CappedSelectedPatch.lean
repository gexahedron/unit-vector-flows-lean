module

public import JainFirst.Unconditional.Extraction.EnergyArea.CappedSelectedGeometry
public import JainFirst.Unconditional.Extraction.EnergyArea.CappedSelectedTailModel
public import JainFirst.Unconditional.Extraction.EnergyArea.CappedPolygonAreaLimit
public import JainFirst.Unconditional.Extraction.EnergyArea.CappedSelectedChord
public import JainFirst.Unconditional.Extraction.EnergyArea.CappedSourceCollapse
public import JainFirst.Unconditional.Extraction.EnergyArea.CappedPolygonFill
import JainFirst.Floer.V4.PolygonCharts.PolygonSideSeparation
import all JainFirst.Floer.Cards.ClassInvariant3Collars

/-! The selected local cutoff gives a labelled smooth replacement of the actual polygon. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

open Floer NativeInterface.V2 Native.StripAnalysis Polygon.Index
open NativeInterface.PolygonEndLocalization
  (signedEndLength mem_endHalfStrip_iff_signedEndLength mem_endInterior_iff_signedEndLength)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}
  {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : V5.Native.HamiltonianSeedParameters}
  {n : ℕ} {X : Fin (n + 1) → Option V2.Label} {d : PolygonDomain n}

local notation "𝒟" => Polygon.selectedGeometry G φ a
local notation "L" => Floer.V2.decoratedLabels G
local notation "S" => FloerGeometry.sideLabels X
set_option quotPrecheck false in
local notation "Q" => (𝒟).polygonData n X d
local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Fₛ" => sphereProductForm (Dart E)

variable {x : ∀ i : Fin n, (Polygon.selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (Polygon.selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  (u : Polygon ((Polygon.selectedGeometry G φ a).polygonData n X d)
    (Floer.V2.decoratedLabels G ∘ FloerGeometry.sideLabels X) ((Polygon.selectedGeometry G φ a).endPaths X x z))
  (coord : ∀ i, ClosedEndCoordinates (((Polygon.selectedGeometry G φ a).polygonData n X d).endChart i))
  (K : ∀ i, SelectedEndTruncation G φ a X d x z u i)

variable {A R : ℝ} (hA : ∀ i, (K i).start ≤ A)

include hA

set_option quotPrecheck false in
local notation:max "endMap[" R "]" => (fun i ↦ (K i).map R)
set_option quotPrecheck false in
local notation:max "cutoff[" R "]" => (patchPolygon Q coord u.toFun A endMap[R])

private theorem base_nonneg : 0 ≤ A := (K 0).start_nonneg.trans (hA 0)

theorem selected_patch_before (hR : A + 1 ≤ R) :
    ∀ i b q, q ∈ closedEndTail i A → signedEndLength i q ≤ A + 1 →
      (K i).map R (b, q) = u.toFun (((Q).endChart i).toFun q) := by
  intro i b q hq hlen
  exact (K i).before R b q ⟨hq.1, (hA i).trans_lt hq.2⟩ (hlen.trans hR)

theorem selected_patch_smooth (hR : A + 1 ≤ R) (b : ChordInterval) :
    ContMDiffOn 𝓘(ℝ, ℂ) Iₛ ∞ (cutoff[R] b) d.surface :=
  contMDiffOn_patchPolygon Q coord (base_nonneg u K hA) endMap[R]
    (selected_patch_before u K hA hR) u.smooth b (fun i ↦ (K i).smooth R A b (hA i))

theorem selected_patch_continuous (hR : A + 1 ≤ R) :
    Continuous (fun p : ChordInterval × d.surface ↦ cutoff[R] p.1 p.2) :=
  continuous_patchPolygon Q coord (base_nonneg u K hA) endMap[R]
    (selected_patch_before u K hA hR) u.smooth.continuousOn
    (fun i ↦ (K i).continuousOn R A (hA i))

theorem selected_patch_at_zero (w : ℂ) : cutoff[R] 0 w = u.toFun w := by
  classical
  by_cases hw : ∃ i, w ∈ sourceDeepCollar Q coord A i
  · obtain ⟨i, hi⟩ := hw
    have hq := sourceDeepCollar_mem_chart Q coord (base_nonneg u K hA) hi
    rw [patchPolygon_of_deep Q coord (base_nonneg u K hA) endMap[R] hi]
    rw [show (K i).map R (0, (coord i).toFun w) = u.toFun (((Q).endChart i).toFun ((coord i).toFun w)) from
      (K i).at_zero R _ ⟨hq.2, (hA i).trans_lt hi.2⟩]
    rw [(coord i).chart_toFun w hi.1 hq]
  · simp only [patchPolygon, dite_eq_right hw]

/-- On the deep part of a truncated end the map is literally the fixed chord. -/
theorem selected_patch_chord (hR : A + 1 ≤ R) (i : Fin (n + 1)) (q : ℝ × ℝ)
    (hq : q ∈ endHalfStrip (decide (i = 0))) (hdepth : R + 1 ≤ signedEndLength i q) :
    cutoff[R] 1 (((Q).endChart i).toFun q) = selectedOrientedChord x z i (sourceEndTime i q) := by
  have hdeep : A < signedEndLength i q := by linarith
  rw [patchPolygon_chart Q coord (base_nonneg u K hA) endMap[R] 1 i ⟨hq.2, hdeep⟩,
    show (K i).map R (1, q) = (𝒟).endPaths X x z i (chordParameter q.2) from
      (K i).after R q ⟨hq.2, (hA i).trans_lt hdeep⟩ hdepth]
  exact (selectedOrientedChord_sourceEndTime x z i hq.2).symm

/-- Every cutoff parameter meets the original boundary labels. -/
theorem selected_patch_side (hn : 0 < n) (b : ChordInterval) (j : Fin (n + 1)) :
    MapsTo (cutoff[R] b) (d.side j) (L (S j)) := by
  intro w hw
  classical
  by_cases h : ∃ i, w ∈ sourceDeepCollar Q coord A i
  · obtain ⟨i, hi⟩ := h
    let q := (coord i).toFun w
    have hq := sourceDeepCollar_mem_chart Q coord (base_nonneg u K hA) hi
    have he : ((Q).endChart i).toFun q = w := (coord i).chart_toFun w hi.1 hq
    have hb : w ∈ discBoundary := by
      have hU : w ∈ ⋃ j, d.side j := mem_iUnion_of_mem j hw
      rw [DiscBoundaryExpansion.originalSides_partition d] at hU
      exact hU.2
    have hDepth : 0 < signedEndLength i q := (base_nonneg u K hA).trans_lt hi.2
    have hEdge : q.2 = 0 ∨ q.2 = 1 := by
      by_contra! hne
      have hqI : q ∈ interior (endHalfStrip (decide (i = 0))) :=
        (mem_endInterior_iff_signedEndLength i).2 ⟨hDepth,
          lt_of_le_of_ne hq.2.1 (Ne.symm hne.1), lt_of_le_of_ne hq.2.2 hne.2⟩
      have hd := ((Q).endChart i).mapsTo_interior q hqI
      rw [he] at hd
      exact (mem_ball.1 hd).ne (mem_sphere.1 hb)
    have hends := selectedPolygonEnd_edgeSides G φ a hn X d i q.1
      (show 0 ≤ signedEndLength i (q.1, 0) by simpa [signedEndLength] using hDepth.le)
    have labels := harmonicEnd_sideLabels (show 1 ≤ n by omega) X i
    rw [patchPolygon_of_deep Q coord (base_nonneg u K hA) endMap[R] hi]
    change (K i).map R (b, q) ∈ L (S j)
    rcases hEdge with hq₀ | hq₁
    · have hq' : q = (q.1, 0) := Prod.ext rfl hq₀
      have hj' : w ∈ d.side (if i = 0 then finRotate (n + 1) i else i) := by
        rw [← he, hq']
        exact hends.1
      have hJ : j = (if i = 0 then finRotate (n + 1) i else i) := by
        by_contra hNe
        exact Set.disjoint_left.mp (DiscBoundaryExpansion.originalSides_separated d hNe) hw hj'
      rw [hq', hJ, labels.1]
      exact (K i).lower R b q.1 (by rw [← hq']; exact (hA i).trans_lt hi.2)
    · have hq' : q = (q.1, 1) := Prod.ext rfl hq₁
      have hj' : w ∈ d.side (if i = 0 then i else finRotate (n + 1) i) := by
        rw [← he, hq']
        exact hends.2
      have hJ : j = (if i = 0 then i else finRotate (n + 1) i) := by
        by_contra hNe
        exact Set.disjoint_left.mp (DiscBoundaryExpansion.originalSides_separated d hNe) hw hj'
      rw [hq', hJ, labels.2]
      exact (K i).upper R b q.1 (by rw [← hq']; exact (hA i).trans_lt hi.2)
  · simpa only [patchPolygon, dite_eq_right h, Function.comp_apply] using u.onSide j hw

omit hA in
private theorem cappedEndInterior_eq_openEndTail (i : Fin (n + 1)) (B : ℝ) :
    cappedEndInterior (decide (i = 0)) B = openEndTail i B := by
  ext q
  change B < signedStripTailLength (decide (i = 0)) q ∧ q ∈ openStrip ↔
    q ∈ openStrip ∧ B < signedEndLength i q
  rw [Polygon.Centre.signedEndLength_eq_signedStripTailLength]
  exact and_comm

private theorem selected_patch_localArea_eq (R : ℝ) (i : Fin (n + 1)) :
    EqOn (planeAreaDensity (Fₛ).val (cutoff[R] 1 ∘ ((Q).endChart i).toFun))
      (planeAreaDensity (Fₛ).val (fun q ↦ (K i).map R (1, q))) (openEndTail i A) := by
  apply planeAreaDensity_congr_on_open (openEndTail_isOpen i A)
  intro q hq
  exact patchPolygon_chart (Q) coord (base_nonneg u K hA) endMap[R] 1 i
    ⟨Ioo_subset_Icc_self hq.1, hq.2⟩

/-- The areas of the actual smooth cutoff maps converge to the area of the original polygon. -/
theorem selected_patch_area_tendsto :
    Tendsto (fun R : ℝ ↦ ∫ w in openDisc, NativeCompactness.areaDensity Fₛ (cutoff[R] 1) w)
      atTop (𝓝 (∫ w in openDisc, NativeCompactness.areaDensity Fₛ u.toFun w)) := by
  let base := ∫ w in openDisc, NativeCompactness.areaDensity Fₛ u.toFun w
  let orig (i : Fin (n + 1)) := planeAreaDensity (Fₛ).val (u.toFun ∘ ((Q).endChart i).toFun)
  let cut (R : ℝ) (i : Fin (n + 1)) := planeAreaDensity (Fₛ).val (fun q ↦ (K i).map R (1, q))
  let diff (R : ℝ) (i : Fin (n + 1)) :=
    (∫ q in openEndTail i A, cut R i q) - ∫ q in openEndTail i A, orig i q
  have hL (i : Fin (n + 1)) : Tendsto (fun R ↦ diff R i) atTop (𝓝 0) := by
    let b := ∫ q in openEndTail i A, orig i q
    have hc : Tendsto (fun _ : ℝ ↦ b) atTop (𝓝 b) := tendsto_const_nhds
    have h := (K i).area_limit A (hA i)
    rw [cappedEndInterior_eq_openEndTail i A] at h
    have h' : Tendsto (fun R ↦ ∫ q in openEndTail i A, cut R i q) atTop (𝓝 b) := h
    simpa only [sub_self] using h'.sub hc
  have hsum : Tendsto (fun R ↦ ∑ i, diff R i) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ ↦ hL i)
  have hOrig (i : Fin (n + 1)) : IntegrableOn (orig i) (openEndTail i A) :=
    cappedEndInterior_eq_openEndTail i A ▸ (K i).original_integrable A (hA i)
  refine (by simpa only [add_zero] using hsum.const_add base :
    Tendsto (fun R ↦ base + ∑ i, diff R i) atTop (𝓝 base)).congr' ?_
  filter_upwards [eventually_ge_atTop (A + 1)] with R hR
  have hInt (i : Fin (n + 1)) :
      IntegrableOn (planeAreaDensity (Fₛ).val (cutoff[R] 1 ∘ ((Q).endChart i).toFun))
        (openEndTail i A) := by
    have h := (K i).integrable A (hA i) R 1
    rw [cappedEndInterior_eq_openEndTail i A] at h
    exact h.congr_fun (selected_patch_localArea_eq u coord K hA R i).symm
      (openEndTail_isOpen i A).measurableSet
  have hDiff := integral_areaDensity_sub_eq_endTails (Q) coord (base_nonneg u K hA) u.smooth
    (selected_patch_smooth u coord K hA hR 1) hOrig hInt (fun w hw hDepth ↦
      patchPolygon_eventuallyEq_original (Q) coord (base_nonneg u K hA) endMap[R]
        (selected_patch_before u K hA hR) 1 hw hDepth)
  have hExact :
      (∫ w in openDisc, NativeCompactness.areaDensity Fₛ (cutoff[R] 1) w) - base = ∑ i, diff R i := by
    refine hDiff.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hI := setIntegral_congr_fun (μ := volume) (openEndTail_isOpen i A).measurableSet
      (selected_patch_localArea_eq u coord K hA R i)
    exact congrArg (fun y : ℝ ↦ y - ∫ q in openEndTail i A, orig i q) hI
  linarith

/-- The patched homotopy converges uniformly to exactly the same boundary chord. -/
theorem selected_patch_uniform_chord (i : Fin (n + 1)) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ b (p : ChordInterval × ChordInterval), p.1 ≠ 0 →
      B ≤ -Real.log (p.1 : ℝ) →
      dist (cutoff[R] b (localCollarPoint (D := Q) i p.1 p.2)) (selectedOrientedChord x z i p.2) < ε := by
  obtain ⟨B, hB⟩ := Polygon.Recover.exists_deep_of_eventually_endFilter i ((K i).uniform_limit ε hε)
  refine ⟨max (A + 1) (B + 1), fun b p _ hd ↦ ?_⟩
  let q := collarStripPoint i p
  have hq := collarStripPoint_mem i p
  have he : (localCollarPoint (D := Q) i p.1 p.2 : ℂ) = ((Q).endChart i).toFun q := by
    by_cases hi : i = 0 <;>
      simp [localCollarPoint, StripLikeEnd.positivePoint, q, collarStripPoint, hi]
  have hD : signedEndLength i q = -Real.log (p.1 : ℝ) :=
    signedEndLength_collarStripPoint i p
  have hA' : A < signedEndLength i q := by
    rw [hD]
    exact (show A < A + 1 by linarith).trans_le ((le_max_left _ _).trans hd)
  have hB' : B < signedEndLength i q := by
    rw [hD]
    exact (show B < B + 1 by linarith).trans_le ((le_max_right _ _).trans hd)
  have hγ := selectedOrientedChord_sourceEndTime x z i hq.2
  rw [show sourceEndTime i q = (p.2 : ℝ) from sourceEndTime_collarStripPoint i p] at hγ
  rw [he, patchPolygon_chart (Q) coord (base_nonneg u K hA) endMap[R] b i ⟨hq.2, hA'⟩, hγ]
  exact hB q hB' q.2 hq.2 b R

end JainFirst.Unconditional.Extraction.EnergyArea
