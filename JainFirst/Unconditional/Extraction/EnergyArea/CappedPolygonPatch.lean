module

public import JainFirst.Unconditional.Extraction.EnergyArea.CappedSourceRecap
public import JainFirst.Unconditional.Polygon.Index.ChartClass
public import JainFirst.Unconditional.Extraction.EnergyArea.CappedPolygonIntegration
import all JainFirst.Native.CompactnessEnergy
import all JainFirst.StripRelativeClassSmooth

import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! Patching replacements on the disjoint ends of the same punctured polygon. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

open Floer NativeInterface.V2
open NativeInterface.PolygonEndLocalization
  (signedEndLength continuous_signedEndLength mem_endHalfStrip_iff_signedEndLength
    mem_endInterior_iff_signedEndLength)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Pt" => (ℝ × ℝ)
local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "Iₚ" => 𝓘(ℝ, Pt)

/-- The closed transverse strip at strictly greater depth than `A`. -/
@[expose] def closedEndTail {n : ℕ} (i : Fin (n + 1)) (A : ℝ) : Set Pt :=
  {q ∈ closedStrip | A < signedEndLength i q}

/-- The interior of the same tail, excluding the two boundary sides. -/
@[expose] def openEndTail {n : ℕ} (i : Fin (n + 1)) (A : ℝ) : Set Pt :=
  {q ∈ openStrip | A < signedEndLength i q}

theorem openEndTail_isOpen {n : ℕ} (i : Fin (n + 1)) (A : ℝ) :
    IsOpen (openEndTail i A) := by
  exact (isOpen_Ioo.preimage continuous_snd).inter
    (isOpen_lt continuous_const (continuous_signedEndLength i))

theorem closedEndTail_subset_halfStrip {n : ℕ} (i : Fin (n + 1)) {A : ℝ} (hA : 0 ≤ A) :
    closedEndTail i A ⊆ endHalfStrip (decide (i = 0)) := fun _ hq ↦
  (mem_endHalfStrip_iff_signedEndLength i).2 ⟨hA.trans hq.2.le, hq.1⟩

theorem openEndTail_subset_interior {n : ℕ} (i : Fin (n + 1)) {A : ℝ} (hA : 0 ≤ A) :
    openEndTail i A ⊆ interior (endHalfStrip (decide (i = 0))) := fun _ hq ↦
  (mem_endInterior_iff_signedEndLength i).2 ⟨hA.trans_lt hq.2, hq.1⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : PolygonDomain n}
  (D : PolygonData d form) (coord : ∀ i, ClosedEndCoordinates (D.endChart i))
  {u : ℂ → M}

/-- The original polygon in the fixed core and the replacement on each deep end. -/
@[expose] def patchPolygon (u : ℂ → M) (A : ℝ) (g : Fin (n + 1) → ChordInterval × Pt → M)
    (a : ChordInterval) (w : ℂ) : M := by
  classical
  exact if h : ∃ i, w ∈ sourceDeepCollar D coord A i then
    g h.choose (a, (coord h.choose).toFun w) else u w

theorem patchPolygon_of_deep {A : ℝ} (hA : 0 ≤ A)
    (g : Fin (n + 1) → ChordInterval × Pt → M) {a : ChordInterval} {w : ℂ} {i : Fin (n + 1)}
    (hw : w ∈ sourceDeepCollar D coord A i) :
    patchPolygon D coord u A g a w = g i (a, (coord i).toFun w) := by
  classical
  let h : ∃ i, w ∈ sourceDeepCollar D coord A i := ⟨i, hw⟩
  have hi : h.choose = i := by
    by_contra hn
    exact Set.disjoint_left.mp (sourceDeepCollar_disjoint D coord hA hn) h.choose_spec hw
  simp only [patchPolygon, dite_eq_left h]
  rw [hi]

theorem patchPolygon_chart {A : ℝ} (hA : 0 ≤ A)
    (g : Fin (n + 1) → ChordInterval × Pt → M) (a : ChordInterval)
    (i : Fin (n + 1)) {q : Pt} (hq : q ∈ closedEndTail i A) :
    patchPolygon D coord u A g a ((D.endChart i).toFun q) = g i (a, q) := by
  have hq' := closedEndTail_subset_halfStrip i hA hq
  rw [patchPolygon_of_deep D coord hA g (sourceDeepCollar_chart D coord i hq' hq.2),
    (coord i).toFun_chart q hq']

theorem patchPolygon_eq_original {A : ℝ} (hA : 0 ≤ A)
    (g : Fin (n + 1) → ChordInterval × Pt → M)
    (hg : ∀ i a q, q ∈ closedEndTail i A → signedEndLength i q ≤ A + 1 →
      g i (a, q) = u ((D.endChart i).toFun q))
    (a : ChordInterval) {w : ℂ} (h : ∀ i, signedEndLength i ((coord i).toFun w) ≤ A + 1) :
    patchPolygon D coord u A g a w = u w := by
  classical
  by_cases hw : ∃ i, w ∈ sourceDeepCollar D coord A i
  · obtain ⟨i, hi⟩ := hw
    have hq := sourceDeepCollar_mem_chart D coord hA hi
    rw [patchPolygon_of_deep D coord hA g hi, hg i a _ ⟨(coord i).mem_closedStrip _ hi.1, hi.2⟩ (h i),
      (coord i).chart_toFun w hi.1 hq]
  · simp only [patchPolygon, dite_eq_right hw]

/-- Agreement on an overlap also gives agreement of the physical area densities
outside the open union of modified tails. -/
theorem patchPolygon_eventuallyEq_original {A : ℝ} (hA : 0 ≤ A)
    (g : Fin (n + 1) → ChordInterval × Pt → M)
    (hNear : ∀ i a q, q ∈ closedEndTail i A → signedEndLength i q ≤ A + 1 →
      g i (a, q) = u ((D.endChart i).toFun q))
    (a : ChordInterval) {w : ℂ} (hw : w ∈ openDisc)
    (hdepth : ∀ i, signedEndLength i ((coord i).toFun w) ≤ A) :
    patchPolygon D coord u A g a =ᶠ[𝓝 w] u := by
  have hws := DiscBoundaryExpansion.openDisc_subset_surface d hw
  have hclose : ∀ᶠ z in 𝓝 w, ∀ i, signedEndLength i ((coord i).toFun z) < A + 1 := by
    apply Filter.eventually_all.2
    intro i
    have hc : ContinuousAt (fun z ↦ signedEndLength i ((coord i).toFun z)) w :=
      (continuous_signedEndLength i).continuousAt.comp ((coord i).smooth w hws).continuousAt
    exact hc.tendsto.eventually (gt_mem_nhds (lt_of_le_of_lt (hdepth i) (by linarith)))
  filter_upwards [hclose] with z hz
  exact patchPolygon_eq_original D coord hA g hNear a (fun i ↦ (hz i).le)

variable {A : ℝ} (hA : 0 ≤ A) (g : Fin (n + 1) → ChordInterval × Pt → M)
  (hNear : ∀ i a q, q ∈ closedEndTail i A → signedEndLength i q ≤ A + 1 →
    g i (a, q) = u ((D.endChart i).toFun q))

include hA hNear in
/-- Smoothness up to the original sides follows by using the overlap on which the replacement
is exactly the original map. -/
theorem contMDiffOn_patchPolygon (hu : ContMDiffOn Iℂ I ∞ u d.surface) (a : ChordInterval)
    (hg : ∀ i, ContMDiffOn Iₚ I ∞ (fun q ↦ g i (a, q)) (closedEndTail i A)) :
    ContMDiffOn Iℂ I ∞ (patchPolygon D coord u A g a) d.surface := by
  intro w hw
  by_cases h : ∃ i, w ∈ sourceDeepCollar D coord A i
  · obtain ⟨i, hi⟩ := h
    let c := (coord i).toFun
    have hc := (coord i).smooth w hw
    have hc' : ContinuousAt (fun z ↦ signedEndLength i (c z)) w :=
      (continuous_signedEndLength i).continuousAt.comp hc.continuousAt
    have he : ∀ᶠ z in 𝓝 w, A < signedEndLength i (c z) :=
      hc'.tendsto.eventually (lt_mem_nhds hi.2)
    have hmem : ∀ᶠ z in 𝓝[d.surface] w, c z ∈ closedEndTail i A := by
      filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with z hz hdepth
      exact ⟨(coord i).mem_closedStrip z hz, hdepth⟩
    have hcomp := (hg i _ ⟨(coord i).mem_closedStrip w hw, hi.2⟩).comp' w
      (hc.contMDiffAt.contMDiffWithinAt (s := d.surface))
    have hHere := hcomp.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin hmem)
    refine hHere.congr_of_eventuallyEq_of_mem ?_ hw
    filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with z hz hdepth
    exact patchPolygon_of_deep D coord hA g ⟨hz, hdepth⟩
  · have hdepth (i : Fin (n + 1)) : signedEndLength i ((coord i).toFun w) ≤ A :=
      le_of_not_gt (fun hi ↦ h ⟨i, hw, hi⟩)
    have hclose : ∀ᶠ z in 𝓝 w, ∀ i, signedEndLength i ((coord i).toFun z) < A + 1 := by
      apply Filter.eventually_all.2
      intro i
      have hc : ContinuousAt (fun z ↦ signedEndLength i ((coord i).toFun z)) w :=
        (continuous_signedEndLength i).continuousAt.comp ((coord i).smooth w hw).continuousAt
      exact hc.tendsto.eventually (gt_mem_nhds (lt_of_le_of_lt (hdepth i) (by linarith)))
    refine (hu w hw).congr_of_eventuallyEq_of_mem ?_ hw
    filter_upwards [hclose.filter_mono nhdsWithin_le_nhds] with z hz
    exact patchPolygon_eq_original D coord hA g hNear a (fun i ↦ (hz i).le)

include hA hNear in
/-- Joint continuity of a patched homotopy on the punctured polygon. -/
theorem continuous_patchPolygon (hu : ContinuousOn u d.surface)
    (hg : ∀ i, ContinuousOn (g i) (univ ×ˢ closedEndTail i A)) :
    Continuous (fun p : ChordInterval × d.surface ↦ patchPolygon D coord u A g p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  let read (i : Fin (n + 1)) (q : ChordInterval × d.surface) : ChordInterval × Pt :=
    (q.1, (coord i).toFun q.2)
  have hp : ContinuousAt (fun w : ChordInterval × d.surface ↦ (w.2 : ℂ)) p :=
    (continuous_subtype_val.comp continuous_snd).continuousAt
  have hread (i : Fin (n + 1)) : ContinuousAt (read i) p := by
    have hcoord : ContinuousAt (coord i).toFun (p.2 : ℂ) :=
      ((coord i).smooth p.2 p.2.property).continuousAt
    have h := hcoord.comp' (f := fun w : ChordInterval × d.surface ↦ (w.2 : ℂ)) hp
    exact continuous_fst.continuousAt.prodMk h
  by_cases h : ∃ i, (p.2 : ℂ) ∈ sourceDeepCollar D coord A i
  · obtain ⟨i, hi⟩ := h
    have hr' : ContinuousAt (fun q ↦ signedEndLength i (read i q).2) p :=
      (continuous_signedEndLength i).continuousAt.comp ((hread i).snd)
    have hr : ∀ᶠ q in 𝓝 p, A < signedEndLength i (read i q).2 :=
      hr'.tendsto.eventually (lt_mem_nhds hi.2)
    have hmem : ∀ᶠ q in 𝓝 p, read i q ∈ univ ×ˢ closedEndTail i A := by
      filter_upwards [hr] with q hq
      exact ⟨mem_univ _, (coord i).mem_closedStrip _ q.2.property, hq⟩
    have ht : Tendsto (read i) (𝓝 p) (𝓝[univ ×ˢ closedEndTail i A] (read i p)) :=
      tendsto_nhdsWithin_iff.2 ⟨(hread i).tendsto, hmem⟩
    have hcomp : ContinuousAt (fun q ↦ g i (read i q)) p :=
      (hg i (read i p) ⟨mem_univ _, (coord i).mem_closedStrip _ p.2.property, hi.2⟩).tendsto.comp ht
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [hr] with q hq
    exact patchPolygon_of_deep D coord hA g ⟨q.2.property, hq⟩
  · have hdepth (i : Fin (n + 1)) : signedEndLength i (read i p).2 ≤ A :=
      le_of_not_gt (fun hi ↦ h ⟨i, p.2.property, hi⟩)
    have hclose : ∀ᶠ q in 𝓝 p, ∀ i, signedEndLength i (read i q).2 < A + 1 := by
      apply Filter.eventually_all.2
      intro i
      have hc : ContinuousAt (fun q ↦ signedEndLength i (read i q).2) p :=
        (continuous_signedEndLength i).continuousAt.comp (hread i).snd
      exact hc.tendsto.eventually (gt_mem_nhds (lt_of_le_of_lt (hdepth i) (by linarith)))
    have hu' : Continuous (fun w : d.surface ↦ u w) := continuousOn_iff_continuous_domRestrict.1 hu
    refine (hu'.comp continuous_snd).continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [hclose] with q hq
    exact patchPolygon_eq_original D coord hA g hNear q.1 (fun i ↦ (hq i).le)

end JainFirst.Unconditional.Extraction.EnergyArea
