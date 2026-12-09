module

public import JainFirst.Unconditional.Polygon.Index.ChartClass
public import JainFirst.Unconditional.Polygon.Index.PolygonCollapseSource
import all JainFirst.Floer.PolygonFilling
import all JainFirst.Floer.Cards.ClassInvariant3Collars
import all JainFirst.Unconditional.Polygon.Index.PolygonCollapseSource
import all JainFirst.Unconditional.Polygon.Index.ChartClass

/-! Continuous cutoff homotopies on the real compactification, keeping the actual ends fixed. -/

public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.EnergyArea

open Floer
open JainFirst.Unconditional.Polygon.Index (localCollarPoint)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : PolygonDomain n} {D : PolygonData d form}

local notation "Square" => (ChordInterval × ChordInterval)

private theorem continuous_patchedCollar
    (f : C(ChordInterval × d.surface, M)) (i : Fin (n + 1)) (γ : C(ChordInterval, M))
    (hlim : ∀ ε > (0 : ℝ), ∃ R : ℝ, ∀ a (p : Square), p.1 ≠ 0 →
      R ≤ -Real.log (p.1 : ℝ) →
      dist (f (a, localCollarPoint (D := D) i p.1 p.2)) (γ p.2) < ε) :
    Continuous (fun p : ChordInterval × Square ↦ if p.2.1 = 0 then γ p.2.2
      else f (p.1, localCollarPoint (D := D) i p.2.1 p.2.2)) := by
  rw [continuous_iff_continuousAt]
  intro p
  let r (q : ChordInterval × Square) : ℝ := q.2.1
  let t (q : ChordInterval × Square) : ChordInterval := q.2.2
  have hr : Continuous r := continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have ht : Continuous t := continuous_snd.comp continuous_snd
  by_cases hp : p.2.1 = 0
  · rw [ContinuousAt, ite_eq_left hp, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨R, hR⟩ := hlim (ε / 2) (half_pos hε)
    have hp₀ : r p = 0 := by simp [r, hp]
    have hsmall := hr.continuousAt.eventually_lt
      (g := fun _ ↦ Real.exp (-R)) continuousAt_const (by rw [hp₀]; positivity)
    have htNear := Metric.tendsto_nhds.mp ((γ.continuous.comp ht).tendsto p) _ (half_pos hε)
    filter_upwards [hsmall, htNear] with q hq hnear
    by_cases hq₀ : q.2.1 = 0
    · rw [ite_eq_left hq₀]
      exact hnear.trans (half_lt_self hε)
    · rw [ite_eq_right hq₀]
      have hqr : 0 < r q := lt_of_le_of_ne q.2.1.property.1 (fun h ↦ hq₀ (Subtype.ext h.symm))
      have hs := Real.log_lt_log hqr hq
      rw [Real.log_exp] at hs
      have ha := hR q.1 q.2 hq₀ (by change R ≤ -Real.log (r q); linarith)
      change dist (γ (t q)) (γ p.2.2) < ε / 2 at hnear
      change dist (f (q.1, localCollarPoint i q.2.1 q.2.2)) (γ (t q)) < ε / 2 at ha
      exact (dist_triangle _ (γ (t q)) _).trans_lt (by linarith)
  · have hreal : r p ≠ 0 := fun h ↦ hp (Subtype.ext h)
    have hcont : ContinuousAt (fun q ↦ (-Real.log (r q), t q)) p :=
      ((Real.continuousAt_log hreal).comp hr.continuousAt).neg.prodMk ht.continuousAt
    have hmem (q : ChordInterval × Square) : (-Real.log (r q), t q) ∈ Ici (0 : ℝ) ×ˢ univ :=
      ⟨neg_nonneg.mpr (Real.log_nonpos q.2.1.property.1 q.2.1.property.2), mem_univ _⟩
    have hpt : ContinuousAt (fun q : ChordInterval × Square ↦
        localCollarPoint (D := D) i q.2.1 q.2.2) p := by
      have hh := ((D.endChart i).continuousOn_positivePoint _ (hmem p)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hcont.tendsto, Eventually.of_forall hmem⟩)
      exact tendsto_subtype_rng.2 hh
    have hmain := f.continuous.continuousAt.comp (continuous_fst.continuousAt.prodMk hpt)
    refine hmain.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_fst.comp continuous_snd).continuousAt.eventually_ne hp] with q hq
    exact ite_eq_right hq

variable {P : PolygonExpansion D} (A : O → Set M) (label : Fin (n + 1) → O)
  {chord : Fin (n + 1) → C(ChordInterval, M)} (u : FilledPolygon P (A ∘ label) chord)

private theorem fill_in_label (G : C(ChordInterval × closedDisc, M))
    (f : C(ChordInterval × d.surface, M))
    (hG : ∀ a w, G (a, P.embed w) = f (a, w))
    (hEnd : ∀ a i t, G (a, P.endBoundary i t) = u.map (P.endBoundary i t))
    (hside : ∀ a i (w : d.surface), w.val ∈ d.side i → f (a, w) ∈ A (label i))
    (a : ChordInterval) (i : Fin (n + 1)) (t : ChordInterval) :
    G (a, boundaryInclusion (P.sideArc i t)) ∈ A (label i) := by
  by_cases ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1
  · obtain ⟨w, hw, he⟩ := P.sideInterior_embed i t ht
    rw [← he, hG]
    exact hside a i w hw
  · have htp : t = 0 ∨ t = 1 := by
      by_contra! h
      exact ht ⟨lt_of_le_of_ne t.property.1 (fun h' ↦ h.1 (Subtype.ext h'.symm)),
        lt_of_le_of_ne t.property.2 (fun h' ↦ h.2 (Subtype.ext h'))⟩
    rcases htp with rfl | rfl
    · have h0 := u.map_side i (0 : ChordInterval)
      rw [P.sideArc_zero] at h0 ⊢
      change G (a, P.endBoundary ((finRotate (n + 1)).symm i) 1) ∈ A (label i)
      rw [hEnd]
      exact h0
    · have h1 := u.map_side i (1 : ChordInterval)
      rw [P.sideArc_one] at h1 ⊢
      change G (a, P.endBoundary i 0) ∈ A (label i)
      rw [hEnd]
      exact h1

/-- A continuous finite-depth modification that keeps the side labels and converges
uniformly to the same chords gives the same literal coned class. -/
theorem exists_cutoff_filling (f : C(ChordInterval × d.surface, M))
    (h0 : ∀ w : d.surface, f (0, w) = u.map (P.embed w))
    (hside : ∀ a i (w : d.surface), w.val ∈ d.side i → f (a, w) ∈ A (label i))
    (hlim : ∀ i ε, 0 < ε → ∃ R : ℝ, ∀ a (p : Square), p.1 ≠ 0 →
      R ≤ -Real.log (p.1 : ℝ) →
      dist (f (a, localCollarPoint (D := D) i p.1 p.2)) (u.map (P.endBoundary i p.2)) < ε) :
    ∃ (F : C(closedDisc, M)) (side : ∀ i, C(ChordInterval, A (label i))),
      (∀ w : d.surface, F (P.embed w) = f (1, w)) ∧
      (∀ i t, F (P.endBoundary i t) = u.map (P.endBoundary i t)) ∧
      (∀ i t, (side i t : M) = F (boundaryInclusion (P.sideArc i t))) ∧
      P.conedClass A label F side = u.polygonClassWithLabels A label := by
  classical
  let γ (i : Fin (n + 1)) := u.map.comp (P.endBoundary i)
  let c (i : Fin (n + 1)) (p : ChordInterval × Square) :=
    if p.2.1 = 0 then γ i p.2.2 else f (p.1, localCollarPoint (D := D) i p.2.1 p.2.2)
  have hc (i : Fin (n + 1)) : Continuous (c i) :=
    continuous_patchedCollar f i (γ i) (hlim i)
  obtain ⟨G, hG, hEnd⟩ := P.exists_parameterExtension f f.continuous
    (fun i p ↦ γ i p.2) c hc (by intro a i t; simp [c])
    (by intro a i r hr t; exact ite_eq_right hr)
  let F : C(closedDisc, M) := G.comp ((ContinuousMap.const closedDisc 1).prodMk (ContinuousMap.id _))
  have hStart (p : closedDisc) : G (0, p) = u.map p := by
    apply congrFun (Continuous.ext_on P.dense_range_embed
      (G.continuous.comp (continuous_const.prodMk continuous_id)) u.map.continuous ?_)
    rintro _ ⟨w, rfl⟩
    exact (hG 0 w).trans (h0 w)
  let K : u.map.Homotopy F := ⟨G, hStart, fun _ ↦ rfl⟩
  have hLabel (a : ChordInterval) (i : Fin (n + 1)) (t : ChordInterval) :
      K (a, boundaryInclusion (P.sideArc i t)) ∈ A (label i) :=
    fill_in_label A label u G f hG hEnd hside a i t
  have hfix (a : ChordInterval) (i : Fin (n + 1)) (t : ChordInterval) :
      K (a, P.endBoundary i t) = u.map (P.endBoundary i t) := hEnd a i t
  let side := P.labelledSideMaps A label F fun i t ↦
    K.apply_one (boundaryInclusion (P.sideArc i t)) ▸ hLabel 1 i t
  have hclass := P.conedClass_eq_of_fixed_end_homotopy A label K hLabel hfix
  refine ⟨F, side, hG 1, hEnd 1, fun _ _ ↦ rfl, ?_⟩
  rw [u.polygonClassWithLabels_eq_conedClass]
  exact hclass.symm

end JainFirst.Unconditional.Extraction.EnergyArea
