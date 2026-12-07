module

public import JainFirst.Pairwise.NativeBaseStagePreglueClocks
public import JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Pairwise.OrdinaryStagePreglue
import all JainFirst.Floer.StripBreakPhysicalCuts

/-! The retained ordinary preglue is approached globally in physical
values. The middle estimate concerns its actual cutoff map and exact
middle chord, and the two exteriors are literal profile translations. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.OrdinaryStagePreglue

open Floer Floer.V4 NativeInterface.V2 Unconditional.OrdinaryStage NativeRestoredStage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 180000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL}
  {s : Finset E}

local notation "Pt" => (Dart E → UnitSphere)
local notation "CI" => ChordInterval
local notation "Square" => (CI × CI)

private theorem ordinary_physicalPreglue_of_nonempty
    (hs : s ≠ ∅) {i m o : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) m o} {v : Strip (P.data s) i m}
    {R : ℝ} {B : C(Square,Pt)}
    (h : OriginalConstruction G φ P s i m o u v R B) :
    PhysicalPreglue G φ P (selectedChart G φ P hs m) u v R B := by
  cases h with
  | base _ => exact (hs rfl).elim
  | height _ hB => exact hB

/-- On the entire closed centre window, every certified ordinary preglue
at a sufficiently large neck approaches the actual full middle chord. -/
theorem OriginalConstruction.eventually_middle_values
    {i m o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) m o) (v : Strip (P.data s) i m) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ B : C(Square,Pt),
      OriginalConstruction G φ P s i m o u v R B →
      ∀ a ∈ Icc (-1 : ℝ) 1, ∀ t : CI,
        dist (B (stripParameter a,t)) (m.val t) < η := by
  by_cases hs : s = ∅
  · subst s
    filter_upwards [eventually_basePreglue_neck_close G φ P u v hη] with R hR B hB a ha t
    cases hB with
    | base B => exact hR B a ha t
    | height hs _ => exact (hs rfl).elim
  · let c := selectedChart G φ P hs m
    filter_upwards [eventually_stageChordFlowPreglue_neck_close (P.data s) u v
      c.chart c.center_mem c.center_zero hη] with R hR B hB a ha t
    have hh := ordinary_physicalPreglue_of_nonempty hs hB
    have he := hh.1 (show (a,t.val) ∈ Floer.closedStrip from t.property)
    have hBt : B (stripParameter a,t) =
        chordFlowChartPreglue (P.data s) (sphereProductForm_isSymplectic (Dart E))
          u v c.chart R (a,t.val) := by
      simpa only [stripMap,projIcc_of_mem zero_le_one t.property] using he
    rw [hBt]
    exact hR a ha t

/-- The two overlaps with the actual exterior strips also approach
the original matching chord. This enlarged window allows smooth
unique patching at both cut locations without altering the preglue. -/
theorem OriginalConstruction.eventually_enlarged_middle_values
    {i m o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) m o) (v : Strip (P.data s) i m) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ B : C(Square,Pt),
      OriginalConstruction G φ P s i m o u v R B →
      ∀ a : ℝ, |a| ≤ 2 → ∀ t : CI,
        dist (B (stripParameter a,t)) (m.val t) < η := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 u.tendsto_slice_atInput η hη)
  obtain ⟨Q,hQ⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 v.tendsto_slice_atOutput η hη)
  filter_upwards [OriginalConstruction.eventually_middle_values u v hη,
    eventually_ge_atTop (L+2), eventually_ge_atTop (2-Q)] with R hM hRL hRQ B hCert a ha t
  have H := hCert.physical G φ P
  have ht : chordParameter t.val = t := projIcc_of_mem zero_le_one t.property
  have hClosed : (a,t.val) ∈ Floer.closedStrip := t.property
  obtain ⟨haL,haR⟩ := abs_le.1 ha
  by_cases h₁ : a ≤ -1
  · have h := H.2.2.2.2.2.1 (a,t.val) hClosed h₁
    change B (stripParameter a,chordParameter t.val) =
      u.map (stripParameter (a+R),chordParameter (t.val+0)) at h
    rw [add_zero,ht] at h
    rw [h]
    exact (ContinuousMap.dist_apply_le_dist (f := u.slice (a+R)) (g := m.val) t).trans_lt (hL (a+R) (by linarith))
  · by_cases h₂ : 1 ≤ a
    · have h := H.2.2.2.2.2.2.1 (a,t.val) hClosed h₂
      change B (stripParameter a,chordParameter t.val) =
        v.map (stripParameter (a-R),chordParameter (t.val-0)) at h
      rw [sub_zero,ht] at h
      rw [h]
      exact (ContinuousMap.dist_apply_le_dist (f := v.slice (a-R)) (g := m.val) t).trans_lt (hQ (a-R) (by linarith))
    · exact hM B hCert a ⟨(lt_of_not_ge h₁).le,(lt_of_not_ge h₂).le⟩ t

/-- Combine both exact exterior formulas with the two middle-window
estimates. The closeness holds on the compactified strip, not merely
on each fixed physical window. -/
theorem RestoredPreglue.global_physical_closeness_of_windows
    {i m o : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) m o} {v : Strip (P.data s) i m} {R δ η : ℝ}
    (B : RestoredPreglue G φ P u v R δ) (w : Strip (P.data s) i o) (hη : 0 < η)
    (hL : ∀ a ≤ -1, ∀ t : CI, dist (w.slice a t) (u.slice (a+R) t) < η / 2)
    (hR : ∀ a ≥ 1, ∀ t : CI, dist (w.slice a t) (v.slice (a-R) t) < η / 2)
    (hM : ∀ a ∈ Icc (-1 : ℝ) 1, ∀ t : CI, dist (w.slice a t) (m.val t) < η / 2)
    (hBm : ∀ a ∈ Icc (-1 : ℝ) 1, ∀ t : CI,
      dist (B.map (stripParameter a,t)) (m.val t) < η / 2) :
    ∀ q : Square, dist (w.map q) (B.map q) < η := by
  have H := B.construction.physical G φ P
  rintro ⟨x,t⟩
  rcases param_cases x with rfl | rfl | ⟨a,rfl⟩
  · change dist (w.map (chordStart,t)) (B.map (chordStart,t)) < η
    rw [w.atOutput,H.2.1,dist_self]
    exact hη
  · change dist (w.map (chordFinish,t)) (B.map (chordFinish,t)) < η
    rw [w.atInput,H.2.2.1,dist_self]
    exact hη
  · have ht : chordParameter t.val = t := projIcc_of_mem zero_le_one t.property
    have hs : (a,t.val) ∈ Floer.closedStrip := t.property
    by_cases h₁ : a ≤ -1
    · have h := H.2.2.2.2.2.1 (a,t.val) hs h₁
      change B.map (stripParameter a,chordParameter t.val) =
        u.map (stripParameter (a+R),chordParameter (t.val+0)) at h
      rw [add_zero,ht] at h
      rw [h]
      exact (hL a h₁ t).trans (half_lt_self hη)
    · by_cases h₂ : 1 ≤ a
      · have h := H.2.2.2.2.2.2.1 (a,t.val) hs h₂
        change B.map (stripParameter a,chordParameter t.val) =
          v.map (stripParameter (a-R),chordParameter (t.val-0)) at h
        rw [sub_zero,ht] at h
        rw [h]
        exact (hR a h₂ t).trans (half_lt_self hη)
      · have ha : a ∈ Icc (-1 : ℝ) 1 := ⟨(lt_of_not_ge h₁).le,(lt_of_not_ge h₂).le⟩
        apply (dist_triangle _ (m.val t) _).trans_lt
        have h := hBm a ha t
        rw [dist_comm] at h
        exact (add_lt_add (hM a ha t) h).trans_eq (by ring)

end JainFirst.Pairwise.OrdinaryStagePreglue

/-- info: 'JainFirst.Pairwise.OrdinaryStagePreglue.OriginalConstruction.eventually_middle_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStagePreglue.OriginalConstruction.eventually_middle_values

/-- info: 'JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue.global_physical_closeness_of_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStagePreglue.RestoredPreglue.global_physical_closeness_of_windows

/-- info: 'JainFirst.Pairwise.OrdinaryStagePreglue.OriginalConstruction.eventually_enlarged_middle_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStagePreglue.OriginalConstruction.eventually_enlarged_middle_values
