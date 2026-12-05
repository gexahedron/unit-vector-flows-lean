module

public import JainFirst.Pairwise.NativeBaseStageRetainedWindow
public import JainFirst.Pairwise.NativeBaseStageRetainedExterior
import all JainFirst.Pairwise.OrdinaryStagePreglueBaseBackground

/-!
# Growing middle-patch control for the same retained base operator

The original full-dart factor tails and the vanishing fixed neck-window
estimate give actual `C¹`-smallness on `|s| < 7R/16`. The two plateaus are
the literal translated original strips. This is the growing middle patch
used by the existing retained splice inverse construction, not a fixed
compact-window convergence statement.

The final theorem applies at every stage to every original retained frame
family. Its core, auxiliary axes, offset and moving trace planes are those
of `W.restored R hR`; no new frame family or weight is selected.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeBaseStageRetained

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis
open OrdinaryStagePreglue JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.Frames
open JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes₀ : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ axes₀ F aL)

/-- Each original base strip approaches its complete original end with
small raw value and derivative in the full finite-product norm. -/
theorem eventually_baseStrip_raw_C1_small
    {i o : mixedStageChord G (P.data ∅) ∅} (u : Strip (P.data ∅) i o)
    (out : Bool) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in (if out = true then (atBot : Filter ℝ) else atTop),
      ∀ t ∈ Icc (0 : ℝ) 1,
        ‖rawOf (chordFlowStraightenedMap
            (sphereProductForm_isSymplectic (Dart E)).isNondegenerate u) (x, t) -
          rawPoint ((if out then o else i).val chordStart)‖ ≤ η ∧
        (t ∈ Ioo (0 : ℝ) 1 →
          ‖fderiv ℝ (rawOf (chordFlowStraightenedMap
            (sphereProductForm_isSymplectic (Dart E)).isNondegenerate u)) (x, t)‖ ≤ η) := by
  obtain ⟨κ, hκ, hTails⟩ := exists_baseStrip_raw_tails G φ P
  let f := rawOf (chordFlowStraightenedMap
    (sphereProductForm_isSymplectic (Dart E)).isNondegenerate u)
  have hρ : Tendsto (fun x : ℝ ↦ Real.exp (-κ * |x|))
      (if out = true then (atBot : Filter ℝ) else atTop) (𝓝 0) := by
    have habs : Tendsto (fun x : ℝ ↦ |x|)
        (if out = true then (atBot : Filter ℝ) else atTop) atTop := by
      cases out
      · exact tendsto_abs_atTop_atTop
      · exact tendsto_abs_atBot_atTop
    exact Real.tendsto_exp_atBot.comp (habs.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))
  obtain ⟨C, -, hFull⟩ := exists_closedStrip_tail_C1_pi f
    (rawPoint ((if out then o else i).val chordStart))
    (Eventually.of_forall (fun x : ℝ ↦ Real.exp_nonneg (-κ * |x|)))
    (hTails i o u out)
  have hCρ : Tendsto (fun x : ℝ ↦ C * Real.exp (-κ * |x|))
      (if out = true then (atBot : Filter ℝ) else atTop) (𝓝 0) := by
    simpa using hρ.const_mul C
  filter_upwards [hFull, hCρ.eventually (gt_mem_nhds hη)] with x hx hCη t ht
  have hBound := (hx t ht).2.trans hCη.le
  refine ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans hBound, fun htO ↦ ?_⟩
  change ‖fderiv ℝ f (x, t)‖ ≤ η
  rw [← fderivWithin_of_mem_nhds (closedStrip_mem_nhds_of_open htO)]
  exact (le_add_of_nonneg_left (norm_nonneg _)).trans hBound

/-- The actual straightened base preglue is `C¹`-small on the growing
middle patch required by the retained splice inverse construction. -/
theorem eventually_base_rawCore_small
    (input middle output : mixedStageChord G (P.data ∅) ∅)
    (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle)
    (a : Dart E → Vec3)
    (hH : (P.data ∅).hamiltonian = (mixedStageRoundData a).hamiltonian)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop,
      ∀ (m : C(ChordInterval × ChordInterval, Dart E → UnitSphere))
        (h : OriginalConstruction G φ P ∅ input middle output u v R m),
        ∀ z ∈ Floer.closedStrip, |z.1| < 7 * R / 16 →
          ‖rawCore h a z - rawPoint (middle.val chordStart)‖ ≤ η ∧
          (z ∈ Floer.openStrip → ‖fderiv ℝ (rawCore h a) z‖ ≤ η) := by
  have hω := (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.1
    (eventually_baseStrip_raw_C1_small G φ P u false hη)
  obtain ⟨X₂, hX₂⟩ := eventually_atBot.1
    (eventually_baseStrip_raw_C1_small G φ P v true hη)
  filter_upwards [eventually_baseNeck_C1_small G φ P input middle output u v a hH hη,
    eventually_ge_atTop (16 / 9 * max X₁ (-X₂))] with R hWindow hRX
  intro m h z hz hz7
  have hp := h.physical G φ P
  have hX : max X₁ (-X₂) ≤ 9 * R / 16 := by linarith
  rcases le_or_gt |z.1| 1 with hz1 | hz1
  · refine ⟨(hWindow m h z hz hz1).1, fun hzO ↦ ?_⟩
    rw [← fderivWithin_of_mem_nhds (closedStrip_mem_nhds_of_open hzO)]
    exact (hWindow m h z hz hz1).2
  · rcases lt_abs.1 hz1 with hpos | hneg
    · have hval (z' : ℝ × ℝ) (hz' : z' ∈ Floer.closedStrip) (hx' : 1 ≤ z'.1) :
          rawCore h a z' = rawOf (chordFlowStraightenedMap hω v) (z'.1 - R, z'.2) := by
        funext d
        change WithLp.ofLp (stripMap ((FullPhysicalPreglue.core G hp).straightened a) z' d : Vec3) = _
        rw [straightened_right_eq a hH hp hz' hx']
        rfl
      have hxl : z.1 - R ≤ X₂ := by
        have := (abs_lt.1 hz7).2
        linarith [le_max_right X₁ (-X₂)]
      obtain ⟨hv0, hv1⟩ := hX₂ (z.1 - R) hxl z.2 hz
      refine ⟨(hval z hz hpos.le) ▸ hv0, fun hzO ↦ ?_⟩
      have hgerm : rawCore h a =ᶠ[𝓝 z]
          fun z' ↦ rawOf (chordFlowStraightenedMap hω v) (z' + (-R, 0)) := by
        filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hpos,
          closedStrip_mem_nhds_of_open hzO] with z' hz'1 hz'S
        rw [hval z' hz'S (le_of_lt hz'1)]
        congr 1
        ext <;> simp [sub_eq_add_neg]
      rw [hgerm.fderiv_eq, fderiv_comp_add_right]
      have hpt : z + (-R, 0) = (z.1 - R, z.2) := by ext <;> simp [sub_eq_add_neg]
      rw [hpt]
      exact hv1 hzO
    · have hx : z.1 < -1 := by linarith
      have hval (z' : ℝ × ℝ) (hz' : z' ∈ Floer.closedStrip) (hx' : z'.1 ≤ -1) :
          rawCore h a z' = rawOf (chordFlowStraightenedMap hω u) (z'.1 + R, z'.2) := by
        funext d
        change WithLp.ofLp (stripMap ((FullPhysicalPreglue.core G hp).straightened a) z' d : Vec3) = _
        rw [straightened_left_eq a hH hp hz' hx']
        rfl
      have hxl : X₁ ≤ z.1 + R := by
        have := (abs_lt.1 hz7).1
        linarith [le_max_left X₁ (-X₂)]
      obtain ⟨hu0, hu1⟩ := hX₁ (z.1 + R) hxl z.2 hz
      refine ⟨(hval z hz hx.le) ▸ hu0, fun hzO ↦ ?_⟩
      have hgerm : rawCore h a =ᶠ[𝓝 z]
          fun z' ↦ rawOf (chordFlowStraightenedMap hω u) (z' + (R, 0)) := by
        filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hx,
          closedStrip_mem_nhds_of_open hzO] with z' hz'1 hz'S
        rw [hval z' hz'S (le_of_lt hz'1)]
        congr 1
        ext <;> simp
      rw [hgerm.fderiv_eq, fderiv_comp_add_right]
      have hpt : z + (R, 0) = (z.1 + R, z.2) := by ext <;> simp
      rw [hpt]
      exact hu1 hzO

/-- Every retained restored family, including the empty stage, satisfies
the actual growing-patch estimate with its own unchanged auxiliary axes. -/
theorem eventually_retained_rawCore_small_allStage
    {δ : ℝ} (hw : StageWeight G φ P δ) {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
    (W : RetainedFrames G φ hw u v) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ hR : W.frames.start ≤ R,
      ∀ z ∈ Floer.closedStrip, |z.1| < 7 * R / 16 →
        ‖rawCore (W.restored R hR).construction (W.restored R hR).auxiliaryAxes z -
          rawPoint (middle.val chordStart)‖ ≤ η ∧
        (z ∈ Floer.openStrip →
          ‖fderiv ℝ (rawCore (W.restored R hR).construction
            (W.restored R hR).auxiliaryAxes) z‖ ≤ η) := by
  have hCore : ∀ᶠ R : ℝ in atTop,
      ∀ (m : C(ChordInterval × ChordInterval, Dart E → UnitSphere))
        (h : OriginalConstruction G φ P s input middle output u v R m),
        ∀ z ∈ Floer.closedStrip, |z.1| < 7 * R / 16 →
          ‖rawCore h W.axes z - rawPoint (middle.val chordStart)‖ ≤ η ∧
          (z ∈ Floer.openStrip → ‖fderiv ℝ (rawCore h W.axes) z‖ ≤ η) := by
    by_cases hs : s = ∅
    · subst s
      exact eventually_base_rawCore_small G φ P input middle output u v W.axes
        W.hamiltonian_eq hη
    · exact eventually_rawCore_small G φ P hw hs input middle output u v W.axes
        W.hamiltonian_eq η hη
  filter_upwards [hCore] with R hR hRs
  rw [(W.restored_framed R hRs).1]
  exact hR _ (W.restored R hRs).construction

end JainFirst.Pairwise.NativeBaseStageRetained
