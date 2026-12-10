module

public import JainFirst.Unconditional.ContinuationBreakingPreglue.Splice
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all TauCeti.Geometry.Symplectic.Floer.Pregluing

/-!
# The literal splice of two continuation components

For `continuation-homotopies--composition-preglue`, the two continuation
components occupy the two prescribed windows of the original round trip.
Their translations are fixed by its neck parameter. The middle splice uses
the existing chord-flow chart at their common full chord; no phase or
replacement component is chosen.

This module constructs the actual compactified maps and proves their
smoothness, full outer faces, literal component formulas and moving-boundary
membership. The hypotheses on tracks below are identities of the original
component and round-trip tracks. They contain no assertion about the
constructed preglue. The selected geometric adapter supplies these identities.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.HomotopyCompositionPreglue

open JainFirst.Floer JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Native.BlockG2 (lengthShift_start lengthShift_finish)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {γ : C(ChordInterval, M)}
  (C : ChordFlowCoordinates P L₀ L₁ γ V) (left right : C(Square, M))

/-- The two original continuation maps, placed in the prescribed windows
and spliced only in the common chord-flow chart. -/
def compositionFormula (τ : ℝ) (z : Point) : M :=
  C.flow z.2 (StripGluing.chartPreglue C.chart.toOpenPartialHomeomorph
    (C.straight left) (C.straight right) τ z)

theorem compositionFormula_left {τ : ℝ} {z : Point} (hz : z.1 ≤ -1) :
    compositionFormula C left right τ z = stripMap left (z + (τ, 0)) := by
  unfold compositionFormula
  rw [StripGluing.chartPreglue_left _ _ _ hz]
  unfold ChordFlowCoordinates.straight
  have ht : (z + (τ, 0)).2 = z.2 := by simp
  rw [ht, C.flow_back]

theorem compositionFormula_right {τ : ℝ} {z : Point} (hz : 1 ≤ z.1) :
    compositionFormula C left right τ z = stripMap right (z - (τ, 0)) := by
  unfold compositionFormula
  rw [StripGluing.chartPreglue_right _ _ _ hz]
  unfold ChordFlowCoordinates.straight
  have ht : (z - (τ, 0)).2 = z.2 := by simp
  rw [ht, C.flow_back]

/-- Compactification uses the same translated component maps at the two
infinite ends. -/
def compositionRaw (τ : ℝ) : Square → M :=
  compactifyStrip (compositionFormula C left right τ)
    (compactStripShift τ left) (compactStripShift (-τ) right)

open scoped Classical in
/-- One family for all neck parameters. Above the proved threshold the
map is literally `compositionRaw`; the fallback is never used there. -/
def compositionPreglue (τ : ℝ) : C(Square, M) :=
  if h : Continuous (compositionRaw C left right τ) then
    ⟨compositionRaw C left right τ, h⟩ else left

/-- All map and chart clauses at one neck, before any equation or inverse
is considered. -/
structure CompositionPreglueAt (τ : ℝ) : Prop where
  continuous_raw : Continuous (compositionRaw C left right τ)
  formula : ∀ z ∈ Floer.closedStrip,
    stripMap (compositionPreglue C left right τ) z = compositionFormula C left right τ z
  smooth : ContMDiffOn 𝓘(ℝ, Point) I ∞
    (stripMap (compositionPreglue C left right τ)) Floer.closedStrip
  neck_chart : ∀ z ∈ Icc (-2 : ℝ) 2 ×ˢ Width,
    C.straight left (z + (τ, 0)) ∈ C.chart.source ∧
    C.straight right (z - (τ, 0)) ∈ C.chart.source ∧
    TauCeti.Floer.preglue (fun _ ↦ 0)
      (C.chart.toOpenPartialHomeomorph ∘ C.straight left)
      (C.chart.toOpenPartialHomeomorph ∘ C.straight right) τ z ∈ C.chart.target
  atOutput : ∀ t, compositionPreglue C left right τ (chordStart, t) =
    left (chordStart, t)
  atInput : ∀ t, compositionPreglue C left right τ (chordFinish, t) =
    right (chordFinish, t)
  left_formula : ∀ z ∈ Floer.closedStrip, z.1 ≤ -1 →
    stripMap (compositionPreglue C left right τ) z = stripMap left (z + (τ, 0))
  right_formula : ∀ z ∈ Floer.closedStrip, 1 ≤ z.1 →
    stripMap (compositionPreglue C left right τ) z = stripMap right (z - (τ, 0))
  left_compact : ∀ p : Square, p.1 ≤ stripParameter (-1) →
    compositionPreglue C left right τ p = compactStripShift τ left p
  right_compact : ∀ p : Square, stripParameter 1 ≤ p.1 →
    compositionPreglue C left right τ p = compactStripShift (-τ) right p

/-- Smoothness and chart containment suffice for every actual map clause. -/
theorem compositionPreglueAt_of_good {τ : ℝ}
    (hS : ContMDiffOn 𝓘(ℝ, Point) I ∞
      (compositionFormula C left right τ) Floer.closedStrip)
    (hN : ∀ z ∈ Icc (-2 : ℝ) 2 ×ˢ Width,
      C.straight left (z + (τ, 0)) ∈ C.chart.source ∧
      C.straight right (z - (τ, 0)) ∈ C.chart.source ∧
      TauCeti.Floer.preglue (fun _ ↦ 0)
        (C.chart.toOpenPartialHomeomorph ∘ C.straight left)
        (C.chart.toOpenPartialHomeomorph ∘ C.straight right) τ z ∈ C.chart.target) :
    CompositionPreglueAt C left right τ := by
  have hfl : ∀ z ∈ Floer.closedStrip, z.1 ≤ -1 →
      compositionFormula C left right τ z = stripMap (compactStripShift τ left) z := by
    intro z _ hz
    rw [compositionFormula_left C left right hz, stripMap_compactStripShift]
    exact congrArg (stripMap left) (Prod.ext rfl (add_zero _))
  have hfr : ∀ z ∈ Floer.closedStrip, 1 ≤ z.1 →
      compositionFormula C left right τ z = stripMap (compactStripShift (-τ) right) z := by
    intro z _ hz
    rw [compositionFormula_right C left right hz, stripMap_compactStripShift]
    exact congrArg (stripMap right) (Prod.ext (sub_eq_add_neg _ _) (sub_zero _))
  have hcont : Continuous (compositionRaw C left right τ) :=
    continuous_compactifyStrip hS.continuousOn hfl hfr
  have hcoe : ∀ p, compositionPreglue C left right τ p = compositionRaw C left right τ p := by
    intro p
    simp only [compositionPreglue, hcont, ↓reduceDIte]
    rfl
  have hform : ∀ z ∈ Floer.closedStrip,
      stripMap (compositionPreglue C left right τ) z = compositionFormula C left right τ z :=
    fun z hz ↦ (hcoe _).trans (compactifyStrip_stripParameter _ _ _ hz)
  refine ⟨hcont, hform, hS.congr hform, hN, ?_, ?_,
    fun z hz hl ↦ (hform z hz).trans (compositionFormula_left C left right hl),
    fun z hz hr ↦ (hform z hz).trans (compositionFormula_right C left right hr),
    fun p hp ↦ (hcoe p).trans (compactifyStrip_eq_left hfl p hp),
    fun p hp ↦ (hcoe p).trans (compactifyStrip_eq_right hfr p hp)⟩
  · intro t
    rw [hcoe, compositionRaw, compactifyStrip_start]
    simp only [compactStripShift_apply, lengthShift_start]
  · intro t
    rw [hcoe, compositionRaw, compactifyStrip_finish]
    simp only [compactStripShift_apply, lengthShift_finish]

/-- Matching full chord faces and the original component smoothness give
the actual preglue at every sufficiently large neck. All chart/seam
containment assertions are proved from convergence. -/
theorem eventually_compositionPreglueAt
    (hleft : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap left) Floer.closedStrip)
    (hright : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap right) Floer.closedStrip)
    (hleftEnd : ∀ t, left (chordFinish, t) = γ t)
    (hrightEnd : ∀ t, right (chordStart, t) = γ t) :
    ∀ᶠ τ : ℝ in atTop, CompositionPreglueAt C left right τ := by
  have hL := C.straight_smooth left hleft
  have hR := C.straight_smooth right hright
  have hlimL := C.tendsto_straight_atTop left hleftEnd
  have hlimR := C.tendsto_straight_atBot right hrightEnd
  have hS := StripGluing.eventually_contMDiffOn_chartPreglue C.chart
    C.center_mem C.center_zero hL hR hlimL hlimR
  have hN := StripGluing.eventually_commonChart_preglue_mem_target
    C.chart.toOpenPartialHomeomorph C.center_mem C.center_zero hlimL hlimR
  filter_upwards [hS, hN] with τ hτS hτN
  apply compositionPreglueAt_of_good C left right ?_ hτN
  have ht : ContMDiff 𝓘(ℝ, Point) 𝓘(ℝ) ∞ (Prod.snd : Point → ℝ) :=
    contDiff_snd.contMDiff
  have hflow := C.flow_smooth.comp_contMDiffOn (ht.contMDiffOn.prodMk hτS)
  exact hflow.mono fun z hz ↦ ⟨mem_univ _, hz⟩

/-- A threshold with the fixed geometric lower bound, chosen without
changing either original component or its full endpoints. -/
theorem exists_compositionPreglueAt
    (hleft : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap left) Floer.closedStrip)
    (hright : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap right) Floer.closedStrip)
    (hleftEnd : ∀ t, left (chordFinish, t) = γ t)
    (hrightEnd : ∀ t, right (chordStart, t) = γ t) :
    ∃ τ₀ : ℝ, 2 ≤ τ₀ ∧ ∀ τ ≥ τ₀, CompositionPreglueAt C left right τ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_compositionPreglueAt C left right hleft hright hleftEnd hrightEnd)
  exact ⟨max 2 N, le_max_left _ _, fun τ hτ ↦ hN τ ((le_max_right _ _).trans hτ)⟩

/-- Exact identities of the original component tracks and the original
round-trip track at a fixed neck. No preglue occurs in this contract. -/
structure CompositionTracks (lowerLeft lowerRight lower : ChordInterval → Set M)
    (middle : Set M) (τ : ℝ) : Prop where
  left_eq : ∀ s : ℝ, s ≤ -1 →
    lower (stripParameter s) = lowerLeft (stripParameter (s + τ))
  right_eq : ∀ s : ℝ, 1 ≤ s →
    lower (stripParameter s) = lowerRight (stripParameter (s - τ))
  middle_eq : ∀ s ∈ Icc (-1 : ℝ) 1, lower (stripParameter s) = middle
  left_middle_eq : ∀ s ∈ Icc (-1 : ℝ) 1,
    lowerLeft (stripParameter (s + τ)) = middle
  right_middle_eq : ∀ s ∈ Icc (-1 : ℝ) 1,
    lowerRight (stripParameter (s - τ)) = middle
  at_start : lower chordStart = lowerLeft chordStart
  at_finish : lower chordFinish = lowerRight chordFinish

variable {C left right}

/-- The original round-trip lower track is preserved at every point of
the compactified lower boundary. -/
theorem CompositionPreglueAt.atLower {τ : ℝ}
    (h : CompositionPreglueAt C left right τ)
    {lowerLeft lowerRight lower : ChordInterval → Set M}
    (htracks : CompositionTracks lowerLeft lowerRight lower L₀ τ)
    (hleft : ∀ c, left (c, chordStart) ∈ lowerLeft c)
    (hright : ∀ c, right (c, chordStart) ∈ lowerRight c) :
    ∀ c, compositionPreglue C left right τ (c, chordStart) ∈ lower c := by
  intro c
  rcases chordInterval_cases c with hc | hc | ⟨s, rfl⟩
  · subst c
    rw [h.atOutput, htracks.at_start]
    exact hleft _
  · subst c
    rw [h.atInput, htracks.at_finish]
    exact hright _
  · rw [← stripMap_lower]
    by_cases hl : s ≤ -1
    · rw [h.left_formula (s, 0) (by exact ⟨le_rfl, zero_le_one⟩) hl,
        htracks.left_eq s hl]
      simpa only [Prod.mk_add_mk, add_zero, stripMap_lower] using hleft (stripParameter (s + τ))
    by_cases hr : 1 ≤ s
    · rw [h.right_formula (s, 0) (by exact ⟨le_rfl, zero_le_one⟩) hr,
        htracks.right_eq s hr]
      simpa only [Prod.mk_sub_mk, sub_zero, stripMap_lower] using hright (stripParameter (s - τ))
    have hs : s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [h.formula (s, 0) (by exact ⟨le_rfl, zero_le_one⟩), htracks.middle_eq s hs]
    unfold compositionFormula
    rw [C.flow_zero]
    apply chartPreglue_neck_mem C.chart.toOpenPartialHomeomorph
      (C.straight left) (C.straight right) τ 0 L₀ C.lowerPlane C.lower_image
      (fun r hr ↦ h.neck_chart (r, 0) ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩,
        ⟨le_rfl, zero_le_one⟩⟩) ?_ ?_ s hs
    · intro r hr
      rw [show ((r, (0 : ℝ)) + (τ, 0) : Point) = (r + τ, 0) from
        Prod.ext rfl (add_zero 0), C.straight_lower, stripMap_lower]
      simpa only [htracks.left_middle_eq r hr] using hleft (stripParameter (r + τ))
    · intro r hr
      rw [show ((r, (0 : ℝ)) - (τ, 0) : Point) = (r - τ, 0) from
        Prod.ext rfl (sub_zero 0), C.straight_lower, stripMap_lower]
      simpa only [htracks.right_middle_eq r hr] using hright (stripParameter (r - τ))

/-- The original fixed upper brane is preserved on the full compactified
upper boundary, including the two seams and both outer corners. -/
theorem CompositionPreglueAt.atUpper {τ : ℝ}
    (h : CompositionPreglueAt C left right τ)
    (hleft : ∀ c, left (c, chordFinish) ∈ L₁)
    (hright : ∀ c, right (c, chordFinish) ∈ L₁) :
    ∀ c, compositionPreglue C left right τ (c, chordFinish) ∈ L₁ := by
  intro c
  rcases chordInterval_cases c with hc | hc | ⟨s, rfl⟩
  · subst c
    rw [h.atOutput]
    exact hleft _
  · subst c
    rw [h.atInput]
    exact hright _
  · rw [← stripMap_upper]
    by_cases hl : s ≤ -1
    · rw [h.left_formula (s, 1) (by exact ⟨zero_le_one, le_rfl⟩) hl]
      simpa only [Prod.mk_add_mk, add_zero, stripMap_upper] using hleft (stripParameter (s + τ))
    by_cases hr : 1 ≤ s
    · rw [h.right_formula (s, 1) (by exact ⟨zero_le_one, le_rfl⟩) hr]
      simpa only [Prod.mk_sub_mk, sub_zero, stripMap_upper] using hright (stripParameter (s - τ))
    have hs : s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [h.formula (s, 1) (by exact ⟨zero_le_one, le_rfl⟩)]
    change StripGluing.chartPreglue C.chart.toOpenPartialHomeomorph
      (C.straight left) (C.straight right) τ (s, 1) ∈ C.flow 1 ⁻¹' L₁
    apply chartPreglue_neck_mem C.chart.toOpenPartialHomeomorph
      (C.straight left) (C.straight right) τ 1 (C.flow 1 ⁻¹' L₁) C.upperPlane C.upper_image
      (fun r hr ↦ h.neck_chart (r, 1) ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩,
        ⟨zero_le_one, le_rfl⟩⟩) ?_ ?_ s hs
    · intro r _
      rw [show ((r, (1 : ℝ)) + (τ, 0) : Point) = (r + τ, 1) from
        Prod.ext rfl (add_zero 1)]
      unfold ChordFlowCoordinates.straight
      rw [stripMap_upper]
      exact C.back_mem_upper (hleft _)
    · intro r _
      rw [show ((r, (1 : ℝ)) - (τ, 0) : Point) = (r - τ, 1) from
        Prod.ext rfl (sub_zero 1)]
      unfold ChordFlowCoordinates.straight
      rw [stripMap_upper]
      exact C.back_mem_upper (hright _)

end JainFirst.Unconditional.HomotopyCompositionPreglue
