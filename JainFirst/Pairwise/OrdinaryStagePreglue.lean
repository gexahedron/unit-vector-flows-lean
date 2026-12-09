module

public import JainFirst.Unconditional.OrdinaryStage.Selection
public import JainFirst.Unconditional.OrdinaryStage.ChordFiniteness
public import JainFirst.Pairwise.MixedStageStationaryCharts
public import JainFirst.Floer.V4.PairExistence.ChordFlowPreglueResidual
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.Strip

/-!
# Literal physical pregluing for the retained ordinary-stage family

The middle chord determines one simultaneous boundary chart, before either
strip is chosen. Every matching pair of actual native strips then has an
eventual compactified preglue in that chart. Its two sides lie on the original
curved graph branes, and its exterior ends are the complete original chord
paths. Outside the fixed neck the map is literally a translated component,
so its original Floer residual is zero there.

This is the proper-stage construction of `strip-gluing--stage-preglue`.
It applies to every member of `OrdinaryStageFamily`, without selecting a new
member, imposing strip regularity, or replacing any native carrier. The
construction uses no analytic weight, so a weight already retained by the
family is unchanged. The protected base stage has its separate local-product
construction. The disjoint final stage has no chord and is covered vacuously.
No Newton correction, strip equation on the neck, finite-energy correction,
or collar assertion is made.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.OrdinaryStagePreglue

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 170000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "M" => (D → UnitSphere)
local notation "W" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

variable {a : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ a F aL)

/-- A normalized chart straightening the two literal boundary supports at
one original middle chord of the selected datum. -/
structure ChartAt (s : Finset E) (middle : mixedStageChord G (P.data s) s) where
  chart : PartialDiffeomorph Iₛ 𝓘(ℝ, W) M W ∞
  center_mem : middle.val chordStart ∈ chart.source
  lowerPlane : Submodule ℝ W
  upperPlane : Submodule ℝ W
  center_zero : chart (middle.val chordStart) = 0
  center_frame : partialChartFrame chart (middle.val chordStart) center_mem =
    tangentSpaceCastModel Iₛ (middle.val chordStart)
  lower_image : chart.toOpenPartialHomeomorph.IsImage G.vertexConstraint lowerPlane
  upper_image : chart.toOpenPartialHomeomorph.IsImage
    (chordFlow (P.data s) 0 1 ⁻¹' edgeStage s) upperPlane

/-- The chart exists for the actual selected datum; endpoint transversality
is derived from the same member's generic axes and Hamiltonian. -/
theorem nonempty_chartAt {s : Finset E} (hs : HeightStage G s)
    (middle : mixedStageChord G (P.data s) s) : Nonempty (ChartAt G φ P s middle) := by
  have hnd := mixedStageCompatibleCore_nondegenerate G φ a (P.height s hs) s
    (genericHeightAxes_nondegenerate G φ P.axes_generic s)
  obtain ⟨ψ, hx, Q₀, Q₁, hzero, hframe, h₀, h₁⟩ :=
    exists_normalized_mixedStageChordChart G φ hnd middle
  exact ⟨⟨ψ, hx, Q₀, Q₁, hzero, hframe, h₀, h₁⟩⟩

/-- Any nonempty stage with a chord is a height stage. This also handles the
protected disjoint final branch without an extra hypothesis on the family. -/
theorem heightStage_of_chord {s : Finset E} (hs : s ≠ ∅)
    (middle : mixedStageChord G (P.data s) s) : HeightStage G s := by
  refine ⟨hs, ?_⟩
  rintro ⟨rfl, hd⟩
  let := isEmpty_chords_final P hd
  exact isEmptyElim middle

/-- One chart chosen from the middle chord, independently of the two strips,
the neck length and any retained analytic weight. -/
def selectedChart {s : Finset E} (hs : s ≠ ∅)
    (middle : mixedStageChord G (P.data s) s) : ChartAt G φ P s middle :=
  Classical.choice (nonempty_chartAt G φ P (heightStage_of_chord G φ P hs middle) middle)

/-- The precise physical properties of a preglue; both full exterior chord
paths and both nonlinear boundary traces belong to the same selected datum. -/
def PhysicalPreglue {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    (c : ChartAt G φ P s middle)
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)
    (R : ℝ) (m : C(Square, M)) : Prop :=
  EqOn (stripMap m) (chordFlowChartPreglue (P.data s) hσ u v c.chart R) Floer.closedStrip ∧
  ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞ (stripMap m) Floer.closedStrip ∧
  (∀ t : ChordInterval, m (chordStart, t) = output.val t) ∧
  (∀ t : ChordInterval, m (chordFinish, t) = input.val t) ∧
  (∀ t : ChordInterval, m (t, chordStart) ∈ G.vertexConstraint) ∧
  (∀ t : ChordInterval, m (t, chordFinish) ∈ edgeStage s) ∧
  (∀ z ∈ Floer.closedStrip, z.1 ≤ -1 → stripMap m z = stripMap u.map (z + (R, 0))) ∧
  (∀ z ∈ Floer.closedStrip, 1 ≤ z.1 → stripMap m z = stripMap v.map (z - (R, 0))) ∧
  (∀ z ∈ Floer.openStrip, 1 < |z.1| → stripResidual (P.data s) m z = 0)

/-- The literal native preglue exists for every matching pair in any one
retained simultaneous chart. No preglue or curved-trace certificate is assumed. -/
theorem eventually_physicalPreglue {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    (c : ChartAt G φ P s middle)
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle) :
    ∀ᶠ R : ℝ in atTop, ∃ m : C(Square, M), PhysicalPreglue G φ P c u v R m := by
  filter_upwards [eventually_chordFlowChartPreglue_compactified (P.data s) hσ u v c.chart
    c.center_mem c.center_zero c.lowerPlane c.upperPlane c.lower_image c.upper_image]
    with R hR
  obtain ⟨m, hm, hs, ho, hi, hl, hu⟩ := hR
  refine ⟨m, hm, hs, ho, hi, hl, hu, ?_, ?_, ?_⟩
  · intro z hz hleft
    exact (hm hz).trans (chordFlowChartPreglue_left (P.data s) hσ u v c.chart R hz hleft)
  · intro z hz hright
    exact (hm hz).trans (chordFlowChartPreglue_right (P.data s) hσ u v c.chart R hz hright)
  · exact fun z hz hneck ↦
      chordFlowChartPreglue_residual_zero_off_neck (P.data s) hσ u v c.chart R m hm hz hneck

/-- The selected-stage action for every nonempty stage, retaining the chart
chosen before the actual matching strips. The disjoint final case is vacuous. -/
theorem eventually_selectedPhysicalPreglue {s : Finset E} (hs : s ≠ ∅)
    (input middle output : mixedStageChord G (P.data s) s)
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle) :
    ∀ᶠ R : ℝ in atTop, ∃ m : C(Square, M),
      PhysicalPreglue G φ P (selectedChart G φ P hs middle) u v R m :=
  eventually_physicalPreglue G φ P (selectedChart G φ P hs middle) u v

/-- One threshold works for any entire finite family of actual matching
pairs. Its finiteness is explicit; no finiteness of a strip moduli space is
inferred from finiteness of its chord set. Neither the charts nor P are changed. -/
theorem finite_family_threshold {ι : Type} [Finite ι] {s : Finset E} (hs : s ≠ ∅)
    (input middle output : ι → mixedStageChord G (P.data s) s)
    (u : ∀ j, Strip (P.data s) (middle j) (output j))
    (v : ∀ j, Strip (P.data s) (input j) (middle j)) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ R ≥ R₀, ∀ j, ∃ m : C(Square, M),
      PhysicalPreglue G φ P (selectedChart G φ P hs (middle j)) (u j) (v j) R m := by
  have hEach := fun j ↦
    eventually_selectedPhysicalPreglue G φ P hs (input j) (middle j) (output j) (u j) (v j)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (eventually_all.2 hEach)
  exact ⟨max 0 T, le_max_left _ _, fun R hR ↦ hT R ((le_max_right _ _).trans hR)⟩

end JainFirst.Pairwise.OrdinaryStagePreglue
