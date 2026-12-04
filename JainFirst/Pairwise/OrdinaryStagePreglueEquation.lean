module

public import JainFirst.Pairwise.OrdinaryStagePreglueBaseError
public import JainFirst.Pairwise.OrdinaryStagePreglueBaseBackground
import all JainFirst.Pairwise.OrdinaryStagePreglueBase
import all JainFirst.Pairwise.OrdinaryStagePreglueBackground
import all JainFirst.Pairwise.OrdinaryStagePreglueSection

/-!
# The original-weight restored equation for every selected ordinary stage

The construction certificate retains the literal chart preglue, or the
original finite vertex packet at the empty stage.  The completed equation
is constructed at that very map, with the original weight and full chord
paths.  The decay rate is selected before the strips and neck parameter;
the comparison constant may depend on the broken pair but is fixed before
the neck.  No uniform nonlinear remainder or inverse is asserted here.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.OrdinaryStagePreglue

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {axes : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL)

/-- A certificate of the literal original construction.  The base branch
retains all local charts and their exact original-dart assembly; the height
branch retains the chart chosen from the same middle chord before the neck. -/
inductive OriginalConstruction :
    (s : Finset E) → (input middle output : mixedStageChord G (P.data s) s) →
      Strip (P.data s) middle output → Strip (P.data s) input middle →
      ℝ → C(Square, Pt) → Prop where
  | base {input middle output : mixedStageChord G (P.data ∅) ∅}
      {u : Strip (P.data ∅) middle output} {v : Strip (P.data ∅) input middle} {R : ℝ}
      (B : BasePregluePacket G φ P u v R) :
      OriginalConstruction ∅ input middle output u v R B.map
  | height {s : Finset E} (hs : s ≠ ∅)
      {input middle output : mixedStageChord G (P.data s) s}
      {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
      {R : ℝ} {m : C(Square, Pt)}
      (hm : PhysicalPreglue G φ P (selectedChart G φ P hs middle) u v R m) :
      OriginalConstruction s input middle output u v R m

/-- Both literal constructions have the same complete physical properties. -/
theorem OriginalConstruction.physical {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
    {R : ℝ} {m : C(Square, Pt)}
    (h : OriginalConstruction G φ P s input middle output u v R m) :
    FullPhysicalPreglue G u v R m := by
  cases h with
  | base B => exact B.physical
  | height hs hm => exact hm.2

/-- The completed equation is tied to its original constructed preglue.
Its centre offset is the actual weighted geometric residual, not an
arbitrary target element or an assumed equation identification. -/
structure RestoredPreglue {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)
    (R δ : ℝ) where
  map : C(Square, Pt)
  construction : OriginalConstruction G φ P s input middle output u v R map
  auxiliaryAxes : Dart E → Vec3
  transport : StripProductTransport
    ((FullPhysicalPreglue.core G (construction.physical G φ P)).straightened auxiliaryAxes)
  coefficientSection : CoefficientSection G φ auxiliaryAxes
    (FullPhysicalPreglue.core G (construction.physical G φ P)) transport (P.data s) δ
  offset : StripLp (E := Fibre) 4
  offset_ae : (offset : Point → Fibre) =ᵐ[μ] fun z ↦
    Real.exp (δ * |z.1|) • mixedStageCompatibleCoreSpatialZerothResidual G φ auxiliaryAxes
      (FullPhysicalPreglue.core G (construction.physical G φ P)) (P.data s).complexStructure
        (coefficientSection.background z, 0)

namespace RestoredPreglue

variable {G φ P} {s : Finset E}
  {input middle output : mixedStageChord G (P.data s) s}
  {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {R δ : ℝ}
  (B : RestoredPreglue G φ P u v R δ)

/-- The actual native chart, with the original input and output chord indices. -/
def nativeChart : StripSectionChart (I := sphereProductModel D) (M := Pt)
    (P.data s) input output 4 δ :=
  B.coefficientSection.chart input output B.offset

/-- The chart's centre is exactly the retained preglue map. -/
theorem nativeChart_center : B.nativeChart.map 0 = B.map :=
  B.coefficientSection.map_zero

/-- Every state of this same chart has the original entire exterior paths.
This supplements SectionRealized, whose chord parameters alone do not
encode end values. -/
theorem nativeChart_full_ends : ∀ b t,
    B.nativeChart.map b (chordStart, t) = output.val t ∧
      B.nativeChart.map b (chordFinish, t) = input.val t := by
  intro b t
  exact ⟨(B.coefficientSection.ends_fixed b t).1.trans
      ((B.construction.physical G φ P).2.1 t),
    (B.coefficientSection.ends_fixed b t).2.trans
      ((B.construction.physical G φ P).2.2.1 t)⟩

/-- The completed map realizes the original physical equation on its whole
dense smooth core, with actual original lower and upper tangent planes. -/
theorem nativeChart_realized (hδ : 0 < δ) :
    B.nativeChart.SectionRealized (P.data s) input output
      (graphBranes G φ Floer.V2.Label.vertex) (nativeStageBrane s) :=
  B.coefficientSection.chart_realized input output hδ B.offset B.offset_ae

end RestoredPreglue

/-- The empty-stage original vertex packet carries a constructed completed
equation at every sufficiently large neck, with no supplied product-end
nondegeneracy and no supplied coefficient-section premise. -/
theorem exists_base_restoredPreglue_error {δ : ℝ} (hδ : 0 < δ) :
    ∃ κ > (0 : ℝ),
      ∀ (input middle output : mixedStageChord G (P.data ∅) ∅)
        (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle),
      ∃ K > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∃ B : RestoredPreglue G φ P u v R δ,
        ‖B.nativeChart.sectionMap 0‖ ≤ K * Real.exp (-(κ * R)) := by
  obtain ⟨κ, hκ, hError⟩ := exists_basePacket_restored_error G φ P hδ.le
  refine ⟨κ, hκ, fun input middle output u v ↦ ?_⟩
  obtain ⟨K, hK, hEstimate⟩ := hError input middle output u v
  refine ⟨K, hK, ?_⟩
  filter_upwards [hEstimate, eventually_basePregluePacket G φ P input middle output u v]
    with R hR hPacket
  obtain ⟨Q⟩ := hPacket
  obtain ⟨T, ⟨C⟩⟩ := exists_basePreglueCoefficientSection G φ P hδ.le Q.physical
  obtain ⟨offset, hOffset, hNorm⟩ := hR Q (baseAxes G φ ε) T C
  let B : RestoredPreglue G φ P u v R δ :=
    ⟨Q.map, .base Q, baseAxes G φ ε, T, C, offset, hOffset⟩
  exact ⟨B, hNorm⟩

/-- Every stage of the same selected ordinary family has a literal preglue
with an exponentially small restored physical residual at its unchanged
positive weight.  The rate and comparison constants precede the neck;
the constant may depend on the broken pair.  The exact construction,
centre map, entire exterior paths and full native section realization are
retained together. -/
theorem exists_allStage_restoredPreglue_error {δ : ℝ} (hw : StageWeight G φ P δ)
    (s : Finset E) (input middle output : mixedStageChord G (P.data s) s) :
    ∃ κ > (0 : ℝ),
      ∀ (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle),
      ∃ K > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∃ B : RestoredPreglue G φ P u v R δ,
        ‖B.nativeChart.sectionMap 0‖ ≤ K * Real.exp (-(κ * R)) ∧
        B.nativeChart.SectionRealized (P.data s) input output
          (graphBranes G φ Floer.V2.Label.vertex) (nativeStageBrane s) ∧
        B.nativeChart.map 0 = B.map ∧
        ∀ b t, B.nativeChart.map b (chordStart, t) = output.val t ∧
          B.nativeChart.map b (chordFinish, t) = input.val t := by
  classical
  by_cases hs : s = ∅
  · subst s
    obtain ⟨κ, hκ, hBase⟩ := exists_base_restoredPreglue_error G φ P hw.1
    refine ⟨κ, hκ, fun u v ↦ ?_⟩
    obtain ⟨K, hK, hEstimate⟩ := hBase input middle output u v
    refine ⟨K, hK, ?_⟩
    filter_upwards [hEstimate] with R hR
    obtain ⟨B, hNorm⟩ := hR
    exact ⟨B, hNorm, B.nativeChart_realized hw.1, B.nativeChart_center, B.nativeChart_full_ends⟩
  · obtain ⟨κ, hκ, _, hHeight⟩ := exists_heightStage_restoredPreglue_error G φ P hw
      (heightStage_of_chord G φ P hs middle) input middle output (selectedChart G φ P hs middle)
    refine ⟨κ, hκ, fun u v ↦ ?_⟩
    obtain ⟨K, hK, hEstimate⟩ := hHeight u v
    refine ⟨K, hK, ?_⟩
    filter_upwards [hEstimate] with R hR
    obtain ⟨m, hm, T, C, offset, hOffset, hNorm, _⟩ := hR
    let B : RestoredPreglue G φ P u v R δ :=
      ⟨m, .height hs hm, axes, T, C, offset, hOffset⟩
    exact ⟨B, hNorm, B.nativeChart_realized hw.1, B.nativeChart_center, B.nativeChart_full_ends⟩

end JainFirst.Pairwise.OrdinaryStagePreglue
