module

public import JainFirst.Pairwise.NativeRestoredStageErrorTransfer
public import JainFirst.Unconditional.StageGluing.Frames.Neck.BaseChart
public import JainFirst.Floer.CompactStripShift
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.Pairwise.OrdinaryStagePreglueBase

/-!
# The original restored error on every stage, including the base

The base construction retains its local middle-chord charts before the
neck length. Consequently its full assembled compactified map is unique,
just as at a proper stage. The original residual estimate therefore holds
on every restored presentation, in particular on the single retained
uniformly framed family. No new frame, tube, weight or error norm is chosen.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.OrdinaryStagePreglue

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance baseStagePreglueErrorExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)

/-- All certificates of the original base construction have the same
full compactified map. Agreement follows from the literal local formulas,
and continuity also identifies the two ends of the compactification. -/
theorem BasePregluePacket.map_unique
    {input middle output : mixedStageChord G (P.data ∅) ∅}
    {u : Strip (P.data ∅) middle output} {v : Strip (P.data ∅) input middle} {R : ℝ}
    (B C : BasePregluePacket G φ P u v R) : B.map = C.map := by
  apply compactStripMap_ext
  intro s t
  have h := (B.map_formula G φ P (show (s,t.val) ∈ Floer.closedStrip from t.property)).trans
    (C.map_formula G φ P (show (s,t.val) ∈ Floer.closedStrip from t.property)).symm
  simpa only [stripMap, projIcc_of_mem zero_le_one t.property] using h

namespace RestoredPreglue

variable {G φ P} {s : Finset E}
  {input middle output : mixedStageChord G (P.data s) s}
  {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle} {R δ : ℝ}

/-- The restored analytic presentation does not change the original
physical preglue at any stage, including the protected vertex product. -/
theorem map_eq_allStage (B C : RestoredPreglue G φ P u v R δ) : B.map = C.map := by
  by_cases hs : s = ∅
  · subst s
    obtain ⟨B₀,hB⟩ :=
      JainFirst.Unconditional.StageGluing.Frames.BaseNeck.exists_basePacket_of_construction
        G φ P B.construction
    obtain ⟨C₀,hC⟩ :=
      JainFirst.Unconditional.StageGluing.Frames.BaseNeck.exists_basePacket_of_construction
        G φ P C.construction
    exact hB.symm.trans ((B₀.map_unique G φ P C₀).trans hC)
  · exact B.map_eq_of_nonempty C hs

/-- The isometric centre frames give exactly the same residual norm on
every restored presentation, including at the base stage. -/
theorem centre_norm_eq_allStage (B C : RestoredPreglue G φ P u v R δ) :
    ‖B.nativeChart.sectionMap 0‖ = ‖C.nativeChart.sectionMap 0‖ :=
  B.centre_norm_eq_of_map_eq C (B.map_eq_allStage C)

end RestoredPreglue

/-- The original exponential error estimate holds on every restored
section of every stage. Its rate precedes the component strips, and its
amplitude precedes the neck, frame, tube and restored-section choices. -/
theorem restoredErrorForEvery_allStage {δ : ℝ} (hw : StageWeight G φ P δ)
    (s : Finset E) (input middle output : mixedStageChord G (P.data s) s) :
    ∃ rate > (0 : ℝ),
      ∀ (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle),
        ∃ amplitude > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
          ∀ B : RestoredPreglue G φ P u v R δ,
            ‖B.nativeChart.sectionMap 0‖ ≤ amplitude * Real.exp (-(rate * R)) := by
  obtain ⟨rate,hRate,hError⟩ :=
    exists_allStage_restoredPreglue_error G φ P hw s input middle output
  refine ⟨rate,hRate,?_⟩
  intro u v
  obtain ⟨amplitude,hAmplitude,hEventually⟩ := hError u v
  refine ⟨amplitude,hAmplitude,?_⟩
  filter_upwards [hEventually] with R hR B
  obtain ⟨C,hBound,_,_,_⟩ := hR
  rw [B.centre_norm_eq_allStage C]
  exact hBound

end JainFirst.Pairwise.OrdinaryStagePreglue
