module

public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Exterior.Models
public import JainFirst.Pairwise.OrdinaryStagePreglueBaseBackground
import all JainFirst.Pairwise.OrdinaryStagePreglueBaseBackground
import all JainFirst.Floer.V4.PairExistence.ChordFlowStrip

/-!
# Actual exterior sections for the retained empty-stage frames

The original factor-strip tails produce a bounded true jet background for
every supplied certified transport of an actual base strip. The transport is
not chosen again. Consequently each retained broken-pair frame family has
completed exterior sections at its original weight, with frames literally
`W.left` and `W.right`.

This fills the base-stage geometric construction of the exterior models.
It does not assert surjectivity of their linearizations or a right inverse
for the retained restored preglue.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.NativeBaseStageRetained

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open OrdinaryStagePreglue JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.StageGluing.Frames
open JainFirst.Unconditional.StageGluing.RightInverse.Retained

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance baseRetainedExteriorExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes₀ : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ axes₀ F aL)

/-- Actual base tails give the compact true jet background of any prescribed
certified transport. The original physical strip and transport are unchanged. -/
theorem exists_base_compactJetBackground
    {i o : mixedStageChord G (P.data ∅) ∅} (u : Strip (P.data ∅) i o)
    (a : Dart E → Vec3)
    (hH : (P.data ∅).hamiltonian = (mixedStageRoundData a).hamiltonian)
    (T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened a))
    (hCert : ∀ d : Dart E, SphereStripCertifiedTails
      (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G u).straightened a) d)
      (T.coords d).matrix) :
    ∃ bg : (ℝ × ℝ) →ᵇ RoundGraphSpatialJetFeatures E,
      (∀ z ∈ Floer.closedStrip,
        bg z = mixedStageCompatibleCoreSpatialJetAt G a (MixedStageCompatibleCoreMap.ofStrip G u) T z) ∧
      closure (range bg) ⊆ Prod.fst ⁻¹'
        range (mixedStageCompatibleCoreSpatialFeatures G a (MixedStageCompatibleCoreMap.ofStrip G u) T) := by
  obtain ⟨κ, hκ, hTails⟩ := exists_baseStrip_raw_tails G φ P
  have hStraight : (MixedStageCompatibleCoreMap.ofStrip G u).straightened a =
      chordFlowStraightenedMap
        (sphereProductForm_isSymplectic (Dart E)).isNondegenerate u :=
    MixedStageCompatibleCoreMap.straightened_ofStrip_eq a hH u
  have hEnd : ∀ positive : Bool, ∃ p : Dart E → UnitSphere,
      (∀ t, (MixedStageCompatibleCoreMap.ofStrip G u).straightened a
        (if positive = true then chordFinish else chordStart, t) = p) ∧
      ∀ d : Dart E, ∃ C > (0 : ℝ),
        ∀ᶠ x in (if positive = true then (atTop : Filter ℝ) else atBot),
        ∀ t ∈ Icc (0 : ℝ) 1,
          DifferentiableWithinAt ℝ (fun z : ℝ × ℝ ↦ WithLp.ofLp
            (stripMap ((MixedStageCompatibleCoreMap.ofStrip G u).straightened a) z d : Vec3))
            Floer.closedStrip (x, t) ∧
          ‖WithLp.ofLp (stripMap ((MixedStageCompatibleCoreMap.ofStrip G u).straightened a)
              (x, t) d : Vec3) - WithLp.ofLp (p d : Vec3)‖ +
            ‖fderivWithin ℝ (fun z : ℝ × ℝ ↦ WithLp.ofLp
              (stripMap ((MixedStageCompatibleCoreMap.ofStrip G u).straightened a) z d : Vec3))
              Floer.closedStrip (x, t)‖ ≤ C * Real.exp (-κ * |x|) := by
    intro positive
    rw [hStraight]
    cases positive
    · refine ⟨o.val chordStart, fun t ↦ chordFlowStraightenedMap_atOutput _ u t, fun d ↦ ?_⟩
      exact hTails i o u true d
    · refine ⟨i.val chordStart, fun t ↦ chordFlowStraightenedMap_atInput _ u t, fun d ↦ ?_⟩
      exact hTails i o u false d
  obtain ⟨bg, hCompact, hJet⟩ := exists_jetBackground_of_raw_tails G a
    (MixedStageCompatibleCoreMap.ofStrip G u) T hCert hκ hEnd
  exact ⟨bg, hJet, hCompact⟩

/-- A completed physical section at the original positive weight and in the
exact supplied base transport. No end Fredholm or surjectivity premise occurs. -/
theorem exists_base_completedPhysicalSection_with_frame
    {i o : mixedStageChord G (P.data ∅) ∅} (u : Strip (P.data ∅) i o)
    (a : Dart E → Vec3)
    (hH : (P.data ∅).hamiltonian = (mixedStageRoundData a).hamiltonian)
    {δ : ℝ} (hδ : 0 < δ)
    (T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened a))
    (hCert : ∀ d : Dart E, SphereStripCertifiedTails
      (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G u).straightened a) d)
      (T.coords d).matrix) :
    ∃ C : CompletedPhysicalSection G φ a u δ, C.frame = T := by
  obtain ⟨bg, hJet, hCompact⟩ :=
    exists_base_compactJetBackground G φ P u a hH T hCert
  obtain ⟨S, U, hU, hG, hF, hBg, hTube, hMap, hEnds, hReal, hFD⟩ :=
    exists_mixedStageCompatibleCore_spatialSectionChart_of_jetBackground G φ a u T hH δ hδ bg
      hJet hCompact
  exact ⟨⟨T, bg, hJet, S, U, hU, hG, hF, hBg, hTube, hMap, hEnds, hReal, hFD⟩, rfl⟩

/-- Every actual retained empty-stage family has exterior models in exactly
its two prescribed frames, at its unchanged original `StageWeight`. -/
theorem nonempty_baseExteriorModels
    {δ : ℝ} (hw : StageWeight G φ P δ)
    {input middle output : mixedStageChord G (P.data ∅) ∅}
    {u : Strip (P.data ∅) middle output} {v : Strip (P.data ∅) input middle}
    (W : RetainedFrames G φ hw u v) : Nonempty (ExteriorModels W) := by
  obtain ⟨Cl, hCl⟩ := exists_base_completedPhysicalSection_with_frame G φ P u W.axes
    W.hamiltonian_eq hw.1 W.left W.left_certified
  obtain ⟨Cr, hCr⟩ := exists_base_completedPhysicalSection_with_frame G φ P v W.axes
    W.hamiltonian_eq hw.1 W.right W.right_certified
  exact ⟨⟨Cl, Cr, hCl, hCr⟩⟩

end JainFirst.Pairwise.NativeBaseStageRetained
