module

public import JainFirst.Unconditional.SelectedSection.Interfaces
public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Exterior.Geometry
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialSection
public import JainFirst.Floer.V4.PairExistence.SphereStripCertifiedTransport

/-!
# A certified auxiliary ordinary section at the unchanged selected weight

UNCOMPILED RESEARCH CANDIDATE.

The old selectedSection choice has already forgotten its frame-tail
certificate. This theorem constructs a separate auxiliary section whose
certified transport is retained at construction. The original selected
chart is not replaced or retroactively strengthened. A subsequent genuine
unweighted directional frame comparison must transfer the auxiliary
Fredholm result back to that original chart.

The construction uses the original StageWeight, actual strip, height
Hamiltonian and endpoint geometry. It chooses neither a smaller weight
nor a new ordinary datum. No Fredholm or inverse statement is added as a
premise.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.StageGluing.RightInverse.Retained.Exterior

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Produce a certified reference section from the original endpoint
geometry at the same weight. This is an auxiliary witness, with its
certificate retained before any existential weakening. -/
theorem exists_certifiedOrdinary_referenceSection
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {stage : Finset E} (hs : HeightStage G stage)
    {i o : mixedStageChord G (P.data stage) stage} (u : Strip (P.data stage) i o)
    (axes : Dart E → Vec3)
    (hH : (P.data stage).hamiltonian = (mixedStageRoundData axes).hamiltonian) :
    ∃ C : CompletedPhysicalSection G φ axes u δ,
      ∀ d : Dart E, SphereStripCertifiedTails
        (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G u).straightened axes) d)
        (C.frame.coords d).matrix := by
  let m := MixedStageCompatibleCoreMap.ofStrip G u
  let w := m.straightened axes
  obtain ⟨T, hCert⟩ := exists_stripProductTransport_certified w (m.straightened_smooth axes)
  have hEnd (positive : Bool) :
      ∃ (p : Dart E → UnitSphere)
        (ψ : PartialDiffeomorph (sphereProductModel (Dart E))
          𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) (Dart E → UnitSphere)
          (Dart E → EuclideanSpace ℝ (Fin 2)) ∞),
        (∀ t, w (if positive then chordFinish else chordStart, t) = p) ∧
        p ∈ ψ.source ∧ ψ p = 0 ∧
        ∃ B > (0 : ℝ), ∀ᶠ s in (if positive then (atTop : Filter ℝ) else atBot),
          ∀ t ∈ Icc (0 : ℝ) 1, stripMap w (s, t) ∈ ψ.source ∧
            ‖ψ (stripMap w (s, t))‖ +
              ‖fderivWithin ℝ (ψ ∘ stripMap w) Floer.closedStrip (s, t)‖ ≤
                B * Real.exp (-δ * |s|) := by
    obtain ⟨ψ, _, ha, hψ, hz, _, _, _, _, B, hB, hBound⟩ :=
      exists_stageEnd_geometry G φ P hw hs u axes hH positive
    exact ⟨_, ψ, ha, hψ, hz, B, hB, hBound⟩
  obtain ⟨background, _, hCompact, hJet⟩ :=
    exists_mixedStageCompatibleCoreSpatialJetBackground_of_chart_tails
      G axes m T (subset_univ _) hCert hw.1 hEnd
  obtain ⟨S, U, hU, hG, hF, hBg, hTube, hMap, hEnds, hReal, hFD⟩ :=
    exists_mixedStageCompatibleCore_spatialSectionChart_of_jetBackground
      G φ axes u T hH δ hw.1 background hJet hCompact
  let C : CompletedPhysicalSection G φ axes u δ :=
    ⟨T, background, hJet, S, U, hU, hG, hF, hBg, hTube, hMap, hEnds, hReal, hFD⟩
  exact ⟨C, hCert⟩

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
