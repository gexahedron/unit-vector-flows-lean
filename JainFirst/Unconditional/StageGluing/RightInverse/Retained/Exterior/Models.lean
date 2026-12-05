module

public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Exterior.Geometry

/-!
# Package XD, part 2 (X): completed sections with a prescribed certified frame

* `exists_compactJetBackground`: for a strip of a height stage, axes with the stage Hamiltonian and
  **any** certified rotation transport `T` of its straightened core, a bounded true jet background
  with range in the compact feature image (`exists_mixedStageCompatibleCoreSpatialJetBackground_of_chart_tails`,
  end charts and decay from `exists_stageEnd_geometry`).
* `exists_completedPhysicalSection_with_frame`: a completed physical section of the strip at the
  weight `δ` whose frame is exactly `T`
  (`exists_mixedStageCompatibleCore_spatialSectionChart_of_jetBackground`).

This is the construction of `exists_mixedStageCompatibleCore_uniform_fredholm_spatialSectionCharts`
(`MixedStageCompatibleCoreFredholm.lean`), run with the given transport instead of a chosen one and
with the end charts of `StageWeight`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageGluing.RightInverse.Retained.Exterior

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- A bounded true jet background, with range in the compact feature image, for **any** certified
transport of the straightened core of a strip of a height stage. -/
theorem exists_compactJetBackground {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ) {s : Finset E}
    (hs : HeightStage G s) {i o : mixedStageChord G (P.data s) s} (u : Strip (P.data s) i o)
    (b : Dart E → Vec3) (hH : (P.data s).hamiltonian = (mixedStageRoundData b).hamiltonian)
    (T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened b))
    (hCert : ∀ d : Dart E, SphereStripCertifiedTails
      (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G u).straightened b) d)
      (T.coords d).matrix) :
    ∃ bg : (ℝ × ℝ) →ᵇ RoundGraphSpatialJetFeatures E,
      (∀ z ∈ Floer.closedStrip,
        bg z = mixedStageCompatibleCoreSpatialJetAt G b (MixedStageCompatibleCoreMap.ofStrip G u) T z) ∧
      closure (range bg) ⊆ Prod.fst ⁻¹'
        range (mixedStageCompatibleCoreSpatialFeatures G b (MixedStageCompatibleCoreMap.ofStrip G u) T) := by
  have hEnd (positive : Bool) : ∃ (x : Dart E → UnitSphere)
      (ψ : PartialDiffeomorph (sphereProductModel (Dart E))
        𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) (Dart E → UnitSphere)
        (Dart E → EuclideanSpace ℝ (Fin 2)) ∞),
      (∀ t, (MixedStageCompatibleCoreMap.ofStrip G u).straightened b
        (ite (positive = true) chordFinish chordStart, t) = x) ∧ x ∈ ψ.source ∧ ψ x = 0 ∧
      ∃ C > (0 : ℝ), ∀ᶠ y in ite (positive = true) (atTop : Filter ℝ) atBot, ∀ t ∈ Icc (0 : ℝ) 1,
        stripMap ((MixedStageCompatibleCoreMap.ofStrip G u).straightened b) (y, t) ∈ ψ.source ∧
        ‖ψ (stripMap ((MixedStageCompatibleCoreMap.ofStrip G u).straightened b) (y, t))‖ +
          ‖fderivWithin ℝ (ψ ∘ stripMap ((MixedStageCompatibleCoreMap.ofStrip G u).straightened b))
            Floer.closedStrip (y, t)‖ ≤ C * Real.exp (-δ * |y|) := by
    obtain ⟨ψ, -, hend, hψ, h0, -, -, -, -, C, hC, hdec⟩ :=
      exists_stageEnd_geometry G φ P hw hs u b hH positive
    exact ⟨_, ψ, hend, hψ, h0, C, hC, hdec⟩
  obtain ⟨bg, -, hCompact, hJet⟩ := exists_mixedStageCompatibleCoreSpatialJetBackground_of_chart_tails
    G b (MixedStageCompatibleCoreMap.ofStrip G u) T (subset_univ _) hCert hw.1 hEnd
  exact ⟨bg, hJet, hCompact⟩

/-- **X.** A completed physical section of a strip of a height stage, at the weight `δ` and for
axes with the stage Hamiltonian, whose frame is exactly a prescribed certified transport `T`. -/
theorem exists_completedPhysicalSection_with_frame {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ) {s : Finset E}
    (hs : HeightStage G s) {i o : mixedStageChord G (P.data s) s} (u : Strip (P.data s) i o)
    (b : Dart E → Vec3) (hH : (P.data s).hamiltonian = (mixedStageRoundData b).hamiltonian)
    (T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened b))
    (hCert : ∀ d : Dart E, SphereStripCertifiedTails
      (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G u).straightened b) d)
      (T.coords d).matrix) :
    ∃ C : CompletedPhysicalSection G φ b u δ, C.frame = T := by
  obtain ⟨bg, hJet, hCompact⟩ := exists_compactJetBackground G φ P hw hs u b hH T hCert
  obtain ⟨S, U, hU, hG, hF, hBg, hTube, hMap, hEnds, hReal, hFD⟩ :=
    exists_mixedStageCompatibleCore_spatialSectionChart_of_jetBackground G φ b u T hH δ hw.1 bg
      hJet hCompact
  exact ⟨⟨T, bg, hJet, S, U, hU, hG, hF, hBg, hTube, hMap, hEnds, hReal, hFD⟩, rfl⟩

end JainFirst.Unconditional.StageGluing.RightInverse.Retained.Exterior
