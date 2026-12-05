module

public import JainFirst.Pairwise.NativeSelectedStageDiscConservation

/-!
# Complete first-disc controls from the original index-two selection

This consumes the ordinary-stage selected index-two sequence and its actual
concentrating profile family. It constructs every critical-disc control on
the same retained selection, with no supplied bubble, stationary body, node,
neck estimate, integral class splitting, or coefficient identity.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedStageFirstDisc

open Floer Floer.V4 StripCompactness NativeInterface.V2 GraphCoefficients
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.OrderedLevels
  JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.SelectedSection
  JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local instance discConservationExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The proper-stage index-two concentration theorem supplies the actual
minimal disc, complete retained body, marked node, rectangular neck and
integral native class/exponent/coefficient conservation, all on the same
original perturbation and selected principal. -/
theorem ordinaryStage_indexTwo_selected_disc_conservation
    {K : Type} [Field K] (f : E → Kˣ)
    {axes : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (hRegular : RetainedRegular G φ P hw)
    {stage : Finset E} (hs : stage ≠ ∅)
    {input output : mixedStageChord G (P.data stage) stage}
    (u : ℕ → Strip (P.data stage) input output)
    (hk : ∀ n, (fderiv ℝ (selectedSection G φ P hw hs (u n)).chart.sectionMap 0).index = 2)
    {N : ℕ} {σ : ℕ → ℕ} {c : Fin (N + 1) → ℕ → ℝ} {χ : ℝ} (hχ : 0 < χ)
    (p : ∀ i, ActualStageSelectedProfile G (u ∘ σ) (c i) χ)
    (hLevels : NativeSelectedProfilesAlong G χ u σ c p)
    (hConcentration : ∃ i, (p i).concentration.Nonempty) :
    ∃ C : CriticalBoundaryProfile G u,
      C.subsequence = σ ∧ C.shift = c 0 ∧ C.profile.strip.map = (p 0).strip.map ∧
      ∃ (upper : Bool)
        (w : PhysicalFirstBubbleWitness C.shiftedSource (sphereProductInclusion (Dart E))
          upper C.point (2 * Real.pi)),
        C.point.im = (if upper then 1 else 0) ∧
        ∃ d : HolomorphicDisc (sphereProductModel (Dart E))
            (if upper then edgeStage stage else G.vertexConstraint)
            ((P.data stage).complexStructure.freezeSmooth (if upper then 1 else 0)),
          w.component = Sum.inr d ∧ d.val.Nonconstant ∧
          d.val.area (sphereProductForm (Dart E)) = 2 * Real.pi ∧
          nativeSelectedStageBoundaryMaslov G φ stage upper
            (firstDiscClass G (datum := P.data stage) stage upper d) = 2 ∧
          C.principalStrip.map (stripParameter C.point.re, chordParameter C.point.im) = d.val 1 ∧
          C.PhysicalDiscNeckControl w d ∧
          (∀ ρ > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ n in atTop,
            ∀ z : ChordInterval × ChordInterval,
              ρ ≤ dist z (stripParameter C.point.re, chordParameter C.point.im) →
                dist ((C.shiftedSource (w.sub n)).map z) (C.principalStrip.map z) < η) ∧
          ∀ᶠ n in atTop,
            (u (C.subsequence (w.sub n))).polygonClass =
              stageBoundaryDiscClass G stage upper d.val.relClass ∧
            stageStripExponent G φ (u (C.subsequence (w.sub n))) =
              stageExponent G φ stage (stageBoundaryDiscClass G stage upper d.val.relClass) ∧
            stageStripWeight G φ f (u (C.subsequence (w.sub n))) =
              stripWeight f (stageExponent G φ stage
                (stageBoundaryDiscClass G stage upper d.val.relClass)) := by
  obtain ⟨C, hσ, hc, hp⟩ := criticalBoundaryProfile_of_selected G φ P hw hRegular hs
    u hk hχ p hLevels hConcentration
  obtain ⟨upper, w, hPoint, d, hd, hNonconstant, hArea, hMaslov⟩ := C.exists_physicalFirstDisc φ
  refine ⟨C, hσ, hc, hp, upper, w, hPoint, d, hd, hNonconstant, hArea, hMaslov, ?_⟩
  exact C.physicalFirstDisc_full_conservation G φ P f w d hd

end JainFirst.Pairwise.NativeSelectedStageFirstDisc
