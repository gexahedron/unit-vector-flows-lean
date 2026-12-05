module

public import JainFirst.Unconditional.StageGluing.Frames.Interfaces
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialFeatureTail
import all JainFirst.Floer.V4.PairExistence.ChordFlowStrip
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting

/-!
# N0a at height stages: certified frames of the fixed strips

Package N0a of `strip-gluing--stage-uniform-frames`, fixed-strip part, at a height stage `s ≠ ∅`.

For a strip `w` of a height stage of a member with its weight `δ` and axes `a` with the stage
Hamiltonian, the straightened core of `w` is the straightened strip of the actual flow
(`MixedStageCompatibleCoreMap.straightened_ofStrip_eq`). Its two ends have the centred chart
tails of `StageWeight` (third clause of `HeightChordAdmissible`, at the rate
`κ = (δ + min γᵢ γₒ) / 2` with `δ < κ < γ`, shift `0`); a certified transport of the core
(`exists_stripProductTransport_certified`) and these tails give a bounded background equal to the
true jet on the closed strip (`exists_mixedStageCompatibleCoreSpatialJetBackground_of_chart_tails`).
The jet bound is the norm of that background. This is the construction of
`exists_preglueCoefficientSection` applied to the fixed strip instead of the preglue.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Frames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

/-- **N0a, fixed strips, one strip of a height stage.** A certified rotation transport of the
straightened core of `w` whose true jet is bounded on the closed strip. -/
theorem fixedStripFrame_of_height {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅)
    (i o : mixedStageChord G (P.data s) s) (w : Strip (P.data s) i o)
    (a : Dart E → Vec3) (hH : (P.data s).hamiltonian = (mixedStageRoundData a).hamiltonian) :
    ∃ (T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a))
      (Λ : ℝ),
      (∀ d : Dart E, SphereStripCertifiedTails
        (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a) d)
        (T.coords d).matrix) ∧
      StripFrameJetBound G w a T Λ := by
  classical
  have hsH : HeightStage G s := heightStage_of_chord G φ P hs i
  obtain ⟨T, hCert⟩ := exists_stripProductTransport_certified
    ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a)
    ((MixedStageCompatibleCoreMap.ofStrip G w).straightened_smooth a)
  obtain ⟨⟨hi, ho⟩, _⟩ := hw.2.1 s hsH i o
  obtain ⟨γi, hγi, hI⟩ := hi.2.2
  obtain ⟨γo, hγo, hO⟩ := ho.2.2
  let κ := (δ + min γi γo) / 2
  have hδκ : δ < κ := by
    dsimp only [κ]
    linarith [lt_min hγi hγo]
  have hκ : 0 < κ := hw.1.trans hδκ
  have hκmin : κ < min γi γo := by
    dsimp only [κ]
    linarith [lt_min hγi hγo]
  have hBand : (Set.prod (univ : Set ℝ) (Icc (0 : ℝ) 1)) = Floer.closedStrip := by
    ext z
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩
  have hStraight : (MixedStageCompatibleCoreMap.ofStrip G w).straightened a =
      chordFlowStraightenedMap
        (SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))) w :=
    MixedStageCompatibleCoreMap.straightened_ofStrip_eq a hH w
  have hMap : (chordFlowStraightenedStrip (sphereProductForm_isSymplectic (Dart E)) w).map =
      chordFlowStraightenedMap
        (SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))) w :=
    rfl
  have hEnd : ∀ positive : Bool, ∃ (p : Dart E → UnitSphere)
      (ψ : PartialDiffeomorph (sphereProductModel (Dart E))
        𝓘(ℝ, BoundaryCoordinates (Module.finrank ℝ (V → Fin 3 → ℝ))) (Dart E → UnitSphere)
        (BoundaryCoordinates (Module.finrank ℝ (V → Fin 3 → ℝ))) ∞),
      (∀ t, (MixedStageCompatibleCoreMap.ofStrip G w).straightened a
        (if positive = true then chordFinish else chordStart, t) = p) ∧
      p ∈ ψ.source ∧ ψ p = 0 ∧
      ∃ C > (0 : ℝ), ∀ᶠ x in (if positive = true then (atTop : Filter ℝ) else atBot),
        ∀ t ∈ Icc (0 : ℝ) 1,
          stripMap ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a) (x, t) ∈ ψ.source ∧
          ‖ψ (stripMap ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a) (x, t))‖ +
            ‖fderivWithin ℝ (ψ ∘ stripMap ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a))
              Floer.closedStrip (x, t)‖ ≤ C * Real.exp (-κ * |x|) := by
    intro positive
    rw [hStraight]
    cases positive
    · obtain ⟨ψ, hp, hp0, hTail⟩ := hO true
      obtain ⟨C, hC, hTail⟩ := hTail i w κ hκ (hκmin.trans_le (min_le_right _ _))
      rw [hMap, hBand] at hTail
      refine ⟨o.val chordStart, ψ, fun t ↦ ?_, hp, hp0, C, hC, ?_⟩
      · exact chordFlowStraightenedMap_atOutput _ w t
      · filter_upwards [hTail] with x hx
        exact hx
    · obtain ⟨ψ, hp, hp0, hTail⟩ := hI false
      obtain ⟨C, hC, hTail⟩ := hTail o w κ hκ (hκmin.trans_le (min_le_left _ _))
      rw [hMap, hBand] at hTail
      refine ⟨i.val chordStart, ψ, fun t ↦ ?_, hp, hp0, C, hC, ?_⟩
      · exact chordFlowStraightenedMap_atInput _ w t
      · filter_upwards [hTail] with x hx
        exact hx
  obtain ⟨b, -, -, hJet⟩ := exists_mixedStageCompatibleCoreSpatialJetBackground_of_chart_tails G a
    (MixedStageCompatibleCoreMap.ofStrip G w) T (U := univ) (subset_univ _) hCert hκ hEnd
  refine ⟨T, ‖b‖, hCert, fun z hz ↦ ?_⟩
  rw [← hJet z hz]
  exact b.norm_coe_le_norm z

end JainFirst.Unconditional.StageGluing.Frames
