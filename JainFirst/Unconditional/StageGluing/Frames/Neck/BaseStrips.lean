module

public import JainFirst.Unconditional.StageGluing.Frames.Interfaces
public import JainFirst.Pairwise.OrdinaryStagePreglueBaseBackground
import all JainFirst.Pairwise.OrdinaryStagePreglueBaseBackground
import all JainFirst.Floer.V4.PairExistence.ChordFlowStrip

/-!
# N0a at the base stage: certified frames of the fixed strips

Package N0a of `strip-gluing--stage-uniform-frames`, fixed-strip part, at the protected base stage
`s = ∅`.

For a strip `w` of the base stage and axes `a` with the base Hamiltonian, the straightened core of
`w` is the straightened strip of the actual flow (`MixedStageCompatibleCoreMap.straightened_ofStrip_eq`).
Its raw coordinates have the exponential first-jet tails of the original local factor strips
(`exists_baseStrip_raw_tails`, private in `OrdinaryStagePreglueBaseBackground`, the input of
`exists_basePreglueCoefficientSection`). A certified transport of the core
(`exists_stripProductTransport_certified`) and these raw tails give a bounded background equal to
the true jet on the closed strip (`exists_jetBackground_of_raw_tails`). The jet bound is the norm
of that background. No weight and no neck parameter occur.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Frames.BaseNeck

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

/-- **N0a, fixed strips, one strip of the base stage.** A certified rotation transport of the
straightened core of `w` whose true jet is bounded on the closed strip. -/
theorem fixedStripFrame_of_base {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)
    (i o : mixedStageChord G (P.data ∅) ∅) (w : Strip (P.data ∅) i o)
    (a : Dart E → Vec3) (hH : (P.data ∅).hamiltonian = (mixedStageRoundData a).hamiltonian) :
    ∃ (T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a))
      (Λ : ℝ),
      (∀ d : Dart E, SphereStripCertifiedTails
        (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a) d)
        (T.coords d).matrix) ∧
      StripFrameJetBound G w a T Λ := by
  classical
  obtain ⟨T, hCert⟩ := exists_stripProductTransport_certified
    ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a)
    ((MixedStageCompatibleCoreMap.ofStrip G w).straightened_smooth a)
  obtain ⟨κ, hκ, hTails⟩ := exists_baseStrip_raw_tails G φ P
  have hStraight : (MixedStageCompatibleCoreMap.ofStrip G w).straightened a =
      chordFlowStraightenedMap
        (SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))) w :=
    MixedStageCompatibleCoreMap.straightened_ofStrip_eq a hH w
  have hEnd : ∀ positive : Bool, ∃ p : Dart E → UnitSphere,
      (∀ t, (MixedStageCompatibleCoreMap.ofStrip G w).straightened a
        (if positive = true then chordFinish else chordStart, t) = p) ∧
      ∀ d : Dart E, ∃ C > (0 : ℝ),
        ∀ᶠ x in (if positive = true then (atTop : Filter ℝ) else atBot),
        ∀ t ∈ Icc (0 : ℝ) 1,
          DifferentiableWithinAt ℝ (fun z : ℝ × ℝ ↦ WithLp.ofLp
            (stripMap ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a) z d : Vec3))
            Floer.closedStrip (x, t) ∧
          ‖WithLp.ofLp (stripMap ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a)
              (x, t) d : Vec3) - WithLp.ofLp (p d : Vec3)‖ +
            ‖fderivWithin ℝ (fun z : ℝ × ℝ ↦ WithLp.ofLp
              (stripMap ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a) z d : Vec3))
              Floer.closedStrip (x, t)‖ ≤ C * Real.exp (-κ * |x|) := by
    intro positive
    rw [hStraight]
    cases positive
    · refine ⟨o.val chordStart, fun t ↦ chordFlowStraightenedMap_atOutput _ w t, fun d ↦ ?_⟩
      exact hTails i o w true d
    · refine ⟨i.val chordStart, fun t ↦ chordFlowStraightenedMap_atInput _ w t, fun d ↦ ?_⟩
      exact hTails i o w false d
  obtain ⟨b, -, hJet⟩ := exists_jetBackground_of_raw_tails G a
    (MixedStageCompatibleCoreMap.ofStrip G w) T hCert hκ hEnd
  refine ⟨T, ‖b‖, hCert, fun z hz ↦ ?_⟩
  rw [← hJet z hz]
  exact b.norm_coe_le_norm z

end JainFirst.Unconditional.StageGluing.Frames.BaseNeck
