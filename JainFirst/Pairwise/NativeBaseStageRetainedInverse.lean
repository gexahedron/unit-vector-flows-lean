module

public import JainFirst.Pairwise.NativeBaseStageRetainedExteriorInverse
public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Assembly
public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.Main

/-!
# The original retained base splice inverse from its exterior derivatives

For the actual retained exterior models, all three physical comparison
maps, both directional inverses, and the normalized neck model and inverse
are constructed at the original selected weight. The remaining analytic
hypothesis is precisely surjectivity of the two supplied completed exterior
derivatives. No inverse, comparison or change of weight is supplied as a
premise; the original retained frame family is preserved.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeBaseStageRetained

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis
open OrdinaryStagePreglue JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.StageGluing.Frames
open JainFirst.Unconditional.StageGluing.RightInverse
open JainFirst.Unconditional.StageGluing.RightInverse.Retained
open JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance baseRetainedInverseExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The literal original base splice operator has a uniformly bounded
right inverse once its exact exterior derivatives are onto. The neck
model, patch comparisons and directional inverses are constructed in
the same retained frames. -/
theorem exists_baseRetainedRightInverse_of_exteriorOnto
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε cap δ : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) (hw : StageWeight G φ P δ)
    (hcap : BaseModelWeightCap G φ ε cap) (hd : δ < cap)
    {input middle output : mixedStageChord G (P.data ∅) ∅}
    {u : Strip (P.data ∅) middle output} {v : Strip (P.data ∅) input middle}
    (W : RetainedFrames G φ hw u v) (Mo : ExteriorModels W)
    (hl : Surjective Mo.left.linearization) (hr : Surjective Mo.right.linearization) :
    ∃ M > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ hR : W.frames.start ≤ R,
      HasRightInverseLE (W.restored R hR) M := by
  classical
  have hCertL : ∀ d : Dart E, SphereStripCertifiedTails
      (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G u).straightened W.axes) d)
      (Mo.left.frame.coords d).matrix := by
    intro d
    rw [Mo.left_frame]
    exact W.left_certified d
  have hCertR : ∀ d : Dart E, SphereStripCertifiedTails
      (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G v).straightened W.axes) d)
      (Mo.right.frame.coords d).matrix := by
    intro d
    rw [Mo.right_frame]
    exact W.right_certified d
  obtain ⟨N, hN⟩ := exists_baseNeck_rightInverse G φ hcap hw.1 hd F aL axes P middle
  have hIl := exists_baseSectionDirectional_rightInverse G φ P hcap hd u W.axes
    W.hamiltonian_eq Mo.left hCertL hl (-δ) (by rw [abs_neg, abs_of_pos hw.1])
  have hIr := exists_baseSectionDirectional_rightInverse G φ P hcap hd v W.axes
    W.hamiltonian_eq Mo.right hCertR hr δ (by rw [abs_of_pos hw.1])
  obtain ⟨Cl⟩ := nonempty_leftPatchComparison W Mo
  obtain ⟨Cr⟩ := nonempty_rightPatchComparison W Mo
  obtain ⟨Cm⟩ := nonempty_baseMiddlePatchComparison G φ P hw input middle output u v W N
  let X : Fin 3 → Bool → ℝ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)) :=
    ![Mo.left.planes, N.model.planes, Mo.right.planes]
  let A : Fin 3 → Lp ((Dart E → EuclideanSpace ℝ (Fin 2)) ×
      (Dart E → EuclideanSpace ℝ (Fin 2)) × (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      (Dart E → EuclideanSpace ℝ (Fin 2))) ∞ (volume.restrict Floer.openStrip) :=
    ![Mo.leftSymbol, N.symbol δ, Mo.rightSymbol]
  have hI : ∀ i, ∃ I : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ]
      StripW1p 0 (X i) 4,
      (stripJetOperator 0 (X i) 4 (A i)).comp I = ContinuousLinearMap.id ℝ _ := by
    intro i
    fin_cases i
    · exact hIl
    · exact hN
    · exact hIr
  exact exists_retainedRightInverse_of_patches W X A hI (PatchComparison.triple X A Cl Cm Cr)

end JainFirst.Pairwise.NativeBaseStageRetained
