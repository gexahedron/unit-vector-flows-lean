module

public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Exterior.Directional

/-!
# Package XD: the exterior models of the retained family and their inverses

* `exteriorModelsExist : ExteriorModelsExist G φ` (package X, `Retained/Interfaces.lean`): for every
  member with its weight, every stage `s ≠ ∅` and every broken pair, completed physical sections of
  `u`, `v` with axes `W.axes` and frames exactly the retained certified transports `W.left`,
  `W.right` of `W = retainedFrames G φ hw u v` (`exists_completedPhysicalSection_with_frame`).
* `exteriorModelInverses : ExteriorModelInverses G φ` (package D): given `AllStripsRegular`, every
  pair of exterior models of the retained family has the directional right inverses at weight zero
  (left at `-δ`, right at `+δ`): onto at `δ` from the retained `selectedSection` through
  `frameConjugacy` and `W.axes = a` (`surjective_exteriorLeft/Right`), directional Fredholmness from
  the end geometry of `StageWeight` with the certified frames (`isFredholm_sectionDirectional`),
  then `exists_stripDirectional_rightInverse` (`exists_sectionDirectional_rightInverse`).

No hypothesis beyond the frozen statements.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageGluing.RightInverse.Retained

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageGluing.Frames (RetainedFrames retainedFrames)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Package X (`ExteriorModelsExist`).** The retained family of every broken pair of every stage
`s ≠ ∅` of every member with its weight has exterior models: completed physical sections of `u`
and `v` with axes `W.axes` and frames exactly `W.left`, `W.right`. -/
theorem exteriorModelsExist {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : ExteriorModelsExist G φ := by
  intro a εL F aL P δ hw s hs input middle output u v
  have hH := heightStage_of_chord G φ P hs middle
  obtain ⟨Cl, hCl⟩ := Exterior.exists_completedPhysicalSection_with_frame G φ P hw hH u
    (retainedFrames G φ hw u v).axes (retainedFrames G φ hw u v).hamiltonian_eq
    (retainedFrames G φ hw u v).left (retainedFrames G φ hw u v).left_certified
  obtain ⟨Cr, hCr⟩ := Exterior.exists_completedPhysicalSection_with_frame G φ P hw hH v
    (retainedFrames G φ hw u v).axes (retainedFrames G φ hw u v).hamiltonian_eq
    (retainedFrames G φ hw u v).right (retainedFrames G φ hw u v).right_certified
  exact ⟨⟨Cl, Cr, hCl, hCr⟩⟩

/-- **Package D (`ExteriorModelInverses`).** Given the regularity of the retained sections, every
pair of exterior models of the retained family has the two directional right inverses at weight
zero: left at directional weight `-δ`, right at `+δ`. -/
theorem exteriorModelInverses {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : ExteriorModelInverses G φ := by
  intro a εL F aL P δ hw hreg s hs input middle output u v Mo
  have hH := heightStage_of_chord G φ P hs middle
  have hδ : |δ| ≤ δ := (abs_of_pos hw.1).le
  have hδ' : |-δ| ≤ δ := by rw [abs_neg]; exact hδ
  have hCertL : ∀ d : Dart E, SphereStripCertifiedTails
      (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G u).straightened
        (retainedFrames G φ hw u v).axes) d) (Mo.left.frame.coords d).matrix := by
    intro d
    rw [Mo.left_frame]
    exact (retainedFrames G φ hw u v).left_certified d
  have hCertR : ∀ d : Dart E, SphereStripCertifiedTails
      (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G v).straightened
        (retainedFrames G φ hw u v).axes) d) (Mo.right.frame.coords d).matrix := by
    intro d
    rw [Mo.right_frame]
    exact (retainedFrames G φ hw u v).right_certified d
  exact ⟨Exterior.exists_sectionDirectional_rightInverse G φ P hw hH u
      (retainedFrames G φ hw u v).axes (retainedFrames G φ hw u v).hamiltonian_eq Mo.left hCertL
      (Exterior.surjective_exteriorLeft G φ P hw hreg hs u v Mo) (-δ) hδ',
    Exterior.exists_sectionDirectional_rightInverse G φ P hw hH v
      (retainedFrames G φ hw u v).axes (retainedFrames G φ hw u v).hamiltonian_eq Mo.right hCertR
      (Exterior.surjective_exteriorRight G φ P hw hreg hs u v Mo) δ hδ⟩

end JainFirst.Unconditional.StageGluing.RightInverse.Retained
