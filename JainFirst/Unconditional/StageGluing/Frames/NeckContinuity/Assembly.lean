module

public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.Packages
public import JainFirst.Unconditional.StageGluing.Frames.Neck.Main
public import JainFirst.Unconditional.StageGluing.Frames.Sections.Retained

/-!
# Neck continuity of the retained frames: assembly (N6)

`existsNeckContinuousRetainedFrames_of_packages`: the package statements N2
(`ExistsSplicedFormulaFamily`), N3 (`OriginalConstructionContinuous`), N4
(`SplicedMatricesContinuous`) and N5 (`SplicedJetsContinuous`) give the frozen existence statement
`ExistsNeckContinuousRetainedFrames G φ`. The shared lemmas N3a and N5a are inputs of N3 and N5 and
do not occur here; N1 (`OriginalConstructionUnique`, proved in `Unique.lean`) is used by no package.

The construction of the retained record is done here, with proved inputs only:

* axes with the stage Hamiltonian (`exists_stageAxes`);
* certified transports of the two fixed strips with bounded true jets (`fixedStripFrames`);
* neck control of the literal preglue (`uniformPreglueNeckControl`);
* the spliced family of N2, started above the thresholds of N3 and N5;
* the restored preglues of that family (`PreglueFrameFamily.exists_retained` with
  `Sections.retainedFramedCoefficientSections`), exactly as in `nonempty_retainedFrames_of_packages`
  (`Frames/Retained.lean`).

Its five clauses are then the conclusions of N3 (`map`), N4 (`matrix`, `leftAlign`, `rightAlign`) and
N5 (`jet`). This module does not import `Frames.Main`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric MeasureTheory Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Frames.NeckContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.Frames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

/-- **N6.** The packages N2–N5 give a neck-continuous retained family for every broken pair of every
stage of every member with its weight. The retained record is built from the spliced family of N2 and
its restored preglues; its axes, fixed transports and family are those of the construction. -/
theorem existsNeckContinuousRetainedFrames_of_packages {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (hN2 : ExistsSplicedFormulaFamily G φ) (hN3 : OriginalConstructionContinuous G φ)
    (hN4 : SplicedMatricesContinuous G φ) (hN5 : SplicedJetsContinuous G φ) :
    ExistsNeckContinuousRetainedFrames G φ := by
  intro axes₀ ε F aL P δ hw s input middle output u v
  obtain ⟨a, hH⟩ := exists_stageAxes G φ P s middle
  obtain ⟨Tu, Λu, hCu, hTu⟩ := fixedStripFrames G φ P hw s middle output u a hH
  obtain ⟨Tv, Λv, hCv, hTv⟩ := fixedStripFrames G φ P hw s input middle v a hH
  have hNeck := uniformPreglueNeckControl G φ P hw s input middle output u v a hH
  obtain ⟨N₃, hMapRay⟩ := hN3 P s input middle output u v
  obtain ⟨N₅, hJetRay⟩ := hN5 P hw hH hCu hCv
  obtain ⟨W, hStart, hF⟩ :=
    hN2 P s input middle output u v a hH hNeck Tu Tv Λu Λv hTu hTv (max N₃ N₅)
  have hMap : Continuous fun R : Ici W.start ↦ W.map R.val :=
    hMapRay W.start ((le_max_left _ _).trans hStart) W.map W.construction
  obtain ⟨hMat, hLeft, hRight⟩ := hN4 hH W hF hMap
  obtain ⟨r₀, hr₀, hB⟩ := W.exists_retained hw hH (Sections.retainedFramedCoefficientSections G φ)
  choose B hBMap hBTransport hBFramed using hB
  exact ⟨⟨a, hH, Tu, Tv, hCu, hCv, W, r₀, hr₀, B, hBMap, hBTransport, hBFramed⟩,
    ⟨hMap, hMat, hLeft, hRight, hJetRay W ((le_max_right _ _).trans hStart) hF⟩⟩

end JainFirst.Unconditional.StageGluing.Frames.NeckContinuity
