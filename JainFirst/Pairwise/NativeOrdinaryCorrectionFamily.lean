module

public import JainFirst.Pairwise.NativeRestoredStageCorrectionFinite
public import JainFirst.Pairwise.NativeSelectedStageCompactnessFiniteness
public import JainFirst.Unconditional.StageRegularity.Stationary.Main

/-!
# One correction family on every original proper-stage broken pair

The original retained regular member already has finite complete isolated
fibres. Combining that theorem with the existing retained Newton construction
removes the extra finite-fibre premise from the construction of the common
correction family. The construction keeps the member, original weight, full
chord paths, quotient representatives and retained frames unchanged.

The resulting single family is chosen before any coefficient field or edge
units. Its positive rate, radius, numerical bounds and threshold work on the
whole original proper-stage broken carrier. No base-stage inverse, smooth
neck dependence, quotient collar or boundary coverage is asserted.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeRestoredStage

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageRegularity NativeSelectedStageCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
  (hw : StageWeight G φ P δ)

/-- Every original proper-stage broken isolated configuration belongs to a
finite carrier. Finiteness of its complete original isolated fibres is now
proved from retained regularity, rather than supplied as another premise. -/
theorem retainedRegular_properStageBrokenConfigurations_finite
    (hRegular : RetainedRegular G φ P hw) :
    Finite (ProperStageBrokenConfigurations G φ P) := by
  apply properStageBrokenConfigurations_finite G φ P
  intro stage hs input output
  exact retainedRegular_selectedStage_isolated_finite G φ P hw hRegular hs input output

/-- Retained regularity alone supplies the original complete finite
proper-stage correction family. The same chosen member and weight remain
fixed; stationary regularity and whole-fibre finiteness are both proved
inputs, and no new local selector is invoked. -/
theorem exists_retainedRegular_correctionFamily
    (hRegular : RetainedRegular G φ P hw) :
    Nonempty (RetainedStageCorrectionFiniteData G φ P hw) := by
  apply exists_retainedStageCorrectionFiniteData G φ P hw
  · intro stage hs input output u
    exact surjective_selectedSection_of_retainedRegular G φ P hw hRegular
      stage hs input output u
  · intro stage hs input output
    exact retainedRegular_selectedStage_isolated_finite G φ P hw hRegular hs input output

/-- One fixed family of the original retained corrections, chosen before
the coefficient field and edge units. All later coefficient and convergence
readouts refer to this same family and its single common threshold. -/
def retainedRegular_correctionFamily
    (hRegular : RetainedRegular G φ P hw) :
    RetainedStageCorrectionFiniteData G φ P hw :=
  Classical.choice (exists_retainedRegular_correctionFamily G φ P hw hRegular)

end JainFirst.Pairwise.NativeRestoredStage
