module

public import JainFirst.Unconditional.OrdinaryStage.Interfaces
import all JainFirst.Pairwise.HamiltonianImageStripData
import all JainFirst.Floer.RoundDiscHamiltonianTransportBrane

/-!
# Ordinary stage data: the transported boundary structures

Action `ordinary-stage-data--transported-boundary-data` (tex 803–811). The change of variables
`v(s,t) = φ_{1-t}(u(s,t))` sends a stage pair `(P, Q)` to `(φ₁(P), Q)` and its boundary structures
to `φ₁_* J_P` and `J_Q`. In Lean the new frame of the same datum `P.data s` is
`chordFinalFrameData (P.data s)`. We show that, once the stage datum is round on both
time-boundary slices (`RoundBoundaryData`), the two boundary structures of that frame are the
actual Hamiltonian transport `roundDiscHamiltonianPushACS φ₁ J₀` (time `0`, the moved lower brane)
and `J₀` (time `1`, the fixed upper brane), and the analogous statement in the initial-time frame
`chordFlowStraightenedData`.

Both statements are formal consequences of the round boundary values and of the definitions of the
two frames; the round boundary values themselves are the hypothesis.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Unconditional.OrdinaryStage

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]

local notation "σ" => sphereProductForm (Dart E)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "J₀" => potentialProductStructure (Dart E)
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate
  (sphereProductForm_isSymplectic (Dart E))

/-! ## Pointwise statements for one datum with a round time-boundary slice -/

/-- Final-time frame at time `0`: if the datum is round on the slice `t = 0`, the frame structure
on that slice is the actual Hamiltonian transport `φ₁_* J₀`, `φ₁ = chordFlow D 0 1`. -/
theorem chordFinalFrame_zero_of_round (D : StripData σ)
    (h0 : ∀ x : Dart E → UnitSphere,
      D.complexStructure.tangentEndomorphism (0, x) = (J₀).toEndomorphism x)
    (x : Dart E → UnitSphere) :
    (chordFinalFrameData D hσ).complexStructure.tangentEndomorphism (0, x) =
      (roundDiscHamiltonianPushACS (chordFlowDiffeomorph D hσ 0 1) J₀).toEndomorphism x := by
  ext v
  change (chordFinalFrameFamily D hω).tangentEndomorphism (0, x) v = _
  rw [chordFinalFrameFamily_apply]
  change (chordFinalFrameTransport D hω x 0).symm
      (D.complexStructure.tangentEndomorphism (0, chordFlow D 1 0 x)
        (chordFinalFrameTransport D hω x 0 v)) = _
  rw [h0, ContinuousLinearEquiv.symm_apply_eq]
  simp only [chordFinalFrameTransport_apply]
  have key := SmoothAlmostComplexStructure.mfderiv_pullback_apply
    (chordFlowDiffeomorph D hσ 0 1).symm J₀ x v
  exact key.symm

/-- Final-time frame at time `1`: the frame does not move the slice `t = 1`, so a datum round on
that slice gives the round structure there. -/
theorem chordFinalFrame_one_of_round (D : StripData σ)
    (h1 : ∀ x : Dart E → UnitSphere,
      D.complexStructure.tangentEndomorphism (1, x) = (J₀).toEndomorphism x)
    (x : Dart E → UnitSphere) :
    (chordFinalFrameData D hσ).complexStructure.tangentEndomorphism (1, x) =
      (J₀).toEndomorphism x := by
  ext v
  change (chordFinalFrameFamily D hω).tangentEndomorphism (1, x) v = _
  rw [chordFinalFrameFamily_apply]
  change (chordFinalFrameTransport D hω x 1).symm
      (D.complexStructure.tangentEndomorphism (1, chordFlow D 1 1 x)
        (chordFinalFrameTransport D hω x 1 v)) = _
  rw [h1, ContinuousLinearEquiv.symm_apply_eq]
  simp only [chordFinalFrameTransport_apply]
  have hid : chordFlow D 1 1 = id := funext (chordFlow_self D 1)
  rw [hid, mfderiv_id]
  rfl

/-- A time slice of a datum on which it is round freezes to the round structure. -/
theorem freezeSmooth_eq_of_round (D : StripData σ) (t : ℝ)
    (ht : ∀ x : Dart E → UnitSphere,
      D.complexStructure.tangentEndomorphism (t, x) = (J₀).toEndomorphism x) :
    D.complexStructure.freezeSmooth t = J₀ := by
  ext x v
  change (D.complexStructure.freezeSmooth t).toEndomorphism x v = (J₀).toEndomorphism x v
  rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism, ← ht x]
  exact D.complexStructure.freeze_apply t x v

/-- Initial-time frame at time `0`: the frame does not move the slice `t = 0`. -/
theorem chordFlowStraightened_zero_of_round (D : StripData σ)
    (h0 : ∀ x : Dart E → UnitSphere,
      D.complexStructure.tangentEndomorphism (0, x) = (J₀).toEndomorphism x) :
    (chordFlowStraightenedData D hσ).complexStructure.freezeSmooth 0 = J₀ := by
  rw [chordFlowStraightenedData_freezeSmooth D hσ 0, freezeSmooth_eq_of_round D 0 h0,
    show chordFlowDiffeomorph D hσ 0 0 = Diffeomorph.refl _ _ _ from
      Diffeomorph.ext fun x ↦ chordFlow_self D 0 x,
    SmoothAlmostComplexStructure.pullback_refl]

/-- Initial-time frame at time `1`: the round slice `t = 1` is pulled back by the actual time-one
map, i.e. it becomes the transport of `J₀` by the inverse time map. -/
theorem chordFlowStraightened_one_of_round (D : StripData σ)
    (h1 : ∀ x : Dart E → UnitSphere,
      D.complexStructure.tangentEndomorphism (1, x) = (J₀).toEndomorphism x) :
    (chordFlowStraightenedData D hσ).complexStructure.freezeSmooth 1 =
      roundDiscHamiltonianPushACS (chordFlowDiffeomorph D hσ 1 0) J₀ := by
  rw [chordFlowStraightenedData_freezeSmooth D hσ 1, freezeSmooth_eq_of_round D 1 h1,
    roundDiscHamiltonianPushACS]
  congr 1

/-! ## The two implications for the class -/

variable (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : Dart E → Vec3) {ε : ℝ}
  (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : JainFirst.Analysis.HilbertParameters)

/-- Action `ordinary-stage-data--transported-boundary-data` from the round boundary values of the
same member: in the final-time frame of every stage datum, the boundary structures are the actual
Hamiltonian transport of `J₀` on the moved brane and `J₀` on the fixed brane. -/
theorem transportedBoundaryData_of_round :
    RoundBoundaryData G φ a F aL → TransportedBoundaryData G φ a F aL := by
  intro h P s x
  exact ⟨chordFinalFrame_zero_of_round (P.data s) (h P s 0 (Or.inl rfl)) x,
    chordFinalFrame_one_of_round (P.data s) (h P s 1 (Or.inr rfl)) x⟩

/-- The same transport in the initial-time frame `chordFlowStraightenedData`: `J₀` on the fixed
lower brane, the transport of `J₀` by the inverse time-one map on the moved upper brane. -/
theorem initialFrameTransportedBoundaryData_of_round :
    RoundBoundaryData G φ a F aL → InitialFrameTransportedBoundaryData G φ a F aL := by
  intro h P s
  exact ⟨chordFlowStraightened_zero_of_round (P.data s) (h P s 0 (Or.inl rfl)),
    chordFlowStraightened_one_of_round (P.data s) (h P s 1 (Or.inr rfl))⟩

end JainFirst.Unconditional.OrdinaryStage
