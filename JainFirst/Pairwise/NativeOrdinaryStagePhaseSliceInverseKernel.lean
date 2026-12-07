module

public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseAllStages

/-! The kernel of the actual retained ordinary derivative is exactly
probed by its two fixed physical phases.  This uses the inverse of the
literal augmentation at zero residual, with no change of source chart. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ENNReal Manifold

namespace JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

open Floer NativeInterface.V2 Analysis Native.StripAnalysis
open NativeBaseStage NativeOrdinaryPhysicalPhaseSlices NativeOrdinaryTwistedSpliceSource
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageGluing.BaseCorrection
open Unconditional.StageGluing.Recovery

open Unconditional.StageRegularity

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  (hw : StageWeight G φ P δ) (S : AllStageTwistedSourceThreshold G φ hw)
  (C : AllStagePhysicalPhaseSlices G φ hw S)

local notation "B" => AllStageBrokenConfigurations G φ P
local notation "W" b:max => allStageRetainedFrames G φ hw b
local notation "Y" => StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4
local notation "ray" b:max R:max => neckRayInclusion G φ (W b) (S.start_mem b) R
local notation "deriv" b:max R:max => allStageNativeDerivative G φ hw S b R
local notation "X" b:max R:max => StripW1p δ (literalPlanes (W b) (ray b R)) 4

/-- The actual centre kernel is linearly and continuously identified
with the two physical phase coordinates; the inverse takes a phase
vector to the unique zero-residual solution of the literal augmentation. -/
theorem exists_equiv_kernel_actual (A : AllStagePhaseSliceInverse G φ hw S C)
    (b : B) (R : Ici S.start) (hR : A.neck ≤ R.val) :
    ∃ E : (deriv b R).ker ≃L[ℝ] (ℝ × ℝ),
      E.toContinuousLinearMap = (C.phaseMap b R).comp (deriv b R).ker.subtypeL := by
  obtain ⟨_,_,_,_,⟨e,he⟩,_⟩ := A.inverse b R hR
  let D := deriv b R
  let Λ := C.phaseMap b R
  let L := Λ.comp D.ker.subtypeL
  have he' (v : X b R) : e v = (D v,Λ v) := DFunLike.congr_fun he v
  have hh (w : ℝ × ℝ) : (D (e.symm (0,w)),Λ (e.symm (0,w))) = (0,w) :=
    (he' _).symm.trans (e.apply_symm_apply _)
  let I := (e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ Y (ℝ × ℝ))).codRestrict
    D.ker (fun w ↦ show D (e.symm (0,w)) = 0 from congrArg Prod.fst (hh w))
  have hL : LeftInverse I L := by
    intro x
    apply Subtype.ext
    apply e.injective
    change e (e.symm (0,Λ x.val)) = e x.val
    have hx : D x.val = 0 := x.property
    calc
      e (e.symm (0,Λ x.val)) = (0,Λ x.val) := e.apply_symm_apply _
      _ = (D x.val,Λ x.val) := congrArg (fun y : Y ↦ (y,Λ x.val)) hx.symm
      _ = e x.val := (he' x.val).symm
  have hR' : RightInverse I L := fun w ↦ congrArg Prod.snd (hh w)
  exact ⟨ContinuousLinearEquiv.equivOfInverse L I hL hR',rfl⟩

/-- The kernel of the full actual derivative at every admitted long
neck (including the original empty stage) has dimension exactly two. -/
theorem finrank_kernel_actual (A : AllStagePhaseSliceInverse G φ hw S C)
    (b : B) (R : Ici S.start) (hR : A.neck ≤ R.val) :
    Module.finrank ℝ (deriv b R).ker = 2 := by
  obtain ⟨e,_⟩ := exists_equiv_kernel_actual G φ hw S C A b R hR
  exact e.toLinearEquiv.finrank_eq.trans (by simp [Module.finrank_prod])

end JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.exists_equivOn_actual_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.exists_equivOn_actual_slice

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.exists_equiv_kernel_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.exists_equiv_kernel_actual

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.finrank_kernel_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.finrank_kernel_actual
