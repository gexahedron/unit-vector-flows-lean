module

public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseMember
public import JainFirst.Unconditional.StageGluing.Recovery.Invariants
public import Mathlib.Analysis.Normed.Group.Submodule

/-! The inverse of the native ordinary derivative on its actual
two-phase slice, uniformly for the complete original carrier, including
the empty stage. This is the exact augmented derivative consumed
by ordinary-stage coherent corrections. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ENNReal Manifold

namespace JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

open Floer NativeInterface.V2 Analysis Native.StripAnalysis
open NativeBaseStage NativeBaseStageRetained NativeOrdinaryPhysicalPhaseSlices NativeOrdinaryTwistedSpliceSource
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
local notation "X" b:max R:max => StripW1p δ (literalPlanes (W b) (ray b R)) 4

/-- The actual original derivative, evaluated over the common selected ray. -/
def allStageNativeDerivative (b : B) (R : Ici S.start) : X b R →L[ℝ] Y :=
  fderiv ℝ ((W b).restored R.val ((S.start_mem b).trans R.property)).nativeChart.sectionMap 0

local notation "deriv" b:max R:max => allStageNativeDerivative G φ hw S b R

/-- An inverse on the exact literal native slice at every sufficiently
long neck, with one common bound and no change of the prechosen phases
or original source and target gauge. -/
structure AllStagePhaseSliceInverse where
  bound : ℝ
  bound_pos : 0 < bound
  neck : ℝ
  phase_neck : C.neck ≤ neck
  inverse : ∀ (b : B) (R : Ici S.start), neck ≤ R.val →
    ∃ Q : Y →L[ℝ] X b R,
      (deriv b R).comp Q = ContinuousLinearMap.id ℝ Y ∧
      Q.range = C.slice b R ∧
      InjOn (deriv b R) (C.slice b R : Set (X b R)) ∧
      ((deriv b R).prod (C.phaseMap b R)).IsInvertible ∧ ‖Q‖ ≤ bound

/-- The order on the original common gauge ray is unchanged. For every
member, its full derivative restricted to the literal two-phase slice
is a continuous linear equivalence with uniformly bounded inverse. -/
theorem exists_equivOn_actual_slice (A : AllStagePhaseSliceInverse G φ hw S C)
    (b : B) (R : Ici S.start) (hR : A.neck ≤ R.val) :
    ∃ E : (C.slice b R) ≃L[ℝ] Y,
      E.toContinuousLinearMap = (deriv b R).comp (C.slice b R).subtypeL ∧
      ‖(C.slice b R).subtypeL.comp E.symm.toContinuousLinearMap‖ ≤ A.bound ∧
      ∀ y, ‖(E.symm y : X b R)‖ ≤ A.bound * ‖y‖ := by
  obtain ⟨Q,hQ,hQrange,hInj,_,hB⟩ := A.inverse b R hR
  let D := (deriv b R).comp (C.slice b R).subtypeL
  let B₀ := Q.codRestrict (C.slice b R) (fun y ↦ by
    rw [← hQrange]
    exact ⟨y,rfl⟩)
  have hL : LeftInverse B₀ D := by
    intro x
    apply Subtype.ext
    apply hInj (B₀ (D x)).property x.property
    change (deriv b R) (Q (D x)) = D x
    exact DFunLike.congr_fun hQ (D x)
  have hR' : RightInverse B₀ D := fun y ↦ DFunLike.congr_fun hQ y
  let E := ContinuousLinearEquiv.equivOfInverse D B₀ hL hR'
  have hInvNorm (y : Y) : ‖(E.symm y : X b R)‖ ≤ A.bound * ‖y‖ := by
    change ‖Q y‖ ≤ A.bound * ‖y‖
    exact (Q.le_opNorm y).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  refine ⟨E,rfl,?_,hInvNorm⟩
  exact ContinuousLinearMap.opNorm_le_bound _ A.bound_pos.le hInvNorm

private theorem originalCarrier_left_isolated (b : B) :
    IsOpen ({stripPoint (P.data b.stage) b.middle b.output b.left} : Set (StripModuli b.middle b.output)) := by
  rw [left_point b]
  cases b with
  | inl b => exact b.2.2.2.2.1.property
  | inr b => exact b.2.2.2.1.property

private theorem originalCarrier_right_isolated (b : B) :
    IsOpen ({stripPoint (P.data b.stage) b.input b.middle b.right} : Set (StripModuli b.input b.middle)) := by
  rw [right_point b]
  cases b with
  | inl b => exact b.2.2.2.2.2.property
  | inr b => exact b.2.2.2.2.property

/-- Blueprint action: invert the ordinary-stage derivatives on the
two-phase slices. This fixes a bound and neck threshold for the
complete original carrier at the same chosen weight and uses the
exact original native derivative and original phase map everywhere. -/
theorem nonempty_allStagePhaseSliceInverse
    {rate cap : ℝ} (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hreg : AllStripsRegular G φ P hw) (hcap : BaseModelWeightCap G φ ε cap) (hcapδ : δ < cap) :
    Nonempty (AllStagePhaseSliceInverse G φ hw S C) := by
  classical
  let : Finite B := finite_allStageBrokenConfigurations G φ hPacket P hw hreg
  let member (b : B) : OrdinaryMemberPhaseSliceInverse (W b) (C.member b) :=
    Classical.choice (nonempty_ordinaryMemberPhaseSliceInverse G φ P hw b.left.val b.right.val
      (C.member b) hreg hPacket hcap hcapδ b.left.property b.right.property
      (originalCarrier_left_isolated G φ b) (originalCarrier_right_isolated G φ b))
  obtain ⟨M,hM⟩ := exists_ge_of_finite (fun b : B ↦ (member b).bound)
  obtain ⟨N,hN⟩ := exists_ge_of_finite (fun b : B ↦ (member b).neck)
  refine ⟨⟨max 1 M,lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    max C.neck N,le_max_left _ _,fun b R hR ↦ ?_⟩⟩
  have hn : (member b).neck ≤ (ray b R).val := (hN b).trans ((le_max_right _ _).trans hR)
  obtain ⟨Q,hQ,hRange,hInj,hAug,hBound⟩ := (member b).inverse (ray b R) hn
  exact ⟨Q,hQ,hRange,hInj,hAug,hBound.trans ((hM b).trans (le_max_right _ _))⟩

end JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.nonempty_allStagePhaseSliceInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.nonempty_allStagePhaseSliceInverse
