module

public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInversePhysicalResponse
public import JainFirst.Pairwise.NativeOrdinaryTwistedEquationReadout
public import JainFirst.Unconditional.StageGluing.RightInverse.Assembly
public import TauCeti.Analysis.Normed.Operator.Banach

/-! The quantitative weighted splice proof returns an inverse on the
literal ordinary native chart and the exact two fixed physical phases.
Only equality of trace planes is transported; all three raw slots and
the Hilbert-compatible original equation are left unchanged. -/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ENNReal Manifold

namespace JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

open Floer NativeInterface.V2 Analysis Native.StripAnalysis
open NativeOrdinaryPhysicalPhaseSlices NativeOrdinaryTwistedSpliceSource
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageGluing.RightInverse
open Unconditional.StageGluing.Frames.NeckContinuity (NeckRay)
open Unconditional.StageGluing.RightInverse.Retained

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {s : Finset E}
  {input middle output : mixedStageChord G (P.data s) s}
  {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
  (W : RetainedFrames G φ hw u v) (C : OriginalPairPhysicalPhaseSlices W)

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Y" => StripLp (E := Fibre) 4
local notation "B" R:max => W.restored (R : ℝ) (Subtype.property R)

/-- Literal derivative of the public native equation, using the
projection-only equality of its derivative carrier with the restored
coefficient-equation source. -/
theorem nativeChart_derivative_eq_splice (R : NeckRay W) :
    fderiv ℝ (B R).nativeChart.sectionMap 0 =
      (spliceDerivative (B R)).comp (literalCoefficientState W R).toContinuousLinearMap := by
  let e : StripW1p δ (literalPlanes W R) 4 ≃L[ℝ] StripW1p δ (restoredPlanes (B R)) 4 :=
    literalCoefficientState W R
  have hzero : e 0 = 0 := e.toContinuousLinearMap.map_zero
  have hD : HasFDerivAt ((B R).coefficientSection.equation (B R).offset)
      (spliceDerivative (B R)) (e 0) := by
    rw [hzero]
    exact spliceDerivative_hasFDerivAt (B R)
  have h := hD.comp 0 e.toContinuousLinearMap.hasFDerivAt
  have hMap : (B R).coefficientSection.equation (B R).offset ∘ e =
      (B R).nativeChart.sectionMap := funext (literalCoefficientState_equation W R)
  rw [hMap] at h
  exact h.fderiv

/-- The same phase rows on the projection-identical coefficient
completion, with the positive scalar used only in estimates. -/
theorem scaledOrdinaryPhase_comp_literalCoefficientState (R : NeckRay W) :
    (scaledOrdinaryPhaseOnRestored W C R).comp (literalCoefficientState W R).toContinuousLinearMap =
      Real.exp (δ * R.val) • C.phaseMap R := by
  apply ContinuousLinearMap.ext
  intro x
  have hv := literalCoefficientState_val W R x
  change
    ((Real.exp (δ * R.val) • C.left.ambientFunctional δ hw.1.le R.val
      (cornerTwist (W.frames.transport R.val R.property)).symm.toContinuousLinearEquiv) (literalCoefficientState W R x).val,
     (Real.exp (δ * R.val) • C.right.ambientFunctional δ hw.1.le (-R.val)
      (cornerTwist (W.frames.transport R.val R.property)).symm.toContinuousLinearEquiv) (literalCoefficientState W R x).val) =
    ((Real.exp (δ * R.val) • C.left.ambientFunctional δ hw.1.le R.val
      (cornerTwist (W.frames.transport R.val R.property)).symm.toContinuousLinearEquiv) x.val,
     (Real.exp (δ * R.val) • C.right.ambientFunctional δ hw.1.le (-R.val)
      (cornerTwist (W.frames.transport R.val R.property)).symm.toContinuousLinearEquiv) x.val)
  rw [hv]

/-- Passing between the literal planes and coefficient planes only
retypes the same weighted jet, so preserves its norm. -/
theorem literalCoefficientState_norm (R : NeckRay W)
    (x : StripW1p δ (literalPlanes W R) 4) : ‖literalCoefficientState W R x‖ = ‖x‖ := by
  change ‖(literalCoefficientState W R x).val‖ = ‖x.val‖
  rw [literalCoefficientState_val]

private theorem phaseMap_ker_eq_slice (R : NeckRay W) :
    (C.phaseMap R).ker = C.slice R := by
  ext x
  change (C.left_functional R x,C.right_functional R x) = 0 ↔
    C.left_functional R x = 0 ∧ C.right_functional R x = 0
  simp only [Prod.ext_iff,Prod.fst_zero,Prod.snd_zero]

/-- The two-phase native endpoint of one retained neck. Both range and
injectivity are literal in the original source; the unscaled augmented
inverse is the one the coherent correction can transport. -/
theorem exists_literal_inverse_of_scaled
    (R : NeckRay W) (M : ℝ)
    (I : Y →L[ℝ] StripW1p δ (restoredPlanes (B R)) 4)
    (hI : (spliceDerivative (B R)).comp I = ContinuousLinearMap.id ℝ Y)
    (hRange : I.range = (scaledOrdinaryPhaseOnRestored W C R).ker)
    (hInj : InjOn (spliceDerivative (B R)) ((scaledOrdinaryPhaseOnRestored W C R).ker : Set _))
    (hAug : ((spliceDerivative (B R)).prod (scaledOrdinaryPhaseOnRestored W C R)).IsInvertible)
    (hNorm : ‖I‖ ≤ M) :
    let D : StripW1p δ (literalPlanes W R) 4 →L[ℝ] Y := fderiv ℝ (B R).nativeChart.sectionMap 0
    ∃ Q : Y →L[ℝ] StripW1p δ (literalPlanes W R) 4,
      D.comp Q = ContinuousLinearMap.id ℝ Y ∧
      Q.range = C.slice R ∧ InjOn D (C.slice R : Set (StripW1p δ (literalPlanes W R) 4)) ∧
      (D.prod (C.phaseMap R)).IsInvertible ∧ ‖Q‖ ≤ M := by
  let D : StripW1p δ (literalPlanes W R) 4 →L[ℝ] Y := fderiv ℝ (B R).nativeChart.sectionMap 0
  let A := scaledOrdinaryPhaseOnRestored W C R
  let e : StripW1p δ (literalPlanes W R) 4 ≃L[ℝ] StripW1p δ (restoredPlanes (B R)) 4 :=
    literalCoefficientState W R
  let a := Real.exp (δ * R.val)
  let Λ := C.phaseMap R
  let Q := e.symm.toContinuousLinearMap.comp I
  have ha : a ≠ 0 := (Real.exp_pos _).ne'
  have hD (x : StripW1p δ (literalPlanes W R) 4) :
      D x = spliceDerivative (B R) (e x) :=
    DFunLike.congr_fun (nativeChart_derivative_eq_splice W R) x
  have hA (x : StripW1p δ (literalPlanes W R) 4) :
      A (e x) = a • Λ x := DFunLike.congr_fun (scaledOrdinaryPhase_comp_literalCoefficientState W C R) x
  have hs (x : StripW1p δ (literalPlanes W R) 4) :
      e x ∈ A.ker ↔ x ∈ C.slice R := by
    rw [← phaseMap_ker_eq_slice W C R]
    change A (e x) = 0 ↔ Λ x = 0
    simp only [hA,smul_eq_zero,ha,false_or]
  have hq (y : Y) : e (Q y) = I y := e.apply_symm_apply _
  refine ⟨Q,ContinuousLinearMap.ext (fun y ↦ ?_),?_,?_,?_,?_⟩
  · rw [ContinuousLinearMap.comp_apply,hD,hq]
    exact DFunLike.congr_fun hI y
  · ext x
    constructor
    · rintro ⟨y,rfl⟩
      apply (hs _).1
      have hy : I y ∈ I.range := ⟨y,rfl⟩
      rw [hRange] at hy
      change e (Q y) ∈ A.ker
      exact (hq y).symm ▸ hy
    · intro hx
      obtain ⟨y,hy⟩ : e x ∈ I.range := by rw [hRange]; exact (hs x).2 hx
      exact ⟨y,e.injective ((hq y).trans hy)⟩
  · intro x hx y hy he
    apply e.injective
    refine hInj ((hs x).2 hx) ((hs y).2 hy) ?_
    exact (hD x).symm.trans (he.trans (hD y))
  · let : CompleteSpace (StripW1p δ (literalPlanes W R) 4) :=
      Submodule.topologicalClosure.completeSpace _
    apply ContinuousLinearMap.isInvertible_iff_bijective.2
    constructor
    · intro x y he
      apply e.injective
      apply hAug.bijective.1
      change (spliceDerivative (B R) (e x),A (e x)) =
        (spliceDerivative (B R) (e y),A (e y))
      rw [← hD x,← hD y,hA,hA]
      have hp : (D x,Λ x) = (D y,Λ y) := he
      have hd : D x = D y := congrArg Prod.fst hp
      have hΛ : Λ x = Λ y := congrArg Prod.snd hp
      exact Prod.ext hd (congrArg (a • ·) hΛ)
    · intro p
      obtain ⟨z,hz⟩ := hAug.bijective.2 (p.1,a • p.2)
      let x := e.symm z
      have hEx : e x = z := e.apply_symm_apply _
      refine ⟨x,?_⟩
      have hd : D x = p.1 := (hD x).trans ((congrArg (spliceDerivative (B R)) hEx).trans
        (congrArg Prod.fst hz))
      have hL : a • Λ x = a • p.2 := (hA x).symm.trans ((congrArg A hEx).trans
        (congrArg Prod.snd hz))
      exact Prod.ext hd (smul_right_injective (M := ℝ × ℝ) ha hL)
  · have hM : 0 ≤ M := (norm_nonneg I).trans hNorm
    apply ContinuousLinearMap.opNorm_le_bound _ hM
    intro y
    have h : ‖e (Q y)‖ = ‖Q y‖ := literalCoefficientState_norm W R (Q y)
    rw [hq y] at h
    exact h.symm.le.trans ((I.le_opNorm y).trans (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _)))

end JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.exists_literal_inverse_of_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.exists_literal_inverse_of_scaled
