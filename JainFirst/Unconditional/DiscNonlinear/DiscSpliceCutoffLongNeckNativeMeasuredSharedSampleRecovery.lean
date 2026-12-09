module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckNativeInteriorGauge
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-! A same-reader consumer for one supplied actual frame column in the
literal original measured completion. The native marked lift is not
reselected. The only fresh lift has two zero boundary traces. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer NativeInterface.V2 TrineFace

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Sq" => ChordInterval × ChordInterval
local notation "μ" => ((volume : Measure Point).restrict Floer.openStrip)

variable {N E H M : Type}
  [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M} {A : StripData form}
  {x : HamiltonianChord A L₀ L₁} {lower upper : BraneData I M}
  {centre : C(Sq, M)} {δ : ℝ} {side : Bool} {node ε : ℝ}
  (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)

local notation "X" => FaceConformalW1p side node ε δ Q.native.chart.planes

/-- On the original measured row, one sample reader splits the supplied
marked lift as well as a separate boundary-zero interior lift. It reads
the first column of the exact frame, not an arbitrary abstract left inverse. -/
theorem exists_nativeMeasuredSharedSampleRecovery_of_frameColumn
    (p : Point) (J : N →L[ℝ] E) (e : (N × N) ≃L[ℝ] E)
    (hCol : ∀ n : N, e (n,0) = J n)
    (L : N →L[ℝ] X) (hL : ∀ n, Q.readValue (L n) p = J n)
    (U : Set Point) (hU : IsOpen U) (hUI : U ⊆ Floer.openStrip) (hp : p ∈ U) :
    ∃ (bK : ContDiffBump p) (K : N →L[ℝ] X) (r : X →L[ℝ] N),
      closedBall p bK.rOut ⊆ U ∧
      (∀ u, r u = (e.symm (Q.readValue u p)).1) ∧
      r.comp L = ContinuousLinearMap.id ℝ N ∧
      r.comp K = ContinuousLinearMap.id ℝ N ∧
      (∀ n z, z ∈ Floer.closedStrip → Q.readValue (K n) z = bK z • J n) ∧
      (∀ n t, Q.readValue (K n) (t,0) = 0 ∧ Q.readValue (K n) (t,1) = 0) ∧
      (∀ n, ((Q.sourceEquiv.symm (K n)).val : Point → E × E × E) =ᵐ[μ]
        stripJet δ (fun z : Point ↦ bK z • J n)) ∧
      ∀ n z, z ∉ U → stripJet δ (fun w : Point ↦ bK w • J n) z = 0 := by
  have hInv (n : N) : e.symm (J n) = (n,0) :=
    (congrArg e.symm (hCol n)).symm.trans (e.symm_apply_apply (n,0))
  have hJ : Injective J := by
    intro m n h
    exact (congrArg Prod.fst (hInv m)).symm.trans
      ((congrArg (fun v : E ↦ (e.symm v).1) h).trans (congrArg Prod.fst (hInv n)))
  let : FiniteDimensional ℝ N := FiniteDimensional.of_injective J.toLinearMap hJ
  obtain ⟨bK,_,K,_,hbK,_,_,_,hKVal,hKTrace,hKJet,hKOut⟩ :=
    exists_nativeMeasuredInteriorNodeGauge Q J hJ U hU hUI p hp
  let ℓ : E →L[ℝ] N :=
    (ContinuousLinearMap.fst ℝ N N).comp e.symm.toContinuousLinearMap
  let r : X →L[ℝ] N :=
    ℓ.comp ((BoundedContinuousFunction.evalCLM ℝ p).comp
      (Q.native.tube.fullBoundedValue.comp Q.sourceEquiv.symm.toContinuousLinearMap))
  have hr (u : X) : r u = (e.symm (Q.readValue u p)).1 := rfl
  have hrL : r.comp L = ContinuousLinearMap.id ℝ N := by
    ext n
    change r (L n) = n
    rw [hr, hL n, hInv n]
  have hrK : r.comp K = ContinuousLinearMap.id ℝ N := by
    ext n
    change r (K n) = n
    rw [hr, hKVal n p (Ioo_subset_Icc_self (hUI hp)),
      bK.one_of_mem_closedBall (Metric.mem_closedBall_self bK.rIn_pos.le), one_smul, hInv n]
  exact ⟨bK,K,r,hbK,hr,hrL,hrK,hKVal,hKTrace,hKJet,hKOut⟩

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_nativeMeasuredSharedSampleRecovery_of_frameColumn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_nativeMeasuredSharedSampleRecovery_of_frameColumn
