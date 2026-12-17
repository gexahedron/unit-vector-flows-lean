module

public import JainFirst.Unconditional.MovingEndInverse.Native
public import JainFirst.Unconditional.MovingEndInverse.Local

/-! Choose the three local solutions after fixing the length, under a common bound. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2 JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 240000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

local notation "Jet" => (V × V × V)
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "Symbol" => Lp (Jet →L[ℝ] V) ∞ ν
local notation "Endo" => (V →L[ℝ] V)


open JainFirst.Unconditional.MovingEndInverse

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]
local notation "Y" => StripLp (E := V) p
local notation "W[" δ "," P "]" => StripW1p δ P p
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem splice_recoveries
    (P : ι → Planes) (Q : Planes) (a : ι → ℝ)
    (A : Symbol) (A₀ : ι → Symbol)
    (phase : W[0,Q] →L[ℝ] ℝ) (column : ℝ →L[ℝ] Y)
    (j : ι) (col : ι → ℝ →L[ℝ] Y)
    {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (B : ∀ i, StripFibreMap (shiftedStripPlanes (P i) (a i)) Q)
    (C : ∀ i, StripFibreMap Q (shiftedStripPlanes (P i) (a i)))
    (hPartition : ∀ᵐ z ∂ν, ∀ v : V, ∑ i, (B i).toFun z ((C i).toFun z v) = v)
    (hb : ∀ i, ‖(B i).sourceMap 0 p‖ ≤ K ∧ ‖(C i).targetMap p‖ ≤ K)
    (hf : ∀ i, ∀ᵐ z ∂ν,
      ‖(A z).comp (stripFibreJetField (B i).toFun z) -
        ((B i).toFun z).comp (A₀ i (z+(a i,0)))‖ ≤ ε)
    (hr : ∀ i, ∀ᵐ z ∂ν,
      ‖(A₀ i (z+(a i,0))).comp (stripFibreJetField (C i).toFun z) -
        ((C i).toFun z).comp (A z)‖ ≤ ε)
    (hput : ∀ i, column.comp (parameterCut j i) =
      (nativeFibreMerge p (a i) (B i)).comp (col i))
    (hcut : ∀ i, (col i).comp (parameterCut j i) =
      (nativeFibreCut p (a i) (C i)).comp column)
    (bound : ι → ℝ)
    (hL : ∀ i, LocalRecovery (stripJetOperator 0 (P i) p (A₀ i)) (col i)
      (parameterCut j i) phase (nativeFibrePatch p (a i) (B i))
      (nativeFibreSourceCut p (a i) (C i)) (bound i)) :
    ∃ L : Components (fun i ↦ W[0,P i]) Y,
      L.budget K ≤ (∑ i, bound i * K) ∧
      Nonempty (JointCuts L phase (stripJetOperator 0 Q p A) column K ε) := by
  choose S hS hR hZ hRec using hL
  let L : Components (fun i ↦ W[0,P i]) Y :=
    ⟨j,fun i ↦ stripJetOperator 0 (P i) p (A₀ i),col,S,hR⟩
  refine ⟨L,Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_right (hS i) hK),?_⟩
  exact nativeJointCuts p P Q a A A₀ phase column L (fun _ ↦ rfl)
    hε B C hPartition hb hf hr hput hcut hZ hRec

end JainFirst.Native.StripAnalysis
