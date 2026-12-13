module

public import JainFirst.Unconditional.MovingEndInverse.Native
public import JainFirst.Unconditional.FixedContinuationInverse.Slice
public import JainFirst.Unconditional.FixedContinuationInverse.Gauge

/-! Move the two commutator estimates and both partitions to the completed native spaces. -/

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

open JainFirst.Unconditional.FixedContinuationInverse

set_option linter.unusedSectionVars false in
theorem native_fixed_splice
    (P : ι → Planes) (Q : Planes) (a : ι → ℝ)
    (A : Symbol) (A₀ : ι → Symbol)
    (phase : W[0,Q] →L[ℝ] ℝ)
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
    (bound : ι → ℝ)
    (hL : ∀ i, LocalRecovery (stripJetOperator 0 (P i) p (A₀ i)) 0 0
      phase (nativeFibrePatch p (a i) (B i)) (nativeFibreSourceCut p (a i) (C i)) (bound i))
    (hsmall : ε * (∑ i, bound i * K) ≤ 1 / 2) :
    HasFixedInverse phase (stripJetOperator 0 Q p A) (2 * (K * (∑ i, bound i * K))) := by
  refine patch_fixed phase (stripJetOperator 0 Q p A) (fun i ↦ stripJetOperator 0 (P i) p (A₀ i))
    (fun i ↦ nativeFibreSourceCut p (a i) (C i)) (fun i ↦ nativeFibrePatch p (a i) (B i))
    (fun i ↦ nativeFibreCut p (a i) (C i)) (fun i ↦ nativeFibreMerge p (a i) (B i))
    ?_ ?_ hK hε ?_ ?_ ?_ bound hL hsmall
  · simp only [nativeFibrePatch_comp_sourceCut]
    exact stripFibrePartition_source C B p 0 le_rfl hPartition
  · simp only [nativeFibreMerge_comp_cut]
    exact stripFibrePartition_target C B p hPartition
  · intro i
    exact ⟨(norm_nativeFibrePatch_le p (a i) (B i)).trans (hb i).1,
      (norm_nativeFibreCut_le p (a i) (C i)).trans (hb i).2⟩
  · intro i
    exact norm_nativeFibre_spliceCommutator_le p (a i) (B i) A (A₀ i) hε (hf i)
  · intro i
    exact norm_nativeFibre_cutCommutator_le p (a i) (C i) A (A₀ i) hε (hr i)


end JainFirst.Native.StripAnalysis
