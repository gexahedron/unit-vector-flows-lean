module

public import JainFirst.Unconditional.MovingEndInverse.Uniform
public import JainFirst.Native.StripAnalysis.StripFiniteFibreSplice
public import JainFirst.Native.StripAnalysis.StripFiniteFibreSpliceLeft

/-! Build the four joint cut maps from the actual strip fibre multipliers and translations. -/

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

theorem nativeJointCuts
    (P : ι → Planes) (Q : Planes) (a : ι → ℝ)
    (A : Symbol) (A₀ : ι → Symbol)
    (phase : W[0,Q] →L[ℝ] ℝ) (column : ℝ →L[ℝ] Y)
    (L : Components (fun i ↦ W[0,P i]) Y)
    (hD : ∀ i, L.D i = stripJetOperator 0 (P i) p (A₀ i))
    {K ε : ℝ} (hε : 0 ≤ ε)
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
    (hput : ∀ i, column.comp (parameterCut L.parameter i) =
      (nativeFibreMerge p (a i) (B i)).comp (L.column i))
    (hcut : ∀ i, (L.column i).comp (parameterCut L.parameter i) =
      (nativeFibreCut p (a i) (C i)).comp column)
    (hphase : ∀ i y, phase (nativeFibrePatch p (a i) (B i) (L.solve i y).1) = 0)
    (hrec : ∀ i x t, phase x = 0 →
      let u := nativeFibreSourceCut p (a i) (C i) x
      let r := parameterCut L.parameter i t
      L.solve i (L.D i u + L.column i r) = (u,r)) :
    Nonempty (JointCuts L phase (stripJetOperator 0 Q p A) column K ε) := by
  refine ⟨⟨fun i ↦ nativeFibreSourceCut p (a i) (C i),fun i ↦ nativeFibrePatch p (a i) (B i),
    fun i ↦ nativeFibreCut p (a i) (C i),fun i ↦ nativeFibreMerge p (a i) (B i),
    ?_,?_,?_,hput,hcut,hphase,hrec,?_,?_⟩⟩
  · simp only [nativeFibrePatch_comp_sourceCut]
    exact stripFibrePartition_source C B p 0 le_rfl hPartition
  · simp only [nativeFibreMerge_comp_cut]
    exact stripFibrePartition_target C B p hPartition
  · intro i
    exact ⟨(norm_nativeFibrePatch_le p (a i) (B i)).trans (hb i).1,
      (norm_nativeFibreCut_le p (a i) (C i)).trans (hb i).2⟩
  · intro i
    rw [hD i]
    exact norm_nativeFibre_spliceCommutator_le p (a i) (B i) A (A₀ i) hε (hf i)
  · intro i
    rw [hD i]
    exact norm_nativeFibre_cutCommutator_le p (a i) (C i) A (A₀ i) hε (hr i)


end JainFirst.Native.StripAnalysis
