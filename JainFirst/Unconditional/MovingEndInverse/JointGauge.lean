module

public import JainFirst.Unconditional.MovingEndInverse.Weighted
public import JainFirst.Unconditional.CompactCompositionInverse.Directional
public import JainFirst.Unconditional.RelativeContinuationFredholm.Compact
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnResponse
import all JainFirst.Native.BlockF2WeightGauge

/-! Index and inversion of the fixed-parameter member with just the length direction adjoined. -/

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


open JainFirst.Unconditional.ContinuationBreakingSlicedInverse
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Y" => StripLp (E := V) 4
local notation "W[" δ "," P "]" => StripW1p δ P 4

variable {P Q : Bool → ℝ → Submodule ℝ V} {δ : ℝ}

omit [CompleteSpace V] in
theorem member_joint_index (N : Symbol) (m : ℝ →L[ℝ] Y)
    (hf : (stripJetOperator δ P 4 N).IsFredholm) :
    ((stripJetOperator δ P 4 N).coprod m).IsFredholm ∧
    ((stripJetOperator δ P 4 N).coprod m).index = (stripJetOperator δ P 4 N).index + 1 := by
  refine ⟨hf.coprod_of_finiteDimensional m,?_⟩
  have := hf.finite_ker
  have := hf.finite_coker
  simpa using (stripJetOperator δ P 4 N).index_coprod m

omit [CompleteSpace V] in
theorem member_joint_model (N : Symbol) (m : ℝ →L[ℝ] Y)
    (hN : ∀ᵐ z ∂ν, ∀ w : V, N z (0,w,0) = w)
    (hf : (stripJetOperator δ P 4 N).IsFredholm)
    (hi : (stripJetOperator δ P 4 N).index = -1)
    (hon : Surjective ((stripJetOperator δ P 4 N).coprod m)) :
    ((stripJetOperator 0 P 4 (stripSmoothWeightSpliceSymbol N δ)).coprod
      ((stripWeightTargetGauge (V := V) δ 4).toContinuousLinearMap.comp m)).IsInvertible := by
  let G := stripWeightGauge δ 0 P 4
  let T := stripWeightTargetGauge (V := V) δ 4
  let D := stripJetOperator 0 P 4 (stripSmoothWeightSpliceSymbol N δ)
  let L := (stripJetOperator δ P 4 N).coprod m
  obtain ⟨hF,hI⟩ := member_joint_index N m hf
  have h₀ : L.index = 0 := by rw [show L.index = _ from hI,hi]; norm_num
  have h : L.IsInvertible := ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.mpr
    ⟨hF,L.bijective_of_surjective_of_index_eq_zero hF.finite_ker hon h₀⟩
  obtain ⟨e,he⟩ := h
  have hg := stripJetOperator_smoothWeightSplice_gauge P 4 N δ hN
  refine ⟨(G.symm.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans (e.trans T),?_⟩
  apply ContinuousLinearMap.ext
  rintro ⟨x,t⟩
  have ht := DFunLike.congr_fun hg (G.symm x)
  change D (G (G.symm x)) = T (stripJetOperator δ P 4 N (G.symm x)) at ht
  rw [G.apply_symm_apply] at ht
  change T (e.toContinuousLinearMap (G.symm x,t)) = D x + T (m t)
  rw [he]
  change T (stripJetOperator δ P 4 N (G.symm x) + m t) = _
  rw [map_add,ht]

end JainFirst.Native.StripAnalysis
