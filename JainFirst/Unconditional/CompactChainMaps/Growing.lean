module

public import JainFirst.Unconditional.CompactCompositionInverse.Directional

/-! Recover the growing-weight inverse at the chosen parameter from the full interval of directional inverses. -/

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

local instance physicalDirectionalFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

theorem growing_inverse_of_directional [FiniteDimensional ℝ V]
    (P : Planes) (N : Symbol) {δ : ℝ} (hδ : 0 ≤ δ)
    (hN : ∀ᵐ z ∂ν, ∀ w : V, N z (0,w,0) = w)
    (hInd : (stripJetOperator δ P 4 N).index = 0)
    (hD : ∀ a : ℝ, |a| ≤ δ →
      (stripJetOperator 0 P 4 (stripDirectionalSymbol N a)).IsInvertible) :
    (stripJetOperator δ P 4 N).IsInvertible := by
  have hf : (stripJetOperator δ P 4 N).IsFredholm := by
    refine stripGrowing_isFredholm_of_full_slope_interval P N hδ hN ?_ hδ le_rfl
    intro a ha
    have H := hD a ha
    refine ⟨(ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.mp H).1,?_⟩
    obtain ⟨e,he⟩ := H
    exact ⟨e.symm.toContinuousLinearMap,by rw [← he]; exact ContinuousLinearMap.ext e.apply_symm_apply⟩
  refine hf.isInvertible_of_injective_of_index_eq_zero ?_ hInd
  have h₀ : |(0 : ℝ)| ≤ δ - 0 := by simpa using hδ
  have hh := stripJetOperator_directional δ 0 0 h₀ P 4 N hN
  have hI := (ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.mp
    (hD 0 (by simpa using hδ))).2.1
  intro x y he
  apply stripDirectionalSource_injective δ 0 0 h₀ P 4
  apply hI
  exact (DFunLike.congr_fun hh x).trans
    ((congrArg (stripDirectionalTarget δ 0 0 h₀ 4) he).trans
      (DFunLike.congr_fun hh y).symm)

end JainFirst.Native.StripAnalysis
