module

public import JainFirst.Native.StripAnalysis.StripDirectionalRetainedIndex
public import JainFirst.Native.StripAnalysis.StripSmoothWeightSplice

/-! Inversion at every slope in the original spectral window of an index-zero, regular component. -/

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

local instance compositionDirectionalFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

theorem directional_inverse_of_index_zero [FiniteDimensional ℝ V]
    (P : Planes) (N : Symbol) {δ : ℝ} (hδ : 0 ≤ δ)
    (hN : ∀ᵐ z ∂ν, ∀ w : V, N z (0,w,0) = w)
    (hInd : (stripJetOperator δ P 4 N).index = 0)
    (hD : ∀ a : ℝ, |a| ≤ δ →
      (stripJetOperator 0 P 4 (stripDirectionalSymbol N a)).IsFredholm ∧
      ∃ Q : StripLp (E := V) 4 →L[ℝ] StripW1p 0 P 4,
        (stripJetOperator 0 P 4 (stripDirectionalSymbol N a)).comp Q =
          ContinuousLinearMap.id ℝ _)
    (a : ℝ) (ha : |a| ≤ δ) :
    (stripJetOperator 0 P 4 (stripDirectionalSymbol N a)).IsInvertible := by
  let L := stripJetOperator 0 P 4 (stripDirectionalSymbol N a)
  have hi : L.index = 0 :=
    (directional_index_eq_growing_of_full_slope_interval P N hδ hN hD a ha).trans hInd
  obtain ⟨hf,Q,hQ⟩ := hD a ha
  have hs : Surjective L := fun y ↦ ⟨Q y,DFunLike.congr_fun hQ y⟩
  exact ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.mpr
    ⟨hf,L.bijective_of_surjective_of_index_eq_zero hf.finite_ker hs hi⟩

omit [CompleteSpace V] in
theorem directional_longitudinal (N : Symbol) (a : ℝ)
    (hN : ∀ᵐ z ∂ν, ∀ w : V, N z (0,w,0) = w) :
    ∀ᵐ z ∂ν, ∀ w : V, stripDirectionalSymbol N a z (0,w,0) = w := by
  filter_upwards [stripDirectionalSymbol_ae N a,hN] with z hz hn w
  rw [hz,hn,smul_zero,sub_zero]

omit [CompleteSpace V] in
theorem stationary_weighted_model (P : Planes) (N : Symbol) (δ : ℝ)
    (hN : ∀ᵐ z ∂ν, ∀ w : V, N z (0,w,0) = w)
    (h : (stripJetOperator δ P 4 N).IsInvertible) :
    (stripJetOperator 0 P 4 (stripSmoothWeightSpliceSymbol N δ)).IsInvertible := by
  let G := stripWeightGauge δ 0 P 4
  let T := stripWeightTargetGauge (V := V) δ 4
  let D := stripJetOperator 0 P 4 (stripSmoothWeightSpliceSymbol N δ)
  obtain ⟨e,he⟩ := h
  have hg := stripJetOperator_smoothWeightSplice_gauge P 4 N δ hN
  rw [← he] at hg
  refine ⟨G.symm.trans (e.trans T),?_⟩
  apply ContinuousLinearMap.ext
  intro y
  have ht := DFunLike.congr_fun hg (G.symm y)
  change D (G (G.symm y)) = T (e (G.symm y)) at ht
  rw [G.apply_symm_apply] at ht
  exact ht.symm

end JainFirst.Native.StripAnalysis
