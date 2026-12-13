module

public import JainFirst.Unconditional.FixedContinuationInverse.Three
public import JainFirst.Unconditional.FixedContinuationInverse.Native
public import JainFirst.Unconditional.MovingEndInverse.Weighted
public import JainFirst.Unconditional.MovingEndInverse.Cutoffs
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnResponse
import all JainFirst.Native.BlockF2WeightGauge

/-! Uniform inversion at the original weight with the test on the translated orbit. -/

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
  JainFirst.Unconditional.FixedContinuationInverse


open JainFirst.Unconditional.ContinuationBreakingSlicedInverse
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Y" => StripLp (E := V) 4
local notation "W[" δ "," P "]" => StripW1p δ P 4

variable {P Q : Bool → ℝ → Submodule ℝ V} {δ : ℝ}

/-- The parameter R in the families is the half-distance. The actual
autonomous component is at a signed distance of 2R from the member. -/
theorem fixed_end_inverse [FiniteDimensional ℝ V] (ξ χ : Point → V) (side : Bool) (hδ : 0 ≤ δ)
    (Q : ℝ → Planes) (S : ℝ → Symbol)
    (hS : ∀ R, ∀ᵐ z ∂ν, ∀ w : V, S R z (0,w,0) = w)
    (K : InteriorPhaseTest V) (e : ℝ → V ≃ₗᵢ[ℝ] V)
    (X : Fin 3 → Planes) (A : Fin 3 → Symbol)
    (C : ∀ i, SplicePatch 0 (fun R ↦ shiftedStripPlanes (Q R) (breakingCenter side R))
      (fun R ↦ centeredSymbol (S R) δ (breakingCenter side R)) (X i) (A i) i)
    (hA : ∀ i, ∀ᵐ z ∂ν, ∀ w : V, A i z (0,w,0) = w)
    (hv : AlignedRecovery side hδ K ξ χ
      (stripJetOperator 0 (X (outerIndex side)) 4 (A (outerIndex side))))
    (hs : (stripJetOperator 0 (X 1) 4 (A 1)).IsInvertible)
    (hw : (stripJetOperator 0 (X (outerIndex (!side))) 4 (A (outerIndex (!side)))).IsInvertible)
    (hplate : ∀ᶠ R in atTop, ∀ z : Point, z + (breakingShift side (2*R),0) ∈ tsupport K.cutoff →
      e R ((C (outerIndex side)).toWhole R (z+(-breakingCenter side R,0))
        (ξ (z+(breakingShift side (2*R),0)))) = χ (z+(breakingShift side (2*R),0))) :
    ∃ B > (0 : ℝ), ∀ᶠ R in atTop,
      HasFixedInverse (K.sourceFunctional hδ (breakingShift side (2*R)) (e R).toContinuousLinearEquiv)
        (stripJetOperator δ (Q R) 4 (S R)) B := by
  let c := breakingCenter side
  let a := breakingOffsets side
  let D (i : Fin 3) := stripJetOperator 0 (X i) 4 (A i)
  obtain ⟨B₀,B₁,_,_,hcut⟩ :=
    shifted_splice_cutoffs δ Q S hS c a (breakingOffsets_sum side) X A C hA
  let H := max 1 (max B₀ B₁)
  have hn : 0 ≤ H := zero_le_one.trans (le_max_left _ _)
  obtain ⟨u,hu,hU⟩ := fixed_recoveries side hn ξ χ hδ K X D hv hs hw
  let N := ∑ i, u i * H
  have hN : 0 ≤ N := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hu i) hn
  let ε := (1 / 2 : ℝ) / (N + 1)
  have hε : 0 < ε := by unfold ε; positivity
  have hsmall : ε * N ≤ 1 / 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.le) ?_
    unfold ε
    rw [div_mul_cancel₀ _ (by positivity)]
  let B := Real.exp |δ| * (1+|δ|)
  have ht : ‖(stripWeightTargetGauge (V := V) δ 4).toContinuousLinearMap‖ ≤ Real.exp |δ| :=
    norm_stripWeightTargetGauge_le δ 4
  have hb : 0 < B := by unfold B; positivity
  refine ⟨B * ((2 * (H * N)) * Real.exp |δ|) + 1,by positivity,?_⟩
  filter_upwards [hcut ε hε,hU,hplate] with R hc hr hp
  let G := stripWeightGauge δ 0 (Q R) 4
  have hg : ‖G.symm.toContinuousLinearMap‖ ≤ B := by
    change ‖(stripWeightGauge 0 δ (Q R) 4).toContinuousLinearMap‖ ≤ _
    simpa only [zero_sub,abs_neg] using norm_stripWeightGauge_le 0 δ (Q R) 4
  obtain ⟨b,d,hb',_,hpart,hbd,hf,hrev⟩ := hc
  have hfix := native_fixed_splice 4 X (Q R) (a R) (stripSmoothWeightSpliceSymbol (S R) δ)
    A _ hn hε.le b d hpart (fun i ↦
      ⟨(hbd i).1.trans ((le_max_left _ _).trans (le_max_right _ _)),
       (hbd i).2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩) hf hrev u
    (hr (Q R) (e R) b d (fun i ↦ (C i).toWhole R) hb' hpart hp
      ((hbd _).1.trans ((le_max_left _ _).trans (le_max_right _ _)))) hsmall
  obtain ⟨f,hf',hm⟩ := gauge_fixed G (stripWeightTargetGauge (V := V) δ 4)
    (K.sourceFunctional hδ (breakingShift side (2*R)) (e R).toContinuousLinearEquiv) _ _
    (stripJetOperator_smoothWeightSplice_gauge (Q R) 4 (S R) δ (hS R)) hg ht hfix
  exact ⟨f,hf',hm.trans (le_add_of_nonneg_right zero_le_one)⟩

end JainFirst.Native.StripAnalysis
