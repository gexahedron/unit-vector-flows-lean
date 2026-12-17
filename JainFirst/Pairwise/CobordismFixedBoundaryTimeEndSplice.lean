module

public import JainFirst.Native.StripAnalysis.StripTailModel
import all JainFirst.Native.StripAnalysis.StripTailModel
import all JainFirst.Native.StripAnalysis.JetOperatorCore

/-!
# Invertible extension of the actual transformed time-dependent tail

On the far half-strip retain the entire literal transformed symbol.
On the rest of the model strip use its genuine time-dependent limit.
The interpolation is a small bounded perturbation of that proven
native inverse; no principal coefficient defect is treated as compact.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.Pairwise

open Floer
open NativeInterface.V2
open Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Symbol" => ((V × V × V) →L[ℝ] V)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
set_option quotPrecheck false in
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The extension is exactly the actual transformed coefficient on the
far tail and exactly the literal parameterized limit on the inside. -/
def cobordismFixedBoundary_timeEndSplice (out : Bool) (R : ℝ)
    (A₀ A : Point → Symbol) (z : Point) : Symbol :=
  A₀ z + stripTailModelCutoff out R z • (A z - A₀ z)

/-- The whole far end of this model is the literal framed operator;
this is an exact equality on its raw jet slots. -/
theorem cobordismFixedBoundary_timeEndSplice_eq_actual (out : Bool) (R : ℝ)
    (A₀ A : Point → Symbol) {z : Point} (hz : R + 1 ≤ signedStripTailLength out z) :
    cobordismFixedBoundary_timeEndSplice out R A₀ A z = A z := by
  rw [cobordismFixedBoundary_timeEndSplice, stripTailModelCutoff,
    Real.smoothTransition.one_of_one_le (by linarith), one_smul]
  abel

variable [CompleteSpace V]

/-- A coefficient that is close to the (possibly nonautonomous) limiting
operator sufficiently far out has an invertible full native extension
at any weight at which the genuine limiting operator is invertible. -/
theorem exists_cobordismFixedBoundary_invertible_timeEndSplice
    (out : Bool) (start δ : ℝ) (P : Planes) (A₀ A : Point → Symbol)
    (A₀lp : Lp Symbol ∞ ν) (hA₀lp : (A₀lp : Point → Symbol) =ᵐ[ν] A₀)
    (hA₀ : ContinuousOn A₀ openStrip)
    (hA : ContinuousOn A {q | q ∈ openStrip ∧ start < signedStripTailLength out q})
    (hClose : ∀ ε > (0 : ℝ), ∃ L : ℝ, ∀ q ∈ openStrip,
      L < signedStripTailLength out q → ‖A q - A₀ q‖ ≤ ε)
    (hInv : (stripJetOperator δ P 4 A₀lp).IsInvertible) :
    ∃ R ≥ start + 1, ∃ model : Lp Symbol ∞ ν,
      (model : Point → Symbol) =ᵐ[ν] cobordismFixedBoundary_timeEndSplice out R A₀ A ∧
      (stripJetOperator δ P 4 model).IsInvertible := by
  let D₀ := stripJetOperator δ P 4 A₀lp
  let C := ‖D₀.inverse‖ + 1
  let ε := (2 * C)⁻¹
  have hC : 0 < C := by dsimp [C]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨L, hL⟩ := hClose ε hε
  let R := max (start + 1) L
  let χ := stripTailModelCutoff out R
  let Δ (z : Point) := χ z • (A z - A₀ z)
  have hLen := (contDiff_signedStripTailLength out).continuous
  have hχ := (contDiff_stripTailModelCutoff out R).continuous
  have hStrip : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hOpen : IsOpen {z | z ∈ openStrip ∧ start < signedStripTailLength out z} :=
    hStrip.inter (isOpen_lt continuous_const hLen)
  have hΔ : ContinuousOn Δ openStrip := by
    intro z hz
    by_cases h : start < signedStripTailLength out z
    · have hAj := hA.continuousAt (hOpen.mem_nhds ⟨hz, h⟩)
      have hA₀j := hA₀.continuousAt (hStrip.mem_nhds hz)
      exact (hχ.continuousAt.smul (hAj.sub hA₀j)).continuousWithinAt
    · have hzR : signedStripTailLength out z < R := by
        have hr : start + 1 ≤ R := le_max_left _ _
        linarith [le_of_not_gt h]
      have hZero : Δ =ᶠ[𝓝 z] (fun _ : Point ↦ (0 : Symbol)) := by
        filter_upwards [(isOpen_lt hLen continuous_const).mem_nhds hzR] with w hw
        have hwR : signedStripTailLength out w < R := hw
        simp [Δ, χ, stripTailModelCutoff, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hwR.le)]
      exact (continuousAt_congr hZero).2 continuousAt_const |>.continuousWithinAt
  have hBound : ∀ᵐ z ∂ν, ‖Δ z‖ ≤ ε := by
    filter_upwards [ae_restrict_mem hStrip.measurableSet] with z hz
    by_cases h : signedStripTailLength out z ≤ R
    · simpa [Δ, χ, stripTailModelCutoff, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)] using hε.le
    · have hLR : L < signedStripTailLength out z := (le_max_right _ _).trans_lt (lt_of_not_ge h)
      change ‖stripTailModelCutoff out R z • (A z - A₀ z)‖ ≤ ε
      rw [stripTailModelCutoff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans (hL z hz hLR)
  let hLp := memLp_top_of_bound (hΔ.aestronglyMeasurable hStrip.measurableSet) ε hBound
  let d := hLp.toLp Δ
  have hdn : ‖d‖ ≤ ε := by
    apply Lp.norm_top_le_of_ae_bound hε.le
    filter_upwards [hLp.coeFn_toLp, hBound] with z hz hb
    rwa [hz]
  let model := A₀lp + d
  have hmodel : (model : Point → Symbol) =ᵐ[ν] cobordismFixedBoundary_timeEndSplice out R A₀ A := by
    filter_upwards [Lp.coeFn_add A₀lp d, hA₀lp, hLp.coeFn_toLp] with z hz hbase hδ'
    rw [hz, Pi.add_apply, hbase, hδ']
    rfl
  have hSum : stripJetOperator δ P 4 model = D₀ + stripJetOperator δ P 4 d := by
    apply ContinuousLinearMap.ext
    intro x
    apply Lp.ext
    simp only [add_apply]
    filter_upwards [stripJetOperator_ae δ P 4 model x, stripJetOperator_ae δ P 4 A₀lp x,
      stripJetOperator_ae δ P 4 d x, Lp.coeFn_add (D₀ x) (stripJetOperator δ P 4 d x),
      Lp.coeFn_add A₀lp d] with z hm h0 hd hAdd hMAdd
    change D₀ x z = _ at h0
    change model z = _ at hMAdd
    rw [hm, hAdd, Pi.add_apply, h0, hd, hMAdd, Pi.add_apply, add_apply]
  have hSmall : ‖stripJetOperator δ P 4 model - D₀‖ ≤ ε := by
    have hCancel : D₀ + stripJetOperator δ P 4 d - D₀ = stripJetOperator δ P 4 d := by abel
    rw [hSum, hCancel]
    exact (norm_stripJetOperator_le δ P 4 d).trans hdn
  have hPert : C * ‖stripJetOperator δ P 4 model - D₀‖ < 1 := by
    refine (mul_le_mul_of_nonneg_left hSmall hC.le).trans_lt ?_
    have he : C * ε = 1 / 2 := by dsimp [ε]; field_simp
    rw [he]
    norm_num
  let : CompleteSpace (StripW1p δ P 4) := Submodule.topologicalClosure.completeSpace _
  have hInv₀ : D₀.IsInvertible := hInv
  exact ⟨R, le_max_left _ _, model, hmodel, hInv₀.of_mul_norm_sub_lt (by dsimp [C]; linarith) hPert⟩

end JainFirst.Pairwise
