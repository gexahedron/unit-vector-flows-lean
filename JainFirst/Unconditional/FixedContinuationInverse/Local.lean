module
public import JainFirst.Unconditional.CompactEndInverse.Response

public import JainFirst.Unconditional.MovingEndInverse.Response
public import JainFirst.Unconditional.MovingEndInverse.TestInsert
public import JainFirst.Unconditional.MovingEndInverse.Local
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnResponse
import all JainFirst.Native.BlockF2WeightGauge

/-! A bound on the actual insertion suffices for controlling the slice inverse. -/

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

theorem fixed_vector_local (side : Bool) {H : ℝ} (hH : 0 ≤ H)
    (v : StripW1p δ P 4) (ξ χ : Point → V)
    (hValue : (fun z ↦ (v.val z).1) =ᵐ[ν]
      fun z ↦ Real.exp (δ * |z.1|) • ξ z)
    (hχ : ContDiffOn ℝ ∞ χ Floer.openStrip) (hδ : 0 ≤ δ) (K : InteriorPhaseTest V)
    (hOne : (∫ w, K.cutoff w * K.covector (χ w)) = 1)
    (A : Symbol) (hA : ∀ᵐ z ∂ν, ∀ w : V, A z (0,w,0) = w)
    (hv : stripJetOperator δ P 4 A v = 0)
    (D : StripW1p 0 P 4 →L[ℝ] Y) (hD : D = stripJetOperator 0 P 4
      (stripDirectionalSymbol A (breakingSlope side δ)))
    (I : Y →L[ℝ] StripW1p 0 P 4) (hI : D.comp I = ContinuousLinearMap.id ℝ Y)
    (hfin : FiniteDimensional ℝ D.ker) (hdim : Module.finrank ℝ D.ker ≤ 1)
    :
    ∃ B > (0 : ℝ), ∀ᶠ R in atTop, ∀ (Q : Planes) (e : V ≃ₗᵢ[ℝ] V)
      (b : StripFibreMap (shiftedStripPlanes P (breakingShift side R)) Q)
      (cut : StripW1p 0 Q 4 →L[ℝ] StripW1p 0 P 4), ‖b.sourceMap 0 4‖ ≤ H →
      (∀ z : Point, z + (breakingShift side R,0) ∈ tsupport K.cutoff →
        e (b.toFun z (ξ (z+(breakingShift side R,0)))) = χ (z+(breakingShift side R,0))) →
      let φ := pulledPhase (stripWeightGauge δ 0 Q 4)
        (K.sourceFunctional hδ (breakingShift side R) e.toContinuousLinearEquiv)
      let put := nativeFibrePatch 4 (breakingShift side R) b
      (∀ x, φ (put (cut x)) = φ x) → LocalRecovery D 0 0 φ put cut B := by
  let o := physicalDirectionalSource v (breakingSlope side δ) (abs_breakingSlope side hδ)
  have ho : D o = 0 := by
    rw [hD]
    exact signed_orbit v A hA hv _ (abs_breakingSlope side hδ)
  obtain ⟨C,hC,hc⟩ := scaled_inserted_phase_bound hδ K zero_le_one hH
  let B := (1 + 2 * (‖o‖ + 2 * ‖I‖) * C) * (2 * ‖I‖)
  refine ⟨B+1,by unfold B; positivity,?_⟩
  filter_upwards [compact_vector_response side v ξ χ hValue hχ hδ K hOne] with R hr
  intro Q e b cut hb hp φ put hcut
  let a := breakingShift side R
  let idV := e.toContinuousLinearEquiv
  have he : ‖idV.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun w ↦ by rw [one_mul]; exact (e.norm_map w).le)
  obtain ⟨S,hS,hz,hl,hs⟩ := ordinary_solution D I hI hfin hdim o ho φ put cut hcut
    (Real.exp_pos _).ne' hC.le (hc P Q a idV b he hb)
    (hr Q idV b hp)
  exact local_state D φ put cut S hS hz hl (hs.trans (le_add_of_nonneg_right zero_le_one))

end JainFirst.Native.StripAnalysis
