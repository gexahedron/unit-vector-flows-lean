module

public import JainFirst.Unconditional.MovingEndInverse.Response
public import JainFirst.Unconditional.MovingEndInverse.TestInsert
public import JainFirst.Unconditional.MovingEndInverse.Local
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnResponse
import all JainFirst.Native.BlockF2WeightGauge

/-! A uniformly bounded signed inverse respecting the fixed physical slice after insertion. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2 JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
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

theorem signed_local_recovery (side : Bool)
    (v : StripW1p δ P 4) (ξ : Point → V)
    (hValue : (fun z ↦ (v.val z).1) =ᵐ[ν]
      fun z ↦ Real.exp (δ * |z.1|) • ξ z)
    (hξ : ContDiffOn ℝ ∞ ξ Floer.openStrip) (hδ : 0 ≤ δ) (K : InteriorPhaseTest V)
    (hOne : (∫ w, K.cutoff w * K.covector (ξ w)) = 1)
    (A : Symbol) (hA : ∀ᵐ z ∂ν, ∀ w : V, A z (0,w,0) = w)
    (hv : stripJetOperator δ P 4 A v = 0)
    (D : StripW1p 0 P 4 →L[ℝ] Y) (hD : D = stripJetOperator 0 P 4
      (stripDirectionalSymbol A (breakingSlope side δ)))
    (I : Y →L[ℝ] StripW1p 0 P 4) (hI : D.comp I = ContinuousLinearMap.id ℝ Y)
    (hfin : FiniteDimensional ℝ D.ker) (hdim : Module.finrank ℝ D.ker ≤ 1)
    :
    ∃ B > (0 : ℝ), ∀ᶠ R in atTop, ∀ (Q : Planes) (e : PhaseFrame V)
      (b : StripFibreMap (shiftedStripPlanes P (breakingShift side R)) Q)
      (cut : StripW1p 0 Q 4 →L[ℝ] StripW1p 0 P 4), (∀ z : Point, z + (breakingShift side R,0) ∈ tsupport K.cutoff →
        ∀ w, e.read z (b.toFun z w) = w) →
      let φ := pulledPhase (stripWeightGauge δ 0 Q 4)
        (e.test K hδ (breakingShift side R))
      let put := nativeFibrePatch 4 (breakingShift side R) b
      (∀ x, φ (put (cut x)) = φ x) → LocalRecovery D 0 0 φ put cut B := by
  let o := physicalDirectionalSource v (breakingSlope side δ) (abs_breakingSlope side hδ)
  have ho : D o = 0 := by
    rw [hD]
    exact signed_orbit v A hA hv _ (abs_breakingSlope side hδ)
  obtain ⟨C,hC,hc⟩ := scaled_inserted_phase_bound hδ K zero_le_one zero_le_one
  let B := (1 + 2 * (‖o‖ + 2 * ‖I‖) * C) * (2 * ‖I‖)
  refine ⟨B+1,by unfold B; positivity,?_⟩
  filter_upwards [signed_orbit_response side v ξ hValue hξ hδ K hOne] with R hr
  intro Q e b cut hp φ put hcut
  let a := breakingShift side R
  let U := shiftedStripPlanes P a
  obtain ⟨b₀,h₀,hn⟩ := exists_identity_strip U
  let idV := ContinuousLinearEquiv.refl ℝ V
  have he : ‖idV.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun w ↦ by simp [idV])
  let ψ := pulledPhase (stripWeightGauge δ 0 U 4) (K.sourceFunctional hδ a idV)
  let put₀ := nativeFibrePatch 4 a b₀
  have hs : φ.comp put = ψ.comp put₀ := by
    apply ContinuousLinearMap.ext
    intro w
    exact PhaseFrame.insert hδ K a e b hp b₀ h₀ w
  have ho' : φ (put o) = ψ (put₀ o) := DFunLike.congr_fun hs o
  obtain ⟨S,hS,hz,hl,hs⟩ := ordinary_solution D I hI hfin hdim o ho φ put cut hcut
    (Real.exp_pos _).ne' hC.le (by rw [hs]; exact hc P U a idV b₀ he hn)
    (by rw [ho']; exact hr U idV b₀ (fun z _ ↦ h₀ z))
  exact local_state D φ put cut S hS hz hl (hs.trans (le_add_of_nonneg_right zero_le_one))

end JainFirst.Native.StripAnalysis
