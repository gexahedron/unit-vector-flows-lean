module
public import JainFirst.Unconditional.FixedContinuationInverse.Local

public import JainFirst.Unconditional.MovingEndInverse.Observation
public import JainFirst.Unconditional.MovingEndInverse.Plateau
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnResponse
import all JainFirst.Native.BlockF2WeightGauge

/-! Uniform recovery is required only on the tested translation vector. -/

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

def AlignedRecovery (side : Bool) (hδ : 0 ≤ δ) (K : InteriorPhaseTest V) (ξ χ : Point → V)
    (D : W[0,P] →L[ℝ] Y) : Prop :=
  ∀ H : ℝ, 0 ≤ H → ∃ B > (0 : ℝ), ∀ᶠ R in atTop,
    ∀ (Q : Planes) (e : V ≃ₗᵢ[ℝ] V) (a : ℝ)
      (b : StripFibreMap (shiftedStripPlanes P a) Q)
      (cut : W[0,Q] →L[ℝ] W[0,P]), a = breakingShift side (2*R) →
      ‖b.sourceMap 0 4‖ ≤ H →
      (∀ z : Point, z + (breakingShift side (2*R),0) ∈ tsupport K.cutoff →
        e (b.toFun z (ξ (z+(breakingShift side (2*R),0)))) = χ (z+(breakingShift side (2*R),0))) →
      let φ := pulledPhase (stripWeightGauge δ 0 Q 4)
        (K.sourceFunctional hδ (breakingShift side (2*R)) e.toContinuousLinearEquiv)
      let put := nativeFibrePatch 4 a b
      (∀ x, φ (put (cut x)) = φ x) → LocalRecovery D 0 0 φ put cut B

theorem fixed_vector_recovery (side : Bool)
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
    : AlignedRecovery side hδ K ξ χ D := by
  intro H hH
  obtain ⟨B,hB,h⟩ := fixed_vector_local side hH v ξ χ hValue hχ hδ K hOne A hA hv D hD I hI
    hfin hdim
  have ht : Tendsto (fun R : ℝ ↦ 2*R) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  refine ⟨B,hB,?_⟩
  filter_upwards [ht.eventually h] with R hR
  intro Q e a b cut ha
  subst a
  exact hR Q e b cut

end JainFirst.Native.StripAnalysis
