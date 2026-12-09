module

public import JainFirst.Unconditional.ContinuationActualIndex.StripSameLpPrincipalReadback
public import JainFirst.Unconditional.ContinuationActualIndex.ActualNativeCoefficientPairRate
public import JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection

/-! Compact principal transport for a given original weighted spatial state.
Both slots are computed from the actual native Cartesian pair. -/

@[expose] public noncomputable section

open Manifold MeasureTheory Metric Set
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationActualIndex

open Floer Analysis NativeInterface.V2 Native.StripAnalysis
  JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {E X A H Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace Y] [ChartedSpace H Y]

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "FeatureJet" => (X × (Point →L[ℝ] X))
local notation "RawJet" => (E × E × E)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
local instance : ProperSpace FeatureJet := FiniteDimensional.proper ℝ FeatureJet
local instance : ProperSpace E := FiniteDimensional.proper ℝ E

/-- The derivative of the original spatial section is the same completed
operator when its true native principal is read in the compact frame.
No new multiplier, potential regularity, or geometry is asserted here. -/
theorem nativeHeldSpatialDerivative_compactPrincipal_sameOperator
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
    (S : SpatialStripTube I (M := Y) δ planes)
    (q : X × E → A) (clock : X → Point)
    (J : Point × A → A →L[ℝ] A) (V : (HilbertParameters × Point) × A → A)
    (tag : HilbertParameters) (χ : Point → X) (bg : Point →ᵇ FeatureJet)
    (U : Set FeatureJet) (hU : IsOpen U)
    (M₀ : Lp (RawJet →L[ℝ] E) ∞ ν) (Jp : Point → E →L[ℝ] E) :
    let G (p : FeatureJet × E) := principal q clock J (tag, p)
    let F (p : FeatureJet × E) := zeroth q clock J V (tag, p)
    let N (z : Point) := nativeContinuationJetCoefficientPair q clock J V
      (tag, (χ z, fderivWithin ℝ χ Floer.closedStrip z), (0 : E))
    ∀ (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball (0 : E) S.radius))
      (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball (0 : E) S.radius)),
    let Ψ := S.spatialSection bg U hU G F hG hF
    let L := stripJetOperator δ planes 4 M₀
    HasFDerivAt Ψ L 0 →
    (∀ᵐ z ∂ν, ∀ j : RawJet, M₀ z j = j.2.1 + (N z).1 j.2.2 + (N z).2 j.1) →
    EqOn (fun z ↦ (N z).1) Jp Floer.closedStrip →
    fderiv ℝ Ψ 0 = L ∧
      ∀ᵐ z ∂ν, ∀ j : RawJet, M₀ z j = j.2.1 + Jp z j.2.2 + (N z).2 j.1 := by
  intro G F N hG hF Ψ L hD hM hP
  exact ⟨hD.fderiv, stripCRJetCoefficient_sameLp_principal_readback M₀ N Jp hM hP⟩

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.nativeHeldSpatialDerivative_compactPrincipal_sameOperator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nativeHeldSpatialDerivative_compactPrincipal_sameOperator

end JainFirst.Unconditional.ContinuationActualIndex
