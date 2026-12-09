module

public import JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyContinuous
public import JainFirst.Pairwise.TrineSpatialGluingGaugeJetOperators

/-!
# Norm-continuous ambient readers for the chosen source family

The actual source equivalences are read in the original raw-jet completion.
The forward and reverse ambient operators preserve their exact restrictions,
and the chosen source equivalence is the identity at the reference parameter.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

open JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Pt" => ℝ × ℝ
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
local notation "ν" => (volume.restrict JainFirst.Floer.openStrip : Measure Pt)

namespace ContinuousWeightedSourceGaugeFamily

variable {α : Type*} [TopologicalSpace α] {P : α → Bool → ℝ → Submodule ℝ V} {a₀ : α}
    (G : ContinuousWeightedSourceGaugeFamily P a₀)

/-- The forward ambient operators act on the original raw-jet completion. -/
@[expose] def forwardAmbient (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a : G.neighborhood) : Lp (V × V × V) p ν →L[ℝ] Lp (V × V × V) p ν :=
  gaugeJetAmbientOperator (G.forwardField a) (G.longitudinalField a) (G.transverseField a) p

/-- The inverse ambient operators use the same fixed raw-jet completion. -/
@[expose] def inverseAmbient (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a : G.neighborhood) : Lp (V × V × V) p ν →L[ℝ] Lp (V × V × V) p ν :=
  gaugeJetAmbientOperator (G.inverseField a)
    (G.inverseLongitudinalField a) (G.inverseTransverseField a) p

omit [CompleteSpace V] in
/-- Both ambient operator families are continuous in operator norm. -/
theorem continuous_ambient (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Continuous (G.forwardAmbient p) ∧ Continuous (G.inverseAmbient p) :=
  ⟨continuous_gaugeJetAmbientOperator _ _ _ G.continuous_forward
    G.continuous_longitudinal G.continuous_transverse p,
   continuous_gaugeJetAmbientOperator _ _ _ G.continuous_inverse
    G.continuous_inverseLongitudinal G.continuous_inverseTransverse p⟩

/-- The ambient reader retains the actual source equivalence and the original weight. -/
theorem sourceEquiv_forwardAmbient (a : G.neighborhood)
    (δ : ℝ) (hδ : 0 ≤ δ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (StripW1p δ (P a.val) p).subtypeL.comp ((G.gauge a).sourceEquiv δ hδ p).toContinuousLinearMap =
      (G.forwardAmbient p a).comp (StripW1p δ (P a₀) p).subtypeL :=
  (G.gauge a).sourceEquiv_ambient _ _ _ (G.forward_apply a)
    (G.longitudinal_apply a) (G.transverse_apply a) δ hδ p

/-- The selected source equivalences, read in the original raw-jet completion,
are continuous in operator norm from the fixed reference source. -/
theorem continuous_sourceEquiv_reader
    (δ : ℝ) (hδ : 0 ≤ δ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Continuous (fun a : G.neighborhood ↦
      (StripW1p δ (P a.val) p).subtypeL.comp
        ((G.gauge a).sourceEquiv δ hδ p).toContinuousLinearMap) := by
  have hc : Continuous (fun a : G.neighborhood ↦
      (G.forwardAmbient p a).comp (StripW1p δ (P a₀) p).subtypeL) :=
    (G.continuous_ambient p).1.clm_comp
      (continuous_const (y := (StripW1p δ (P a₀) p).subtypeL))
  exact hc.congr (fun a ↦ (G.sourceEquiv_forwardAmbient a δ hδ p).symm)

/-- The inverse ambient reader retains the actual inverse source map. -/
theorem sourceEquiv_inverseAmbient (a : G.neighborhood)
    (δ : ℝ) (hδ : 0 ≤ δ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (StripW1p δ (P a₀) p).subtypeL.comp
        ((G.gauge a).sourceEquiv δ hδ p).symm.toContinuousLinearMap =
      (G.inverseAmbient p a).comp (StripW1p δ (P a.val) p).subtypeL :=
  (G.gauge a).sourceEquiv_symm_ambient _ _ _ (G.inverse_apply a)
    (G.inverseLongitudinal_apply a) (G.inverseTransverse_apply a) δ hδ p

/-- The selected source equivalence is the identity at the reference parameter. -/
theorem sourceEquiv_base (δ : ℝ) (hδ : 0 ≤ δ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (G.gauge ⟨a₀, G.base_mem⟩).sourceEquiv δ hδ p =
      ContinuousLinearEquiv.refl ℝ (StripW1p δ (P a₀) p) :=
  (G.gauge ⟨a₀, G.base_mem⟩).sourceEquiv_eq_refl G.base_forward δ hδ p

end ContinuousWeightedSourceGaugeFamily

end JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
