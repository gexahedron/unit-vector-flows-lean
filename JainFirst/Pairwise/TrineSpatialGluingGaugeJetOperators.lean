module

public import JainFirst.Pairwise.TrineSpatialGluingGaugeJetFields
public import JainFirst.Pairwise.TrineSpatialGluingGaugeFamilySource
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2FibreFieldTransport

/-!
# Fixed ambient operators for the genuine weighted source gauges

The ambient space is the original raw-jet Lp space in which every weighted
source was completed. Its multiplication operators depend continuously on
all three first-jet coefficients. Their restrictions agree exactly with
the chosen source equivalences, including both derivative slots.
-/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal Topology

namespace JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

open JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

local notation "Pt" => ℝ × ℝ
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Endo" => V →L[ℝ] V
local notation "Jet" => V × V × V
local notation "ν" => (volume.restrict JainFirst.Floer.openStrip : Measure Pt)

/-- The linear product-rule assembly of a value coefficient and its two
spatial derivatives. -/
@[expose] def gaugeJetAssembly : (Endo × Endo × Endo) →L[ℝ] (Jet →L[ℝ] Jet) :=
  let value := ContinuousLinearMap.fst ℝ V (V × V)
  let ds := (ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))
  let dt := (ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))
  let a := ContinuousLinearMap.fst ℝ Endo (Endo × Endo)
  let s := (ContinuousLinearMap.fst ℝ Endo Endo).comp
    (ContinuousLinearMap.snd ℝ Endo (Endo × Endo))
  let t := (ContinuousLinearMap.snd ℝ Endo Endo).comp
    (ContinuousLinearMap.snd ℝ Endo (Endo × Endo))
  let r (L : Jet →L[ℝ] V) := (ContinuousLinearMap.compL ℝ Jet V V).flip L
  let av := (r value).comp a
  let as := (r ds).comp a + (r value).comp s
  let dtMap := (r dt).comp a + (r value).comp t
  let e : ((Jet →L[ℝ] V) × (Jet →L[ℝ] V)) ≃ₗᵢ[ℝ] (Jet →L[ℝ] V × V) :=
    ContinuousLinearMap.prodₗᵢ ℝ
  let e' : ((Jet →L[ℝ] V) × (Jet →L[ℝ] V × V)) ≃ₗᵢ[ℝ] (Jet →L[ℝ] Jet) :=
    ContinuousLinearMap.prodₗᵢ ℝ
  e'.toContinuousLinearEquiv.toContinuousLinearMap.comp (av.prod (e.toContinuousLinearEquiv.toContinuousLinearMap.comp (as.prod dtMap)))

/-- The assembly retains all three original first-jet slots. -/
theorem gaugeJetAssembly_apply (A S T : Endo) (v : Jet) :
    gaugeJetAssembly (A,S,T) v = (A v.1, A v.2.1 + S v.1, A v.2.2 + T v.1) := rfl

/-- The diagonal coefficient acts in each of the three jet slots. -/
theorem gaugeJetAssembly_value (A : Endo) (v : Jet) :
    gaugeJetAssembly (A,0) v = (A v.1, A v.2.1, A v.2.2) := by
  simpa only [Prod.zero_eq_mk, zero_apply, add_zero] using gaugeJetAssembly_apply A 0 0 v

/-- Assemble the three bounded coefficient fields before taking L-infinity classes. -/
@[expose] def gaugeJetOperatorField (A S T : Pt →ᵇ Endo) : Pt →ᵇ (Jet →L[ℝ] Jet) :=
  gaugeJetAssembly.compLeftContinuousBounded Pt
    ((ContinuousLinearMap.inl ℝ Endo (Endo × Endo)).compLeftContinuousBounded Pt A +
      (ContinuousLinearMap.inr ℝ Endo (Endo × Endo)).compLeftContinuousBounded Pt
        ((ContinuousLinearMap.inl ℝ Endo Endo).compLeftContinuousBounded Pt S +
          (ContinuousLinearMap.inr ℝ Endo Endo).compLeftContinuousBounded Pt T))

/-- The assembled symbol is the exact product-rule operator. -/
theorem gaugeJetOperatorField_apply (A S T : Pt →ᵇ Endo) (z : Pt) (v : Jet) :
    gaugeJetOperatorField A S T z v =
      (A z v.1, A z v.2.1 + S z v.1, A z v.2.2 + T z v.1) := by
  simp [gaugeJetOperatorField, gaugeJetAssembly_apply, gaugeJetAssembly_value]

/-- Norm continuity of all first-jet coefficients implies norm continuity of
the assembled multiplication symbol. -/
theorem continuous_gaugeJetOperatorField {α : Type*} [TopologicalSpace α]
    (A S T : α → Pt →ᵇ Endo) (hA : Continuous A) (hS : Continuous S) (hT : Continuous T) :
    Continuous (fun a ↦ gaugeJetOperatorField (A a) (S a) (T a)) := by
  unfold gaugeJetOperatorField
  apply ((gaugeJetAssembly (V := V)).compLeftContinuousBounded Pt).continuous.comp
  exact (((ContinuousLinearMap.inl ℝ Endo (Endo × Endo)).compLeftContinuousBounded Pt).continuous.comp hA).add
    (((ContinuousLinearMap.inr ℝ Endo (Endo × Endo)).compLeftContinuousBounded Pt).continuous.comp
      ((((ContinuousLinearMap.inl ℝ Endo Endo).compLeftContinuousBounded Pt).continuous.comp hS).add
        (((ContinuousLinearMap.inr ℝ Endo Endo).compLeftContinuousBounded Pt).continuous.comp hT)))

/-- The continuous multiplication operator on the fixed original raw-jet space. -/
@[expose] def gaugeJetAmbientOperator (A S T : Pt →ᵇ Endo)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : Lp Jet p ν →L[ℝ] Lp Jet p ν :=
  Lp.operatorMultiplication p
    (BoundedContinuousFunction.toLpTop ν ℝ (gaugeJetOperatorField A S T))

/-- Its action is the literal product rule almost everywhere. -/
theorem gaugeJetAmbientOperator_ae (A S T : Pt →ᵇ Endo)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : Lp Jet p ν) :
    gaugeJetAmbientOperator A S T p x =ᵐ[ν] fun z ↦
      (A z (x z).1, A z (x z).2.1 + S z (x z).1, A z (x z).2.2 + T z (x z).1) := by
  filter_upwards [Lp.operatorMultiplication_ae
    (BoundedContinuousFunction.toLpTop ν ℝ (gaugeJetOperatorField A S T)) x,
    BoundedContinuousFunction.coeFn_toLpTop ν (𝕜 := ℝ) (gaugeJetOperatorField A S T)]
    with z hx hz
  change gaugeJetAmbientOperator A S T p x z = _ at hx
  rw [hx, hz, gaugeJetOperatorField_apply]

/-- The fixed ambient operators vary continuously in operator norm. -/
theorem continuous_gaugeJetAmbientOperator {α : Type*} [TopologicalSpace α]
    (A S T : α → Pt →ᵇ Endo) (hA : Continuous A) (hS : Continuous S) (hT : Continuous T)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Continuous (fun a ↦ gaugeJetAmbientOperator (A a) (S a) (T a) p) :=
  (Lp.operatorMultiplication p).continuous.comp
    ((BoundedContinuousFunction.toLpTop ν ℝ).continuous.comp
      (continuous_gaugeJetOperatorField A S T hA hS hT))

variable [CompleteSpace V]

/-- The ambient multiplication restricts exactly to the actual weighted source
equivalence. The source and target remain the original completed plane domains. -/
theorem WeightedSourceGauge.sourceEquiv_ambient
    {P Q : Bool → ℝ → Submodule ℝ V} (G : WeightedSourceGauge P Q)
    (A S T : Pt →ᵇ Endo)
    (hA : ∀ z, A z = G.forward.toFun z)
    (hS : ∀ z, S z = fderiv ℝ G.forward.toFun z (1,0))
    (hT : ∀ z, T z = fderiv ℝ G.forward.toFun z (0,1))
    (δ : ℝ) (hδ : 0 ≤ δ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (StripW1p δ Q p).subtypeL.comp (G.sourceEquiv δ hδ p).toContinuousLinearMap =
      (gaugeJetAmbientOperator A S T p).comp (StripW1p δ P p).subtypeL := by
  ext1 x
  apply Lp.ext
  filter_upwards [G.sourceEquiv_jet_ae δ hδ p x,
    gaugeJetAmbientOperator_ae A S T p x.val] with z hg ha
  change (G.sourceEquiv δ hδ p x).val z = gaugeJetAmbientOperator A S T p x.val z
  rw [hg, ha, hA, hS, hT]

/-- The same gauge with its two actual source maps interchanged. -/
@[expose] def WeightedSourceGauge.reverse
    {P Q : Bool → ℝ → Submodule ℝ V} (G : WeightedSourceGauge P Q) :
    WeightedSourceGauge Q P :=
  ⟨G.inverse, G.forward, G.forward_inverse, G.inverse_forward⟩

/-- Reversing the selected fibre gauge gives the inverse source equivalence. -/
theorem WeightedSourceGauge.reverse_sourceEquiv
    {P Q : Bool → ℝ → Submodule ℝ V} (G : WeightedSourceGauge P Q)
    (δ : ℝ) (hδ : 0 ≤ δ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    G.reverse.sourceEquiv δ hδ p = (G.sourceEquiv δ hδ p).symm := by
  ext x
  rfl

/-- The inverse ambient reader also restricts exactly to the actual weighted source. -/
theorem WeightedSourceGauge.sourceEquiv_symm_ambient
    {P Q : Bool → ℝ → Submodule ℝ V} (G : WeightedSourceGauge P Q)
    (A S T : Pt →ᵇ Endo)
    (hA : ∀ z, A z = G.inverse.toFun z)
    (hS : ∀ z, S z = fderiv ℝ G.inverse.toFun z (1,0))
    (hT : ∀ z, T z = fderiv ℝ G.inverse.toFun z (0,1))
    (δ : ℝ) (hδ : 0 ≤ δ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (StripW1p δ P p).subtypeL.comp (G.sourceEquiv δ hδ p).symm.toContinuousLinearMap =
      (gaugeJetAmbientOperator A S T p).comp (StripW1p δ Q p).subtypeL := by
  rw [← G.reverse_sourceEquiv δ hδ p]
  exact G.reverse.sourceEquiv_ambient A S T hA hS hT δ hδ p

/-- An identically unit fibre gauge induces the identity on the complete raw jets. -/
theorem WeightedSourceGauge.sourceEquiv_eq_refl
    {P : Bool → ℝ → Submodule ℝ V} (G : WeightedSourceGauge P P)
    (hG : G.forward.toFun = fun _ ↦ 1)
    (δ : ℝ) (hδ : 0 ≤ δ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    G.sourceEquiv δ hδ p = ContinuousLinearEquiv.refl ℝ (StripW1p δ P p) := by
  apply ContinuousLinearEquiv.ext
  funext x
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [G.sourceEquiv_jet_ae δ hδ p x] with z hz
  change (G.sourceEquiv δ hδ p x).val z = x.val z
  simpa [hG] using hz

end JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
