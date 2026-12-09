module

public import JainFirst.Pairwise.ScalarGaugeField
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

@[expose] public section

/-!
# Scalar gauge equivalences on literal closed spans of strip jets

The operator acts on actual `Lp` functions by the proved first-jet field.
Its source is the closed span of the displayed smooth compactly supported
weighted strip jets. All core preservation is proved by the product rule.
No weak-value-reader injectivity or elliptic regularity theorem is used.
-/

noncomputable section

open Set Filter Function MeasureTheory
open scoped ContDiff ENNReal Topology

namespace JainFirst.Simplification13

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

section ClosedSpan

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mapsTo_closedSpan_of_mapsTo_core (A : E →L[ℝ] E) (C : Set E)
    (hC : MapsTo A C C) :
    MapsTo A (Submodule.span ℝ C).topologicalClosure
      (Submodule.span ℝ C).topologicalClosure := by
  let S := (Submodule.span ℝ C).topologicalClosure
  have hclosed : IsClosed (S.comap A.toLinearMap : Set E) :=
    (Submodule.isClosed_topologicalClosure _).preimage A.continuous
  have hspan : Submodule.span ℝ C ≤ S.comap A.toLinearMap := by
    apply Submodule.span_le.mpr
    intro x hx
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (hC hx))
  exact Submodule.topologicalClosure_minimal _ hspan hclosed

/-- Restriction to a closed span uses only continuity and preservation of the
displayed core by the equivalence and its inverse. -/
def closedSpanEquiv (e : E ≃L[ℝ] E) (C : Set E)
    (hC : MapsTo e C C) (hCi : MapsTo e.symm C C) :
    (Submodule.span ℝ C).topologicalClosure ≃L[ℝ]
      (Submodule.span ℝ C).topologicalClosure :=
  ContinuousLinearEquiv.equivOfInverse
    (e.toContinuousLinearMap.restrict (mapsTo_closedSpan_of_mapsTo_core _ C hC))
    (e.symm.toContinuousLinearMap.restrict (mapsTo_closedSpan_of_mapsTo_core _ C hCi))
    (fun x ↦ Subtype.ext (e.symm_apply_apply x))
    (fun x ↦ Subtype.ext (e.apply_symm_apply x))

theorem closedSpanEquiv_coe (e : E ≃L[ℝ] E) (C : Set E)
    (hC : MapsTo e C C) (hCi : MapsTo e.symm C C)
    (x : (Submodule.span ℝ C).topologicalClosure) :
    (closedSpanEquiv e C hC hCi x : E) = e x := rfl

end ClosedSpan

section LpFields

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure GaugePoint}

/-- The standard Holder continuous bilinear map, specialized to pointwise
application of an essentially bounded linear-map field. -/
def fieldMultiply {A : GaugePoint → E →L[ℝ] F} (hA : MemLp A ∞ μ) :
    Lp E p μ →L[ℝ] Lp F p μ :=
  (ContinuousLinearMap.id ℝ (E →L[ℝ] F)).holderL μ ∞ p p (hA.toLp A)

theorem fieldMultiply_ae {A : GaugePoint → E →L[ℝ] F} (hA : MemLp A ∞ μ)
    (x : Lp E p μ) : fieldMultiply hA x =ᵐ[μ] fun z ↦ A z (x z) := by
  have h := (ContinuousLinearMap.id ℝ (E →L[ℝ] F)).coeFn_holder
    (r := p) (hA.toLp A) x
  filter_upwards [h, hA.coeFn_toLp] with z hz hAz
  simpa only [fieldMultiply, ContinuousLinearMap.holderL_apply_apply,
    ContinuousLinearMap.id_apply, hAz] using hz

theorem fieldMultiply_inverse {A B : GaugePoint → E →L[ℝ] E}
    (hA : MemLp A ∞ μ) (hB : MemLp B ∞ μ)
    (hBA : ∀ z v, B z (A z v) = v) :
    LeftInverse (fieldMultiply (p := p) hB) (fieldMultiply (p := p) hA) := by
  intro x
  apply Lp.ext
  filter_upwards [fieldMultiply_ae hB (fieldMultiply hA x), fieldMultiply_ae hA x]
    with z hBz hAz
  rw [hBz, hAz, hBA]

def fieldMultiplyEquiv {A B : GaugePoint → E →L[ℝ] E}
    (hA : MemLp A ∞ μ) (hB : MemLp B ∞ μ)
    (hBA : ∀ z v, B z (A z v) = v) (hAB : ∀ z v, A z (B z v) = v) :
    Lp E p μ ≃L[ℝ] Lp E p μ :=
  ContinuousLinearEquiv.equivOfInverse (fieldMultiply hA) (fieldMultiply hB)
    (fieldMultiply_inverse hA hB hBA) (fieldMultiply_inverse hB hA hAB)

end LpFields

abbrev gaugeOpenStrip : Set GaugePoint := {z | z.2 ∈ Ioo (0 : ℝ) 1}
abbrev gaugeClosedStrip : Set GaugePoint := {z | z.2 ∈ Icc (0 : ℝ) 1}
abbrev gaugeStripMeasure : Measure GaugePoint := volume.restrict gaugeOpenStrip

theorem gaugeClosedStrip_mem_nhds {z : GaugePoint} (hz : z ∈ gaugeOpenStrip) :
    gaugeClosedStrip ∈ 𝓝 z :=
  (continuous_snd.tendsto z) (Icc_mem_nhds hz.1 hz.2)

theorem gaugeOpenStrip_ae : ∀ᵐ z ∂gaugeStripMeasure, z ∈ gaugeOpenStrip :=
  ae_restrict_mem ((isOpen_Ioo.preimage continuous_snd).measurableSet)

/-- The literal native weighted raw-jet formula, with the two ordinary strip
boundary sides and the genuine derivatives within their closed strip. -/
def weightedRawJet (δ : ℝ) (u : GaugePoint → ℂ) (z : GaugePoint) : GaugeJet :=
  Real.exp (δ * |z.1|) • (u z,
    fderivWithin ℝ u gaugeClosedStrip z (1, 0),
    fderivWithin ℝ u gaugeClosedStrip z (0, 1))

/-- This is the explicit defining set of the native smooth strip core. It
contains actual `Lp` equivalence classes of weighted first jets. -/
def boundaryCore (δ : ℝ) (P : Bool → ℝ → Submodule ℝ ℂ) (p : ℝ≥0∞) :
    Set (Lp GaugeJet p gaugeStripMeasure) :=
  {v | ∃ u : GaugePoint → ℂ, ContDiffOn ℝ ∞ u gaugeClosedStrip ∧
    HasCompactSupport u ∧ (∀ s, u (s, 0) ∈ P false s ∧ u (s, 1) ∈ P true s) ∧
    (v : GaugePoint → GaugeJet) =ᵐ[gaugeStripMeasure] weightedRawJet δ u}

theorem weightedRawJet_product_rule {f : ℝ → ℝ} {u : GaugePoint → ℂ}
    (hf : ContDiff ℝ ∞ f) (hu : ContDiffOn ℝ ∞ u gaugeClosedStrip)
    (δ : ℝ) {z : GaugePoint} (hz : z ∈ gaugeOpenStrip) :
    weightedRawJet δ (fun w ↦ scalarField f w (u w)) z =
      fibreJet (scalarField f) z (weightedRawJet δ u z) := by
  have hn := gaugeClosedStrip_mem_nhds hz
  have hud : DifferentiableAt ℝ u z :=
    ((hu z (mem_of_mem_nhds hn)).contDiffAt hn).differentiableAt (by simp)
  have hfd : DifferentiableAt ℝ f z.1 := hf.differentiable (by simp) z.1
  simpa only [weightedRawJet, fderivWithin_of_mem_nhds hn, ordinaryJet] using
    fibreJet_weighted_product_rule hfd hud (Real.exp (δ * |z.1|))

/-- Core preservation is derived from the genuine product rule, smoothness,
compact support and real scalar preservation of each boundary subspace. -/
theorem fieldMultiply_maps_boundaryCore {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hJ : MemLp (fibreJet (scalarField f)) ∞ gaugeStripMeasure)
    (δ : ℝ) (P : Bool → ℝ → Submodule ℝ ℂ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    MapsTo (fieldMultiply (p := p) hJ) (boundaryCore δ P p) (boundaryCore δ P p) := by
  intro x hx
  obtain ⟨u, hu, huc, huP, hxu⟩ := hx
  refine ⟨(fun z ↦ scalarField f z (u z)), (scalarField_contDiff hf).contDiffOn.clm_apply hu,
    ?_, ?_, ?_⟩
  · exact huc.of_isClosed_subset isClosed_closure (closure_mono <| by
      intro z hz hz'
      exact hz (by simp only [hz', map_zero]))
  · intro s
    exact ⟨scalarField_maps_subspace f (s, 0) (P false s) (huP s).1,
      scalarField_maps_subspace f (s, 1) (P true s) (huP s).2⟩
  · filter_upwards [fieldMultiply_ae hJ x, hxu, gaugeOpenStrip_ae] with z hL hz hzopen
    rw [hL, hz, weightedRawJet_product_rule hf hu δ hzopen]

def crossingGaugeLpJetEquiv {q : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hq : ContDiff ℝ ∞ q) (hb : ∀ s, |q s| ≤ a)
    (hl : ∀ s ≤ -1, q s = -a) (hr : ∀ s ≥ 1, q s = a)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp GaugeJet p gaugeStripMeasure ≃L[ℝ] Lp GaugeJet p gaugeStripMeasure :=
  fieldMultiplyEquiv
    (crossingGauge_fibreJet_memLp ha hq hb hl hr gaugeStripMeasure).1
    (crossingGauge_fibreJet_memLp ha hq hb hl hr gaugeStripMeasure).2
    (crossingGauge_fibreJets_inverse hq.continuous a)
    (crossingGauge_fibreJets_inverse_right hq.continuous a)

theorem crossingGaugeLpJetEquiv_maps_core {q : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hq : ContDiff ℝ ∞ q) (hb : ∀ s, |q s| ≤ a)
    (hl : ∀ s ≤ -1, q s = -a) (hr : ∀ s ≥ 1, q s = a)
    (δ : ℝ) (P : Bool → ℝ → Submodule ℝ ℂ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    MapsTo (crossingGaugeLpJetEquiv ha hq hb hl hr p)
        (boundaryCore δ P p) (boundaryCore δ P p) ∧
      MapsTo (crossingGaugeLpJetEquiv ha hq hb hl hr p).symm
        (boundaryCore δ P p) (boundaryCore δ P p) := by
  exact ⟨fieldMultiply_maps_boundaryCore (crossingGauge_contDiff hq a)
      (crossingGauge_fibreJet_memLp ha hq hb hl hr gaugeStripMeasure).1 δ P p,
    fieldMultiply_maps_boundaryCore (crossingGauge_inv_contDiff hq a)
      (crossingGauge_fibreJet_memLp ha hq hb hl hr gaugeStripMeasure).2 δ P p⟩

/-- The actual completed source equivalence on the closed span of smooth
weighted strip jets. It works for every real weight and all p >= 1. -/
def crossingGaugeCompletedEquiv {q : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hq : ContDiff ℝ ∞ q) (hb : ∀ s, |q s| ≤ a)
    (hl : ∀ s ≤ -1, q s = -a) (hr : ∀ s ≥ 1, q s = a)
    (δ : ℝ) (P : Bool → ℝ → Submodule ℝ ℂ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (Submodule.span ℝ (boundaryCore δ P p)).topologicalClosure ≃L[ℝ]
      (Submodule.span ℝ (boundaryCore δ P p)).topologicalClosure :=
  closedSpanEquiv (crossingGaugeLpJetEquiv ha hq hb hl hr p) (boundaryCore δ P p)
    (crossingGaugeLpJetEquiv_maps_core ha hq hb hl hr δ P p).1
    (crossingGaugeLpJetEquiv_maps_core ha hq hb hl hr δ P p).2

theorem crossingGaugeCompletedEquiv_ae {q : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hq : ContDiff ℝ ∞ q) (hb : ∀ s, |q s| ≤ a)
    (hl : ∀ s ≤ -1, q s = -a) (hr : ∀ s ≥ 1, q s = a)
    (δ : ℝ) (P : Bool → ℝ → Submodule ℝ ℂ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : (Submodule.span ℝ (boundaryCore δ P p)).topologicalClosure) :
    ((crossingGaugeCompletedEquiv ha hq hb hl hr δ P p x).val : GaugePoint → GaugeJet)
      =ᵐ[gaugeStripMeasure] fun z ↦ fibreJet (scalarField (crossingGauge a q)) z (x.val z) :=
  fieldMultiply_ae _ _

/-- The theorem can be attached directly to a pre-existing source core using
its defining equality. The equality is purely definitional in the native API;
no analytic preservation assumption is left to the caller. -/
def crossingGaugeCompletedEquiv_of_core_eq {q : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hq : ContDiff ℝ ∞ q) (hb : ∀ s, |q s| ≤ a)
    (hl : ∀ s ≤ -1, q s = -a) (hr : ∀ s ≥ 1, q s = a)
    (δ : ℝ) (P : Bool → ℝ → Submodule ℝ ℂ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (C : Set (Lp GaugeJet p gaugeStripMeasure))
    (hC : C = boundaryCore δ P p) :
    (Submodule.span ℝ C).topologicalClosure ≃L[ℝ]
      (Submodule.span ℝ C).topologicalClosure := by
  subst C
  exact crossingGaugeCompletedEquiv ha hq hb hl hr δ P p

def crCoefficient (c : ℝ → ℝ) (z : GaugePoint) : GaugeJet →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)) +
  Complex.I • ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp
    (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))) +
  c z.1 • ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)

theorem crCoefficient_apply (c : ℝ → ℝ) (z : GaugePoint) (v : GaugeJet) :
    crCoefficient c z v = scalarCRJet (c z.1) v := by
  simp [crCoefficient, scalarCRJet, Complex.real_smul]

theorem crCoefficient_norm_le (c : ℝ → ℝ) (z : GaugePoint) :
    ‖crCoefficient c z‖ ≤ 2 + |c z.1| := by
  let ds := (ContinuousLinearMap.fst ℝ ℂ ℂ).comp
    (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))
  let dt := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp
    (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))
  let value := ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)
  have hs : ‖ds‖ ≤ 1 :=
    ((ContinuousLinearMap.fst ℝ ℂ ℂ).opNorm_comp_le _).trans (by simp)
  have ht : ‖dt‖ ≤ 1 :=
    ((ContinuousLinearMap.snd ℝ ℂ ℂ).opNorm_comp_le _).trans (by simp)
  change ‖ds + Complex.I • dt + c z.1 • value‖ ≤ _
  calc
    _ ≤ (‖ds‖ + ‖Complex.I • dt‖) + ‖c z.1 • value‖ := by
      have h1 := norm_add_le (ds + Complex.I • dt) (c z.1 • value)
      have h2 := norm_add_le ds (Complex.I • dt)
      linarith
    _ ≤ 2 + |c z.1| := by
      simp only [norm_smul, Complex.norm_I, one_mul, Real.norm_eq_abs]
      have hv : ‖value‖ = 1 := ContinuousLinearMap.norm_fst ℝ ℂ (ℂ × ℂ)
      rw [hv, mul_one]
      linarith

theorem crCoefficient_memLp {c : ℝ → ℝ} (hc : Continuous c)
    {C : ℝ} (hb : ∀ s, |c s| ≤ C) (μ : Measure GaugePoint) :
    MemLp (crCoefficient c) ∞ μ := by
  have hcont : Continuous (crCoefficient c) := by
    unfold crCoefficient
    exact continuous_const.add ((hc.comp continuous_fst).smul continuous_const)
  apply memLp_top_of_bound hcont.aestronglyMeasurable (2 + C)
  exact Filter.Eventually.of_forall fun z ↦
    (crCoefficient_norm_le c z).trans (by linarith [hb z.1])

def balancedPotential (a : ℝ) (s : ℝ) : ℝ := a * Real.tanh (a * s)

theorem balancedPotential_continuous (a : ℝ) : Continuous (balancedPotential a) := by
  have hc : ContDiff ℝ ∞ (fun s : ℝ ↦ Real.sinh (a * s) / Real.cosh (a * s)) :=
    ((contDiff_const.mul contDiff_id).sinh).div
      ((contDiff_const.mul contDiff_id).cosh) (fun s ↦ (Real.cosh_pos (a * s)).ne')
  have heq : balancedPotential a =
      fun s : ℝ ↦ a * (Real.sinh (a * s) / Real.cosh (a * s)) := by
    funext s
    exact congrArg (fun x : ℝ ↦ a * x) (Real.tanh_eq_sinh_div_cosh (a * s))
  rw [heq]
  exact continuous_const.mul hc.continuous

theorem balancedPotential_bound {a : ℝ} (ha : 0 ≤ a) (s : ℝ) :
    |balancedPotential a s| ≤ a := by
  rw [balancedPotential, abs_mul, abs_of_nonneg ha]
  nlinarith [Real.abs_tanh_lt_one (a * s)]

/-- The actual CR operator on the literal completed raw-jet source. -/
def completedCR (c : ℝ → ℝ) (hc : MemLp (crCoefficient c) ∞ gaugeStripMeasure)
    (δ : ℝ) (P : Bool → ℝ → Submodule ℝ ℂ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (Submodule.span ℝ (boundaryCore δ P p)).topologicalClosure →L[ℝ]
      Lp ℂ p gaugeStripMeasure :=
  (fieldMultiply hc).comp (Submodule.span ℝ (boundaryCore δ P p)).topologicalClosure.subtypeL

theorem completedCR_ae (c : ℝ → ℝ) (hc : MemLp (crCoefficient c) ∞ gaugeStripMeasure)
    (δ : ℝ) (P : Bool → ℝ → Submodule ℝ ℂ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : (Submodule.span ℝ (boundaryCore δ P p)).topologicalClosure) :
    completedCR c hc δ P p x =ᵐ[gaugeStripMeasure]
      fun z ↦ scalarCRJet (c z.1) (x.val z) := by
  filter_upwards [fieldMultiply_ae hc x.val] with z hz
  exact hz.trans (crCoefficient_apply c z (x.val z))

def crossingGaugeTargetEquiv {q : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hq : ContDiff ℝ ∞ q) (hb : ∀ s, |q s| ≤ a)
    (hl : ∀ s ≤ -1, q s = -a) (hr : ∀ s ≥ 1, q s = a)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p gaugeStripMeasure ≃L[ℝ] Lp ℂ p gaugeStripMeasure :=
  fieldMultiplyEquiv
    (crossingGauge_field_memLp ha hq hb hl hr gaugeStripMeasure).1
    (crossingGauge_inv_field_memLp ha hq hb hl hr gaugeStripMeasure).1
    (fun z v ↦ (crossingGauge_fields_inverse a q z v).1)
    (fun z v ↦ (crossingGauge_fields_inverse a q z v).2)

theorem crossingGaugeTargetEquiv_ae {q : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hq : ContDiff ℝ ∞ q) (hb : ∀ s, |q s| ≤ a)
    (hl : ∀ s ≤ -1, q s = -a) (hr : ∀ s ≥ 1, q s = a)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : Lp ℂ p gaugeStripMeasure) :
    crossingGaugeTargetEquiv ha hq hb hl hr p x =ᵐ[gaugeStripMeasure]
      fun z ↦ scalarField (crossingGauge a q) z (x z) := fieldMultiply_ae _ _

/-- Exact conjugacy of completed operators. It is proved on the `Lp` classes,
after construction of the actual completed source and target equivalences. -/
theorem crossingGauge_completed_conjugacy {q : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hq : ContDiff ℝ ∞ q) (hb : ∀ s, |q s| ≤ a)
    (hl : ∀ s ≤ -1, q s = -a) (hr : ∀ s ≥ 1, q s = a)
    (δ : ℝ) (P : Bool → ℝ → Submodule ℝ ℂ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (completedCR (balancedPotential a)
      (crCoefficient_memLp (balancedPotential_continuous a) (balancedPotential_bound ha) _)
      δ P p).comp (crossingGaugeCompletedEquiv ha hq hb hl hr δ P p).toContinuousLinearMap =
    (crossingGaugeTargetEquiv ha hq hb hl hr p).toContinuousLinearMap.comp
      (completedCR q (crCoefficient_memLp hq.continuous hb _) δ P p) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  let e := crossingGaugeCompletedEquiv ha hq hb hl hr δ P p
  let t := crossingGaugeTargetEquiv ha hq hb hl hr p
  let D := completedCR q (crCoefficient_memLp hq.continuous hb _) δ P p
  let D' := completedCR (balancedPotential a)
    (crCoefficient_memLp (balancedPotential_continuous a) (balancedPotential_bound ha) _) δ P p
  filter_upwards [completedCR_ae (balancedPotential a)
      (crCoefficient_memLp (balancedPotential_continuous a) (balancedPotential_bound ha) _) δ P p (e x),
    crossingGaugeCompletedEquiv_ae ha hq hb hl hr δ P p x,
    completedCR_ae q (crCoefficient_memLp hq.continuous hb _) δ P p x,
    crossingGaugeTargetEquiv_ae ha hq hb hl hr p (D x)] with z hD' he hD ht
  change D' (e x) z = t (D x) z
  rw [hD', he, ht, hD]
  exact crossingGauge_firstJet_intertwines hq.continuous a z (x.val z)

theorem crossingGauge_completed_surjective_iff {q : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hq : ContDiff ℝ ∞ q) (hb : ∀ s, |q s| ≤ a)
    (hl : ∀ s ≤ -1, q s = -a) (hr : ∀ s ≥ 1, q s = a)
    (δ : ℝ) (P : Bool → ℝ → Submodule ℝ ℂ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Surjective (completedCR (balancedPotential a)
      (crCoefficient_memLp (balancedPotential_continuous a) (balancedPotential_bound ha) _) δ P p) ↔
    Surjective (completedCR q (crCoefficient_memLp hq.continuous hb _) δ P p) := by
  let e := crossingGaugeCompletedEquiv ha hq hb hl hr δ P p
  let t := crossingGaugeTargetEquiv ha hq hb hl hr p
  let D := completedCR q (crCoefficient_memLp hq.continuous hb _) δ P p
  let D' := completedCR (balancedPotential a)
    (crCoefficient_memLp (balancedPotential_continuous a) (balancedPotential_bound ha) _) δ P p
  have heq (x : (Submodule.span ℝ (boundaryCore δ P p)).topologicalClosure) :
      D' (e x) = t (D x) :=
    DFunLike.congr_fun (crossingGauge_completed_conjugacy ha hq hb hl hr δ P p) x
  constructor
  · intro h y
    obtain ⟨x, hx⟩ := h (t y)
    obtain ⟨v, rfl⟩ := e.surjective x
    exact ⟨v, t.injective ((heq v).symm.trans hx)⟩
  · intro h y
    obtain ⟨z, rfl⟩ := t.surjective y
    obtain ⟨x, hx⟩ := h z
    exact ⟨e x, (heq x).trans (congrArg t hx)⟩

theorem fredholm_index_of_exact_equivalences
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃L[ℝ] E) (t : F ≃L[ℝ] F) (D D' : E →L[ℝ] F)
    (hc : D'.comp e.toContinuousLinearMap = t.toContinuousLinearMap.comp D)
    (hD : D.IsFredholm) : D'.IsFredholm ∧ D'.index = D.index := by
  have hD' : D'.IsFredholm := by
    apply (ContinuousLinearMap.isFredholm_comp_equiv (f := e) (f' := D')).mp
    rw [hc]
    exact t.isFredholm.comp hD
  have he0 : e.toContinuousLinearMap.toLinearMap.index = 0 :=
    LinearEquiv.index_eq_zero (e := e.toLinearEquiv)
  have ht0 : t.toContinuousLinearMap.toLinearMap.index = 0 :=
    LinearEquiv.index_eq_zero (e := t.toLinearEquiv)
  have hleft : (D'.comp e.toContinuousLinearMap).index = D'.index := by
    have h := hD'.index_comp e.isFredholm
    simpa only [he0, add_zero] using h
  have hright : (t.toContinuousLinearMap.comp D).index = D.index := by
    have h := t.isFredholm.index_comp hD
    simpa only [ht0, zero_add] using h
  exact ⟨hD', hleft.symm.trans ((congrArg (fun L : E →L[ℝ] F ↦ L.index) hc).trans hright)⟩

/-- The native constant-tail crossing can now be used through exact completed
conjugacy: Fredholmness and the index transfer to the tanh coefficient. -/
theorem crossingGauge_completed_fredholm_index {q : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hq : ContDiff ℝ ∞ q) (hb : ∀ s, |q s| ≤ a)
    (hl : ∀ s ≤ -1, q s = -a) (hr : ∀ s ≥ 1, q s = a)
    (δ : ℝ) (P : Bool → ℝ → Submodule ℝ ℂ)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hD : (completedCR q (crCoefficient_memLp hq.continuous hb _) δ P p).IsFredholm) :
    (completedCR (balancedPotential a)
      (crCoefficient_memLp (balancedPotential_continuous a) (balancedPotential_bound ha) _)
      δ P p).IsFredholm ∧
    (completedCR (balancedPotential a)
      (crCoefficient_memLp (balancedPotential_continuous a) (balancedPotential_bound ha) _)
      δ P p).index = (completedCR q (crCoefficient_memLp hq.continuous hb _) δ P p).index :=
  fredholm_index_of_exact_equivalences
    (crossingGaugeCompletedEquiv ha hq hb hl hr δ P p)
    (crossingGaugeTargetEquiv ha hq hb hl hr p) _ _
    (crossingGauge_completed_conjugacy ha hq hb hl hr δ P p) hD

end JainFirst.Simplification13
