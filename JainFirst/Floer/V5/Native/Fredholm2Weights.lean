module

public import JainFirst.Floer.V5.Native.Fredholm2Trace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import all JainFirst.StripGluingSobolev

/-!
# Growing exponential strip completions

Multiplying a section by `exp(δ s)` adds `δ ξ` to its longitudinal jet.
The resulting triangular map on jets has a bounded inverse. Its pullback of the
existing strip completion is proved to have the actual exponentially weighted
smooth jets as a dense core. Thus this is a completion identification, with
both directions constructed, rather than an assumption about weighted norms.

The Cauchy--Riemann operator becomes `∂s + J ∂t - δ` in these coordinates.
The fourth-power edge traces are constructed on the same weighted completion.
No asymptotic surjectivity or polygon excision theorem is asserted here.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open TauCeti.StripSobolev
open scoped ENNReal Topology

namespace JainFirst.Floer.V5.Native

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private def weightJet (δ : ℝ) : (V × V × V) →L[ℝ] (V × V × V) where
  toFun x := (x.1, x.2.1 + δ • x.1, x.2.2)
  map_add' _ _ := by ext <;> simp [smul_add, add_add_add_comm]
  map_smul' _ _ := by ext <;> simp [smul_add, smul_smul, mul_comm]
  cont := by fun_prop

private theorem weightJet_inverse (δ : ℝ) (x : V × V × V) :
    weightJet (-δ) (weightJet δ x) = x := by
  ext <;> simp [weightJet]

private theorem norm_weightJet_le (δ : ℝ) (x : V × V × V) :
    ‖weightJet δ x‖ ≤ (1 + |δ|) * ‖x‖ := by
  have ha : ‖x.1‖ ≤ ‖x‖ := norm_fst_le x
  have hb : ‖x.2.1‖ ≤ ‖x‖ := (norm_fst_le x.2).trans (norm_snd_le x)
  have hc : ‖x.2.2‖ ≤ ‖x‖ := (norm_snd_le x.2).trans (norm_snd_le x)
  change max ‖x.1‖ (max ‖x.2.1 + δ • x.1‖ ‖x.2.2‖) ≤ _
  refine max_le ?_ (max_le ?_ ?_)
  · nlinarith [abs_nonneg δ, norm_nonneg x]
  · have h := norm_add_le x.2.1 (δ • x.1)
    rw [norm_smul, Real.norm_eq_abs] at h
    exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left ha (abs_nonneg δ)])
  · nlinarith [abs_nonneg δ, norm_nonneg x]

private def weightJetLp (δ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp (V × V × V) p stripMeasure ≃L[ℝ] Lp (V × V × V) p stripMeasure :=
  ContinuousLinearEquiv.equivOfInverse
    ((weightJet δ).compLpL p stripMeasure) ((weightJet (-δ)).compLpL p stripMeasure)
    (fun x ↦ by
      apply Lp.ext
      filter_upwards [(weightJet (-δ)).coeFn_compLpL
        ((weightJet δ).compLpL p stripMeasure x), (weightJet δ).coeFn_compLpL x]
        with z h₁ h₂
      rw [h₁, h₂, weightJet_inverse])
    (fun x ↦ by
      apply Lp.ext
      filter_upwards [(weightJet δ).coeFn_compLpL
        ((weightJet (-δ)).compLpL p stripMeasure x), (weightJet (-δ)).coeFn_compLpL x]
        with z h₁ h₂
      rw [h₁, h₂]
      simpa only [neg_neg] using weightJet_inverse (-δ) (x z))

private def weightedTest (δ : ℝ) {F₀ F₁ : Submodule ℝ V}
    (ξ : testSection F₀ F₁) : testSection F₀ F₁ := by
  refine ⟨fun z ↦ Real.exp (δ * z.1) • ξ.1 z, ?_⟩
  obtain ⟨hξ, h₀, h₁, R, hR⟩ := mem_testSection_iff.1 ξ.2
  refine ⟨(Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).smul hξ,
    fun s ↦ F₀.smul_mem _ (h₀ s), fun s ↦ F₁.smul_mem _ (h₁ s), R, ?_⟩
  intro s t hs
  simp [hR s t hs]

private theorem weightedTest_inverse (δ : ℝ) {F₀ F₁ : Submodule ℝ V}
    (ξ : testSection F₀ F₁) : weightedTest (-δ) (weightedTest δ ξ) = ξ := by
  apply Subtype.ext
  funext z
  change Real.exp (-δ * z.1) • (Real.exp (δ * z.1) • ξ.1 z) = ξ.1 z
  rw [smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_smul]

private theorem jet_weightedTest (δ : ℝ) {F₀ F₁ : Submodule ℝ V}
    (ξ : testSection F₀ F₁) (z : ℝ × ℝ) :
    jet (weightedTest δ ξ : ℝ × ℝ → V) z =
      weightJet δ (Real.exp (δ * z.1) • jet (ξ : ℝ × ℝ → V) z) := by
  have he : HasFDerivAt (fun w : ℝ × ℝ ↦ Real.exp (δ * w.1))
      (Real.exp (δ * z.1) • (δ • ContinuousLinearMap.fst ℝ ℝ ℝ)) z := by
    convert (Real.hasDerivAt_exp (δ * z.1)).comp_hasFDerivAt z
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_smul δ) using 1; ext; simp
  have hd := he.smul
    ((contDiff_one_of_mem_testSection ξ.2).differentiable one_ne_zero z).hasFDerivAt
  have hd' : fderiv ℝ (weightedTest δ ξ : ℝ × ℝ → V) z = _ := hd.fderiv
  simp only [jet_apply, hd']
  ext <;> simp [weightedTest, weightJet, smul_smul, mul_comm, add_comm]

variable (δ : ℝ) (F₀ F₁ : Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The completed raw weighted jet domain; its coordinates are `exp(δ s) (ξ,ξ_s,ξ_t)`. -/
def weightedStrip : Submodule ℝ (Lp (V × V × V) p stripMeasure) :=
  (StripGluing.Sobolev.W1p F₀ F₁ p).comap (weightJetLp δ p).toLinearEquiv.toLinearMap

/-- The weighted strip domain is closed in its raw weighted jet norm. -/
theorem isClosed_weightedStrip :
    IsClosed (weightedStrip δ F₀ F₁ p : Set (Lp (V × V × V) p stripMeasure)) :=
  (StripGluing.Sobolev.isClosed_W1p F₀ F₁ p).preimage (weightJetLp δ p).continuous

/-- The actual raw weighted jet completion is Banach. -/
instance instCompleteSpaceWeightedStrip [CompleteSpace V] :
    CompleteSpace (weightedStrip δ F₀ F₁ p) :=
  (isClosed_weightedStrip δ F₀ F₁ p).completeSpace_coe

/-- Multiplication by the exponential is a bounded equivalence of completed strip domains. -/
def weightedStripEquiv : weightedStrip δ F₀ F₁ p ≃L[ℝ]
    StripGluing.Sobolev.W1p F₀ F₁ p :=
  (weightJetLp δ p).ofSubmodules (weightedStrip δ F₀ F₁ p)
    (StripGluing.Sobolev.W1p F₀ F₁ p) (by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨(weightJetLp δ p).symm x, by
          change weightJetLp δ p ((weightJetLp δ p).symm x) ∈
            StripGluing.Sobolev.W1p F₀ F₁ p
          simpa only [ContinuousLinearEquiv.apply_symm_apply] using hx, by simp⟩)

private theorem coe_weightedStripEquiv (x : weightedStrip δ F₀ F₁ p) :
    (weightedStripEquiv δ F₀ F₁ p x).1 =
      (weightJet δ).compLpL p stripMeasure x.1 := rfl

private theorem coe_weightedStripEquiv_symm (x : StripGluing.Sobolev.W1p F₀ F₁ p) :
    ((weightedStripEquiv δ F₀ F₁ p).symm x).1 =
      (weightJet (-δ)).compLpL p stripMeasure x.1 := rfl

/-- Completed exponential coordinates add the weight to the longitudinal jet only. -/
theorem weightedStripEquiv_ae (x : weightedStrip δ F₀ F₁ p) :
    (weightedStripEquiv δ F₀ F₁ p x).1 =ᵐ[stripMeasure]
      fun z ↦ ((x.1 z).1, (x.1 z).2.1 + δ • (x.1 z).1, (x.1 z).2.2) := by
  rw [coe_weightedStripEquiv]
  have h := (weightJet (V := V) δ).coeFn_compLpL x.1
  exact h.mono fun z hz ↦ hz

/-- The smooth core maps into the weighted completion by its actual raw weighted jet. -/
def toWeightedStrip (ξ : testSection F₀ F₁) : weightedStrip δ F₀ F₁ p :=
  (weightedStripEquiv δ F₀ F₁ p).symm
    (StripGluing.Sobolev.toW1p F₀ F₁ p (weightedTest δ ξ))

/-- The core inclusion is represented by `exp(δ s)` times all three classical jet entries. -/
theorem toWeightedStrip_ae (ξ : testSection F₀ F₁) :
    (toWeightedStrip δ F₀ F₁ p ξ).1 =ᵐ[stripMeasure]
      fun z ↦ Real.exp (δ * z.1) • jet (ξ : ℝ × ℝ → V) z := by
  unfold toWeightedStrip
  rw [coe_weightedStripEquiv_symm]
  have hinv := (weightJet (V := V) (-δ)).coeFn_compLpL
    (StripGluing.Sobolev.toW1p F₀ F₁ p (weightedTest δ ξ)).1
  have hj : (StripGluing.Sobolev.toW1p F₀ F₁ p (weightedTest δ ξ)).1 =ᵐ[stripMeasure]
      jet (weightedTest δ ξ : ℝ × ℝ → V) :=
    StripGluing.Sobolev.testJet_ae F₀ F₁ p (weightedTest δ ξ)
  filter_upwards [hinv, hj] with z h₁ h₂
  rw [h₁, h₂, jet_weightedTest, weightJet_inverse]

/-- Actual exponentially weighted smooth jets are dense in the weighted strip completion. -/
theorem denseRange_toWeightedStrip : DenseRange (toWeightedStrip δ F₀ F₁ p) := by
  have htest : Surjective (weightedTest δ (F₀ := F₀) (F₁ := F₁)) := by
    intro ξ
    refine ⟨weightedTest (-δ) ξ, ?_⟩
    simpa only [neg_neg] using weightedTest_inverse (-δ) ξ
  have hrange : range (fun ξ ↦ StripGluing.Sobolev.toW1p F₀ F₁ p (weightedTest δ ξ)) =
      range (StripGluing.Sobolev.toW1p F₀ F₁ p) := by
    ext x
    constructor
    · rintro ⟨ξ, rfl⟩
      exact ⟨weightedTest δ ξ, rfl⟩
    · rintro ⟨ξ, rfl⟩
      obtain ⟨η, rfl⟩ := htest ξ
      exact ⟨η, rfl⟩
  have hcore : DenseRange
      (fun ξ ↦ StripGluing.Sobolev.toW1p F₀ F₁ p (weightedTest δ ξ)) := by
    rw [DenseRange, hrange]
    exact StripGluing.Sobolev.denseRange_toW1p F₀ F₁ p
  exact (weightedStripEquiv δ F₀ F₁ p).symm.surjective.denseRange.comp hcore
    (weightedStripEquiv δ F₀ F₁ p).symm.continuous

/-- The exponential coordinate equivalence has the explicit jet bound `1 + |δ|`. -/
theorem norm_weightedStripEquiv_apply_le (x : weightedStrip δ F₀ F₁ p) :
    ‖weightedStripEquiv δ F₀ F₁ p x‖ ≤ (1 + |δ|) * ‖x‖ := by
  change ‖(weightedStripEquiv δ F₀ F₁ p x).1‖ ≤ (1 + |δ|) * ‖x.1‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [weightedStripEquiv_ae δ F₀ F₁ p x] with z hz
  rw [hz]
  exact norm_weightJet_le δ (x.1 z)

/-- The inverse exponential coordinates obey the same bound, so the raw weighted jet
norm and the usual Sobolev norm are controlled in both directions. -/
theorem norm_weightedStripEquiv_symm_apply_le
    (x : StripGluing.Sobolev.W1p F₀ F₁ p) :
    ‖(weightedStripEquiv δ F₀ F₁ p).symm x‖ ≤ (1 + |δ|) * ‖x‖ := by
  change ‖((weightedStripEquiv δ F₀ F₁ p).symm x).1‖ ≤ (1 + |δ|) * ‖x.1‖
  rw [coe_weightedStripEquiv_symm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(weightJet (V := V) (-δ)).coeFn_compLpL x.1] with z hz
  rw [hz]
  simpa only [abs_neg] using norm_weightJet_le (-δ) (x.1 z)

section Trace

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  (G₀ G₁ : Submodule ℝ W)

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The weighted `L⁴` traces, in the same growing exponential coordinates as the source. -/
def weightedStripTraceFour : weightedStrip δ G₀ G₁ 4 →L[ℝ]
    Lp W 4 (volume : Measure ℝ) × Lp W 4 (volume : Measure ℝ) :=
  (stripTraceFour G₀ G₁).comp (weightedStripEquiv δ G₀ G₁ 4).toContinuousLinearMap

/-- The weighted trace has an explicit bound in the raw weighted jet norm. -/
theorem norm_weightedStripTraceFour_le (x : weightedStrip δ G₀ G₁ 4) :
    ‖weightedStripTraceFour δ G₀ G₁ x‖ ≤ 2 * (1 + |δ|) * ‖x‖ := by
  exact (norm_stripTraceFour_le G₀ G₁ _).trans
    ((mul_le_mul_of_nonneg_left (norm_weightedStripEquiv_apply_le δ G₀ G₁ 4 x)
      zero_le_two).trans_eq (by ring))

/-- On actual smooth sections the completed weighted traces are the prescribed
exponentially weighted restrictions to the two edges. -/
theorem weightedStripTraceFour_toWeightedStrip_ae (ξ : testSection G₀ G₁) :
    (∀ᵐ s, (weightedStripTraceFour δ G₀ G₁ (toWeightedStrip δ G₀ G₁ 4 ξ)).1 s =
      Real.exp (δ * s) • ξ.1 (s, 0)) ∧
    (∀ᵐ s, (weightedStripTraceFour δ G₀ G₁ (toWeightedStrip δ G₀ G₁ 4 ξ)).2 s =
      Real.exp (δ * s) • ξ.1 (s, 1)) := by
  have he : weightedStripTraceFour δ G₀ G₁ (toWeightedStrip δ G₀ G₁ 4 ξ) =
      stripTraceFour G₀ G₁
        (StripGluing.Sobolev.toW1p G₀ G₁ 4 (weightedTest δ ξ)) := by
    simp [weightedStripTraceFour, toWeightedStrip]
  rw [he, stripTraceFour_toW1p]
  exact ⟨(memLp_slice (weightedTest δ ξ).2 0 (p := 4)).coeFn_toLp,
    (memLp_slice (weightedTest δ ξ).2 1 (p := 4)).coeFn_toLp⟩

/-- Both completed weighted traces remain in the prescribed closed real planes. -/
theorem ae_weightedStripTraceFour_mem (hG₀ : IsClosed (G₀ : Set W))
    (hG₁ : IsClosed (G₁ : Set W)) (x : weightedStrip δ G₀ G₁ 4) :
    (∀ᵐ s, (weightedStripTraceFour δ G₀ G₁ x).1 s ∈ G₀) ∧
      (∀ᵐ s, (weightedStripTraceFour δ G₀ G₁ x).2 s ∈ G₁) :=
  ⟨ae_stripTraceFour_fst_mem G₀ G₁ hG₀ _, ae_stripTraceFour_snd_mem G₀ G₁ hG₁ _⟩

end Trace

end JainFirst.Floer.V5.Native
