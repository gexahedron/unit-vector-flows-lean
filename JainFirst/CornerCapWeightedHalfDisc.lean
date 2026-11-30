module

public import TauCeti.MeasureTheory.Function.LocallyIntegrable
public import TauCeti.MeasureTheory.Function.LpSeminorm.WithDensity
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# Weighted half-disc cap completions

The source is the closure of actual smooth sections on the upper half-disc, with
fixed real planes on the two radial edges and a prescribed plane on the round
edge. The core vanishes near the corner. Its norm is the `Lᵖ` norm of the radially
weighted cylindrical jet `(ξ, π z · dξ, π i z · dξ)` in area measure.

The exponent `-δ/π - 2/p` incorporates the exponential end weight and the radial
Jacobian factor of logarithmic coordinates, up to a fixed constant. The space,
its dense core, its Banach structure and its bounded cap operator are constructed
here. A logarithmic change-of-variables equivalence, an asymptotic inverse and
polygon excision are not consequences of these definitions.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace JainFirst.CornerCap

set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The closed upper unit half-disc, with area measure on its interior. -/
def halfDisc : Set ℂ := closedBall 0 1 ∩ {z | 0 ≤ z.im}

/-- Area measure restricted to the upper half-disc; its boundary has zero area. -/
def halfDiscMeasure : Measure ℂ := volume.restrict halfDisc

private theorem measurableSet_halfDisc : MeasurableSet halfDisc :=
  measurableSet_closedBall.inter (isClosed_le continuous_const Complex.continuous_im).measurableSet

/-- A real power of the radius, written using the real logarithm. Its value at zero
is irrelevant to the area norm; core sections vanish on a neighborhood of zero. -/
def radialWeight (a : ℝ) (z : ℂ) : ℝ := Real.exp (a * Real.log ‖z‖)

/-- In logarithmic strip coordinates the radial power is exactly an exponential weight. -/
theorem radialWeight_logStrip (a s t : ℝ) :
    radialWeight a (Complex.exp ((-Real.pi * s : ℝ) +
      (Real.pi * t : ℝ) * Complex.I)) = Real.exp (-a * Real.pi * s) := by
  simp only [radialWeight, Complex.norm_exp, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
    mul_one, sub_zero, add_zero, Real.log_exp]
  congr 1
  ring

/-- The radial exponent for an end weight `exp(δ |s|)` and the area Jacobian. -/
def capWeightExponent (δ : ℝ) (p : ℝ≥0) : ℝ := -δ / Real.pi - 2 / (p : ℝ)

/-- The jet in logarithmic cylindrical directions `π z` and `π i z`. -/
def cylindricalJet (ξ : ℂ → V) (z : ℂ) : V × V × V :=
  (ξ z, fderiv ℝ ξ z (Real.pi • z), fderiv ℝ ξ z (Real.pi • (Complex.I * z)))

/-- Smooth cap sections with fixed radial traces, the round cap trace, and support
away from the corner. These conditions are imposed on actual functions. -/
def halfDiscTest (F₀ F₁ : Submodule ℝ V) (Λ : Circle → Submodule ℝ V) :
    Submodule ℝ (ℂ → V) where
  carrier := {ξ | ContDiff ℝ 2 ξ ∧ (∃ ε > 0, ∀ z ∈ ball (0 : ℂ) ε, ξ z = 0) ∧
    (∀ r ∈ Ioo (0 : ℝ) 1, ξ (r : ℂ) ∈ F₀) ∧
    (∀ r ∈ Ioo (0 : ℝ) 1, ξ (-r : ℂ) ∈ F₁) ∧
    ∀ w : Circle, 0 ≤ w.val.im → ξ w.val ∈ Λ w}
  zero_mem' := ⟨contDiff_const, ⟨1, zero_lt_one, fun _ _ ↦ rfl⟩,
    fun _ _ ↦ F₀.zero_mem, fun _ _ ↦ F₁.zero_mem, fun _ _ ↦ Submodule.zero_mem _⟩
  add_mem' := by
    rintro ξ η ⟨hξ, ⟨ε, hε, hξε⟩, hξ₀, hξ₁, hξΛ⟩
      ⟨hη, ⟨τ, hτ, hητ⟩, hη₀, hη₁, hηΛ⟩
    refine ⟨hξ.add hη, ⟨min ε τ, lt_min hε hτ, fun z hz ↦ ?_⟩,
      fun r hr ↦ F₀.add_mem (hξ₀ r hr) (hη₀ r hr),
      fun r hr ↦ F₁.add_mem (hξ₁ r hr) (hη₁ r hr),
      fun w hw ↦ (Λ w).add_mem (hξΛ w hw) (hηΛ w hw)⟩
    rw [mem_ball, lt_min_iff] at hz
    simp [hξε z (mem_ball.2 hz.1), hητ z (mem_ball.2 hz.2)]
  smul_mem' := by
    rintro c ξ ⟨hξ, ⟨ε, hε, hξε⟩, hξ₀, hξ₁, hξΛ⟩
    exact ⟨contDiff_const.smul hξ, ⟨ε, hε, fun z hz ↦ by simp [hξε z hz]⟩,
      fun r hr ↦ F₀.smul_mem c (hξ₀ r hr),
      fun r hr ↦ F₁.smul_mem c (hξ₁ r hr),
      fun w hw ↦ (Λ w).smul_mem c (hξΛ w hw)⟩

private theorem continuous_weightedJet (a : ℝ)
    {F₀ F₁ : Submodule ℝ V} {Λ : Circle → Submodule ℝ V} (ξ : halfDiscTest F₀ F₁ Λ) :
    Continuous (fun z ↦ radialWeight a z • cylindricalJet (ξ : ℂ → V) z) := by
  obtain ⟨hξ, ⟨ε, hε, hξε⟩, -⟩ := ξ.2
  have hd := (hξ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).continuous_fderiv one_ne_zero
  have hjet : Continuous (cylindricalJet (ξ : ℂ → V)) := by
    unfold cylindricalJet
    fun_prop
  have hzero (z : ℂ) (hz : z ∈ ball 0 ε) : cylindricalJet (ξ : ℂ → V) z = 0 := by
    have heq : (ξ : ℂ → V) =ᶠ[𝓝 z] 0 := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      exact hξε w hw
    simp [cylindricalJet, heq.fderiv_eq, heq.eq_of_nhds]
  apply continuous_iff_continuousAt.2
  intro z
  by_cases hz : z = 0
  · subst z
    have hc₀ : ContinuousAt (fun _ : ℂ ↦ (0 : V × V × V)) 0 := continuousAt_const
    apply hc₀.congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds 0 hε] with w hw
    simp [hzero w hw]
  · have hw : ContinuousAt (radialWeight a) z :=
      Real.continuous_exp.continuousAt.comp
        (continuousAt_const.mul
          ((Real.continuousAt_log (norm_ne_zero_iff.2 hz)).comp continuous_norm.continuousAt))
    exact hw.smul hjet.continuousAt

private theorem memLp_weightedJet (a : ℝ) (p : ℝ≥0∞)
    {F₀ F₁ : Submodule ℝ V} {Λ : Circle → Submodule ℝ V} (ξ : halfDiscTest F₀ F₁ Λ) :
    MemLp (fun z ↦ radialWeight a z • cylindricalJet (ξ : ℂ → V) z) p
      halfDiscMeasure :=
  (continuous_weightedJet a ξ).continuousOn.memLp_restrict_of_subset_isCompact
    (isCompact_closedBall (0 : ℂ) 1) measurableSet_halfDisc inter_subset_left p

/-- The weighted jet norm equals the norm in the explicit radially weighted area measure. -/
theorem eLpNorm_weightedJet (a : ℝ) {p : ℝ≥0∞} (hp : p ≠ ∞)
    {F₀ F₁ : Submodule ℝ V} {Λ : Circle → Submodule ℝ V} (ξ : halfDiscTest F₀ F₁ Λ) :
    eLpNorm (fun z ↦ radialWeight a z • cylindricalJet (ξ : ℂ → V) z) p halfDiscMeasure =
      eLpNorm (cylindricalJet (ξ : ℂ → V)) p
        (halfDiscMeasure.withDensity fun z ↦ ‖radialWeight a z‖ₑ ^ p.toReal) := by
  have hw : Measurable (radialWeight a) := by unfold radialWeight; fun_prop
  have hξ := ξ.2.1
  have hd := (hξ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).continuous_fderiv one_ne_zero
  have hj : Continuous (cylindricalJet (ξ : ℂ → V)) := by
    unfold cylindricalJet
    fun_prop
  exact eLpNorm_smul_eq_eLpNorm_withDensity hw.aestronglyMeasurable
    hj.aestronglyMeasurable hp

private def halfDiscTestJet (a : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F₀ F₁ : Submodule ℝ V) (Λ : Circle → Submodule ℝ V) :
    halfDiscTest F₀ F₁ Λ →ₗ[ℝ] Lp (V × V × V) p halfDiscMeasure where
  toFun ξ := (memLp_weightedJet a p ξ).toLp _
  map_add' ξ η := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    apply ae_of_all
    intro z
    have hξ := ξ.2.1.differentiable (by norm_num)
    have hη := η.2.1.differentiable (by norm_num)
    simp [cylindricalJet, fderiv_add (hξ z) (hη z), smul_add]
  map_smul' c ξ := by
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    apply ae_of_all
    intro z
    simp [cylindricalJet, fderiv_const_smul_field, smul_smul, mul_comm c]

/-- The radially weighted half-disc cap domain, completed in the cylindrical jet norm. -/
def weightedHalfDisc (a : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F₀ F₁ : Submodule ℝ V) (Λ : Circle → Submodule ℝ V) :
    Submodule ℝ (Lp (V × V × V) p halfDiscMeasure) :=
  (LinearMap.range (halfDiscTestJet a p F₀ F₁ Λ)).topologicalClosure

/-- The weighted cap domain is a closed subspace of its actual weighted jet space. -/
theorem isClosed_weightedHalfDisc (a : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F₀ F₁ : Submodule ℝ V) (Λ : Circle → Submodule ℝ V) :
    IsClosed (weightedHalfDisc a p F₀ F₁ Λ :
      Set (Lp (V × V × V) p halfDiscMeasure)) :=
  Submodule.isClosed_topologicalClosure _

/-- Completeness of the weighted half-disc cap completion. -/
instance instCompleteSpaceWeightedHalfDisc [CompleteSpace V] (a : ℝ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)]
    (F₀ F₁ : Submodule ℝ V) (Λ : Circle → Submodule ℝ V) :
    CompleteSpace (weightedHalfDisc a p F₀ F₁ Λ) :=
  Submodule.topologicalClosure.completeSpace _

/-- The smooth cap core included into its weighted completion. -/
def toWeightedHalfDisc (a : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F₀ F₁ : Submodule ℝ V) (Λ : Circle → Submodule ℝ V) :
    halfDiscTest F₀ F₁ Λ →ₗ[ℝ] weightedHalfDisc a p F₀ F₁ Λ :=
  (halfDiscTestJet a p F₀ F₁ Λ).codRestrict _
    (fun ξ ↦ Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ ξ))

/-- Density of the actual smooth cap core in the weighted cap domain. -/
theorem denseRange_toWeightedHalfDisc (a : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F₀ F₁ : Submodule ℝ V) (Λ : Circle → Submodule ℝ V) :
    DenseRange (toWeightedHalfDisc a p F₀ F₁ Λ) := by
  rw [DenseRange, Subtype.dense_iff, ← range_comp]
  change (weightedHalfDisc a p F₀ F₁ Λ : Set _) ⊆
    closure (range (halfDiscTestJet a p F₀ F₁ Λ))
  rw [weightedHalfDisc, Submodule.topologicalClosure_coe, LinearMap.coe_range]

/-- The bounded cap operator in the weighted cylindrical completion for constant `J`.
The input and output carry the same radial weight. -/
def weightedHalfDiscDbar (a : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F₀ F₁ : Submodule ℝ V) (Λ : Circle → Submodule ℝ V) (J : V →L[ℝ] V) :
    weightedHalfDisc a p F₀ F₁ Λ →L[ℝ] Lp V p halfDiscMeasure :=
  ((ContinuousLinearMap.fst ℝ V V +
    J.comp (ContinuousLinearMap.snd ℝ V V)).comp
      (ContinuousLinearMap.snd ℝ V (V × V))).compLpL p halfDiscMeasure |>.comp
        (weightedHalfDisc a p F₀ F₁ Λ).subtypeL

/-- On smooth sections, the bounded cap operator is exactly the radially weighted
cylindrical Cauchy--Riemann expression. -/
theorem weightedHalfDiscDbar_toWeightedHalfDisc (a : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (F₀ F₁ : Submodule ℝ V) (Λ : Circle → Submodule ℝ V) (J : V →L[ℝ] V)
    (ξ : halfDiscTest F₀ F₁ Λ) :
    weightedHalfDiscDbar a p F₀ F₁ Λ J (toWeightedHalfDisc a p F₀ F₁ Λ ξ) =ᵐ[halfDiscMeasure]
      fun z ↦ radialWeight a z •
        (fderiv ℝ (ξ : ℂ → V) z (Real.pi • z) +
          J (fderiv ℝ (ξ : ℂ → V) z (Real.pi • (Complex.I * z)))) := by
  let T : V × V × V →L[ℝ] V :=
    (ContinuousLinearMap.fst ℝ V V + J.comp (ContinuousLinearMap.snd ℝ V V)).comp
      (ContinuousLinearMap.snd ℝ V (V × V))
  change T.compLpL p halfDiscMeasure (halfDiscTestJet a p F₀ F₁ Λ ξ) =ᵐ[halfDiscMeasure] _
  have hjet : halfDiscTestJet a p F₀ F₁ Λ ξ =ᵐ[halfDiscMeasure]
      (fun z ↦ radialWeight a z • cylindricalJet (ξ : ℂ → V) z) :=
    (memLp_weightedJet a p ξ).coeFn_toLp
  filter_upwards [T.coeFn_compLpL (halfDiscTestJet a p F₀ F₁ Λ ξ),
    hjet] with z h₁ h₂
  rw [h₁, h₂]
  simp [T, cylindricalJet, smul_add]

end JainFirst.CornerCap
