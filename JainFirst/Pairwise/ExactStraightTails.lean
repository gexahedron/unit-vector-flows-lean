module

public import JainFirst.Pairwise.NativeOutgoingCollar

@[expose] public noncomputable section

open Set Topology Filter TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open RoundedAbsoluteValue

/-- The normalized primitive vanishes on the outgoing zero section. -/
theorem concreteGeneratingFunction_zero_left {R : ℝ} (hR : 0 < R)
    (σ : ℝ) (hσ : σ ^ 2 = 1) (t : ℝ) :
    concreteGeneratingFunction R σ (0, t) = 0 := by
  have hr : graphR (scaled R) σ (0, t) = 0 := by
    simp [graphR, graphRadius, signedGraphPoint]
  have ht := graph_reconstruct_t (by positivity : 0 < R / 2) (scaled_lower hR)
    (contDiff_scaled R).continuous σ hσ (0, t) (by simp; positivity)
  simp only [hr, radialRoot, zero_pow (by decide : 2 ≠ 0), sub_zero,
    Real.sqrt_one, mul_one] at ht
  change graphGeneratingFunction (scaled R) (scaledPrimitive R) σ (0, t) = 0
  simp only [graphGeneratingFunction, collarPrimitive, hr, zero_pow (by decide : 2 ≠ 0),
    zero_mul, sub_zero, radialRoot, sub_zero, Real.sqrt_one, mul_one]
  rw [ht]
  rcases sq_eq_one_iff.mp hσ with hs | hs
  · simp [hs] at ht ⊢
    rw [ht, sub_self]
  · simp only [hs, neg_one_mul] at ht ⊢
    have he : graphTau (scaled R) (-1) (0, t) = -t := by linarith
    rw [he, scaledPrimitive_odd]
    ring

/-- On either straight tail, the original cotangent slope is linear in `q`.
The signs specify the collar and the end of its longitudinal coordinate. -/
theorem concrete_graphP_on_tail {R : ℝ} (hR : 0 < R)
    (σ ε : ℝ) (hσ : σ ^ 2 = 1) (hε : ε ^ 2 = 1)
    (z : TraceBase) (hz : |z.1| < R / 4) (htail : R ≤ ε * z.2) :
    graphP (scaled R) σ z = -σ * ε * z.1 := by
  let τ := graphTau (scaled R) σ z
  let r := graphR (scaled R) σ z
  let s := radialRoot r
  have hr : r ^ 2 < 1 / 4 :=
    graphR_sq_lt_quarter (by positivity : 0 < R / 2) (scaled_lower hR) σ z (by linarith)
  have hs : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs1 : s ≤ 1 := by
    dsimp [s, radialRoot]
    exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg r])
  have ht : σ * s * τ = z.2 :=
    graph_reconstruct_t (by positivity : 0 < R / 2) (scaled_lower hR)
      (contDiff_scaled R).continuous σ hσ z (by linarith)
  have hq : r * scaled R τ = z.1 :=
    graph_reconstruct_q (by positivity : 0 < R / 2) (scaled_lower hR) σ z
  have hsig : |σ| = 1 := by
    rcases sq_eq_one_iff.mp hσ with h | h <;> simp [h]
  have heps : |ε| = 1 := by
    rcases sq_eq_one_iff.mp hε with h | h <;> simp [h]
  have ha : |z.2| = s * |τ| := by
    rw [← ht, abs_mul, abs_mul, hsig, abs_of_pos hs, one_mul]
  have hτ : R ≤ |τ| := by
    have hb : R ≤ |z.2| := htail.trans (by
      calc ε * z.2 ≤ |ε * z.2| := le_abs_self _
           _ = |z.2| := by rw [abs_mul, heps, one_mul])
    rw [ha] at hb
    exact hb.trans ((mul_le_mul_of_nonneg_right hs1 (abs_nonneg τ)).trans_eq (one_mul _))
  rw [scaled_eq_abs_of_radius_le hR hτ] at hq
  change -r * τ = _
  rcases sq_eq_one_iff.mp hσ with hσ | hσ <;>
    rcases sq_eq_one_iff.mp hε with hε | hε
  · subst σ; subst ε
    simp only [one_mul] at ht htail ⊢
    have hτ0 : 0 < τ := by nlinarith
    rw [abs_of_pos hτ0] at hq
    linarith
  · subst σ; subst ε
    simp only [one_mul, neg_one_mul, neg_mul_neg] at ht htail ⊢
    have hτ0 : τ < 0 := by nlinarith
    rw [abs_of_neg hτ0] at hq
    linarith
  · subst σ; subst ε
    simp only [one_mul, neg_one_mul, neg_neg] at ht htail ⊢
    have hτ0 : τ < 0 := by nlinarith
    rw [abs_of_neg hτ0] at hq
    linarith
  · subst σ; subst ε
    simp only [one_mul, neg_one_mul, neg_neg] at ht htail ⊢
    have hτ0 : 0 < τ := by nlinarith
    rw [abs_of_pos hτ0] at hq
    linarith

/-- The collar primitive on a straight tail is a signed quadratic. The
normalization on `q = 0` removes every integration constant. -/
theorem concreteGeneratingFunction_on_tail {R : ℝ} (hR : 0 < R)
    (σ ε : ℝ) (hσ : σ ^ 2 = 1) (hε : ε ^ 2 = 1)
    (z : TraceBase) (hz : |z.1| < R / 4) (htail : R ≤ ε * z.2) :
    concreteGeneratingFunction R σ z = -σ * ε * z.1 ^ 2 / 2 := by
  let d : ℝ → ℝ := fun q => concreteGeneratingFunction R σ (q, z.2) + σ * ε * q ^ 2 / 2
  have hd (q : ℝ) (hq : q ∈ Ioo (-R / 4) (R / 4)) : HasDerivAt d 0 q := by
    have hb : |q| < R / 4 := abs_lt.mpr ⟨by linarith [hq.1], hq.2⟩
    have hf := (concreteGeneratingFunction_hasFDerivAt hR σ hσ (q, z.2) hb).comp_hasDerivAt q
      ((hasDerivAt_id q).prodMk (hasDerivAt_const q z.2))
    have hg := ((((hasDerivAt_id q).pow 2).const_mul (σ * ε)).div_const 2)
    have he := hf.add hg
    convert he using 1
    · rfl
    · have hp := concrete_graphP_on_tail hR σ ε hσ hε (q, z.2) hb htail
      simp only [add_apply, smul_apply, smul_eq_mul]
      change 0 = graphP (scaled R) σ (q, z.2) * 1 +
        graphEta (scaled R) σ (q, z.2) * 0 + σ * ε * (2 * q ^ (2 - 1) * 1) / 2
      rw [hp]
      dsimp
      ring
  have hq : z.1 ∈ Ioo (-R / 4) (R / 4) := ⟨by linarith [(abs_lt.mp hz).1], (abs_lt.mp hz).2⟩
  have hz0 : (0 : ℝ) ∈ Ioo (-R / 4) (R / 4) := ⟨by linarith, by positivity⟩
  have he := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun q hq => (hd q hq).differentiableAt.differentiableWithinAt)
    (fun q hq => (hd q hq).deriv) hq hz0
  change concreteGeneratingFunction R σ (z.1, z.2) + σ * ε * z.1 ^ 2 / 2 =
    concreteGeneratingFunction R σ (0, z.2) + σ * ε * 0 ^ 2 / 2 at he
  rw [concreteGeneratingFunction_zero_left hR σ hσ] at he
  nlinarith [he]

/-- A single one-variable primitive controls both tails of an incoming curve. -/
def straightTailPrimitive (δ v q : ℝ) : ℝ := collarFactor δ v q * q ^ 2 / 2

theorem contDiff_straightTailPrimitive (δ v : ℝ) :
    ContDiff ℝ ∞ (straightTailPrimitive δ v) :=
  ((contDiff_collarFactor δ v).mul (contDiff_id.pow 2)).div_const 2

theorem concreteFlattenedPrimitive_on_tail {R : ℝ} (hR : 0 < R)
    (σ ε : ℝ) (hσ : σ ^ 2 = 1) (hε : ε ^ 2 = 1)
    (δ v : ℝ) (z : TraceBase) (hz : |z.1| < R / 4) (htail : R ≤ ε * z.2) :
    concreteFlattenedPrimitive R σ δ v z = -σ * ε * straightTailPrimitive δ v z.1 := by
  unfold concreteFlattenedPrimitive flattenedPrimitive straightTailPrimitive
  rw [concreteGeneratingFunction_on_tail hR σ ε hσ hε z hz htail]
  ring

/-- The two-variable cotangent graph becomes a one-variable graph on each
open straight tail. -/
theorem concreteFlattenedPrimitive_fderiv_on_tail {R : ℝ} (hR : 0 < R)
    (σ ε : ℝ) (hσ : σ ^ 2 = 1) (hε : ε ^ 2 = 1)
    (δ v : ℝ) (z : TraceBase) (hz : |z.1| < R / 4) (htail : R < ε * z.2) :
    fderiv ℝ (concreteFlattenedPrimitive R σ δ v) z =
      (-σ * ε * deriv (straightTailPrimitive δ v) z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
  have he : concreteFlattenedPrimitive R σ δ v =ᶠ[𝓝 z]
      fun w => -σ * ε * straightTailPrimitive δ v w.1 := by
    have hb : ∀ᶠ w : TraceBase in 𝓝 z, |w.1| < R / 4 :=
      (isOpen_lt continuous_fst.abs continuous_const).mem_nhds hz
    have ht : ∀ᶠ w : TraceBase in 𝓝 z, R < ε * w.2 :=
      (isOpen_lt continuous_const (continuous_const.mul continuous_snd)).mem_nhds htail
    filter_upwards [hb, ht] with w hw ht
    exact concreteFlattenedPrimitive_on_tail hR σ ε hσ hε δ v w hw ht.le
  rw [he.fderiv_eq (𝕜 := ℝ)]
  have hd := (((contDiff_straightTailPrimitive δ v).differentiable (by simp) z.1).hasDerivAt.const_mul
    (-σ * ε)).hasFDerivAt.comp z hasFDerivAt_fst
  change fderiv ℝ (((fun y : ℝ => -σ * ε * straightTailPrimitive δ v y)) ∘ Prod.fst) z = _
  rw [hd.fderiv]
  apply ContinuousLinearMap.ext
  intro w
  simp [mul_comm]

/-- The actual complex-coordinate collar is a product on each straight tail.
Its planar factor depends only on the product of the two signs. -/
theorem complexFlattenedGraph_on_tail {R : ℝ} (hR : 0 < R)
    (σ ε : ℝ) (hσ : σ ^ 2 = 1) (hε : ε ^ 2 = 1)
    (v : ℝ) (ν : ℂ) (z : TraceBase) (hz : |z.1| < R / 4)
    (htail : R < ε * z.2) :
    complexFlattenedGraph R σ v ν z =
      (ν * ((z.1 : ℂ) - Complex.I * ((σ * ε *
        deriv (straightTailPrimitive (R / 8) v) z.1 : ℝ) : ℂ)),
       ν * (((σ * scaled R z.2 : ℝ) : ℂ) - Complex.I * (z.2 : ℂ))) := by
  unfold complexFlattenedGraph canonicalFlattenedGraph concreteFlattenedGraph
    differentialGraph
  rw [Function.comp_apply, concreteFlattenedPrimitive_fderiv_on_tail hR σ ε hσ hε
    (R / 8) v z hz htail]
  simp only [graphAreaChart, smul_apply, smul_eq_mul]
  apply Prod.ext
  · change ν * ((z.1 : ℂ) + Complex.I *
      ((-σ * ε * deriv (straightTailPrimitive (R / 8) v) z.1 * 1 : ℝ) : ℂ)) = _
    push_cast
    ring
  · change ν * (((σ * scaled R z.2 +
      (-σ * ε * deriv (straightTailPrimitive (R / 8) v) z.1 * 0) : ℝ) : ℂ) -
      Complex.I * (z.2 : ℂ)) = _
    simp

end JainFirst.Pairwise.GraphTrace
