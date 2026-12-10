module

public import JainFirst.Unconditional.TrineCoherentCorrections.Newton

/-!
# Continuity of the constructed continuation corrections in their original gauges

This is the continuity step for `continuation-maps--breaking-coherent-corrections`.
The zeros supplied to these theorems are constructed by the quantitative Newton
step.  The family of right inverses and the centre derivatives need not be
continuous.  Only the original source gauges, the pulled physical phase and
the pulled equation at the actual zero are used.

The one-phase condition is the literal equality `range Q = ker phase`.
Consequently this step keeps the original inverse, phase, equation and zero.
The equation-continuity premise is at the actual regional zero.  A local ball
centred at zero with a radius depending on the base neck does not by itself
establish that premise.
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology

namespace JainFirst.Unconditional.ContinuationCoherentCorrections

open JainFirst.StripGluing

set_option autoImplicit false

/-- A nonzero real physical phase has the full real line as its image. -/
theorem phase_surjective_of_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (phase : E →L[ℝ] ℝ) (hphase : phase ≠ 0) : Surjective phase := by
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hphase
  have hv0 : phase v ≠ 0 := by simpa using hv
  intro y
  refine ⟨(y / phase v) • v, ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv0]

/-- The same Newton zeros vary continuously at a base neck after applying
the inverse of its original source gauge.  No continuity of the right
inverses or the centre derivatives is assumed. -/
theorem continuousAt_carried_zero
    {P : Type*} [TopologicalSpace P] {p₀ : P}
    {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {E : P → Type*} [∀ p, NormedAddCommGroup (E p)] [∀ p, NormedSpace ℝ (E p)]
    (g : ∀ p, X ≃L[ℝ] E p) (reader : P → X →L[ℝ] Z)
    (hreader : ∀ p w, ‖g p w‖ = ‖reader p w‖)
    (hreaderc : ContinuousAt reader p₀)
    {K : ℝ} (hinv : ∀ᶠ p in 𝓝 p₀, ‖((g p).symm : E p →L[ℝ] X)‖ ≤ K)
    (f : ∀ p, E p → Y) (D : ∀ p, E p →L[ℝ] Y)
    (Q : ∀ p, Y →L[ℝ] E p) (phase : ∀ p, E p →L[ℝ] ℝ)
    {B C r : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hDQ : ∀ p, (D p).comp (Q p) = ContinuousLinearMap.id ℝ Y)
    (hQ : ∀ p, ‖Q p‖ ≤ B)
    (hquadratic : ∀ p, ∀ u ∈ closedBall (0 : E p) r,
      ∀ v ∈ closedBall (0 : E p) r,
      ‖remainder (f p) (D p) u - remainder (f p) (D p) v‖ ≤
        C * (‖u‖ + ‖v‖) * ‖u - v‖)
    (hsmall : 4 * B * C * r ≤ 1)
    (hRange : ∀ p, (Q p).range = (phase p).ker)
    (hPhase : ContinuousAt
      (fun p ↦ (phase p).comp (g p).toContinuousLinearMap) p₀)
    (hPhase_ne : phase p₀ ≠ 0)
    (x : ∀ p, E p)
    (hx : ∀ p, x p ∈ closedBall (0 : E p) r ∧ phase p (x p) = 0 ∧ f p (x p) = 0)
    (hx₀ : ‖x p₀‖ < r)
    (hf : ContinuousAt (fun q : P × X ↦ f q.1 (g q.1 q.2))
      (p₀, (g p₀).symm (x p₀))) :
    ContinuousAt (fun p ↦ (g p).symm (x p)) p₀ := by
  refine JainFirst.Unconditional.TrineCoherentCorrections.continuousAt_symm_sliceZero
    g reader hreader hreaderc hinv f D Q
    (fun p ↦ (phase p).comp (g p).toContinuousLinearMap)
    hB hC hDQ hQ hquadratic hsmall ?_ ?_ hPhase ?_ x ?_ hx₀ hf
  · intro p y
    change phase p (g p ((g p).symm (Q p y))) = 0
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (hRange p).le ⟨y, rfl⟩
  · intro p w hw
    apply (hRange p).symm.le
    exact hw
  · intro y
    obtain ⟨v, hv⟩ := phase_surjective_of_ne_zero (phase p₀) hPhase_ne y
    refine ⟨(g p₀).symm v, ?_⟩
    change phase p₀ (g p₀ ((g p₀).symm v)) = y
    rwa [ContinuousLinearEquiv.apply_symm_apply]
  · intro p
    exact ⟨(hx p).1, (hRange p).symm.le (hx p).2.1, (hx p).2.2⟩

/-- The pointwise continuity step gives continuity on any fixed original
gauge neighbourhood on which its stated local hypotheses hold.  The
constants and the chosen zeros are the same throughout that neighbourhood. -/
theorem continuous_carried_zeros
    {P : Type*} [TopologicalSpace P]
    {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {E : P → Type*} [∀ p, NormedAddCommGroup (E p)] [∀ p, NormedSpace ℝ (E p)]
    (g : ∀ p, X ≃L[ℝ] E p) (reader : P → X →L[ℝ] Z)
    (hreader : ∀ p w, ‖g p w‖ = ‖reader p w‖)
    (hreaderc : Continuous reader)
    (hinv : ∀ p₀ : P, ∃ K : ℝ,
      ∀ᶠ p in 𝓝 p₀, ‖((g p).symm : E p →L[ℝ] X)‖ ≤ K)
    (f : ∀ p, E p → Y) (D : ∀ p, E p →L[ℝ] Y)
    (Q : ∀ p, Y →L[ℝ] E p) (phase : ∀ p, E p →L[ℝ] ℝ)
    {B C r : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hDQ : ∀ p, (D p).comp (Q p) = ContinuousLinearMap.id ℝ Y)
    (hQ : ∀ p, ‖Q p‖ ≤ B)
    (hquadratic : ∀ p, ∀ u ∈ closedBall (0 : E p) r,
      ∀ v ∈ closedBall (0 : E p) r,
      ‖remainder (f p) (D p) u - remainder (f p) (D p) v‖ ≤
        C * (‖u‖ + ‖v‖) * ‖u - v‖)
    (hsmall : 4 * B * C * r ≤ 1)
    (hRange : ∀ p, (Q p).range = (phase p).ker)
    (hPhase : Continuous (fun p ↦ (phase p).comp (g p).toContinuousLinearMap))
    (hPhase_ne : ∀ p, phase p ≠ 0)
    (x : ∀ p, E p)
    (hx : ∀ p, x p ∈ closedBall (0 : E p) r ∧ phase p (x p) = 0 ∧ f p (x p) = 0)
    (hInterior : ∀ p, ‖x p‖ < r)
    (hf : ∀ p, ContinuousAt (fun q : P × X ↦ f q.1 (g q.1 q.2))
      (p, (g p).symm (x p))) :
    Continuous (fun p ↦ (g p).symm (x p)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨K, hK⟩ := hinv p
  exact continuousAt_carried_zero g reader hreader hreaderc.continuousAt hK
    f D Q phase hB hC hDQ hQ hquadratic hsmall hRange hPhase.continuousAt
    (hPhase_ne p) x hx (hInterior p) (hf p)

end JainFirst.Unconditional.ContinuationCoherentCorrections
