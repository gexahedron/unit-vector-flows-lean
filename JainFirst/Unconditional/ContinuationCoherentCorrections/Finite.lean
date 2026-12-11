module

public import JainFirst.Unconditional.ContinuationCoherentCorrections.Newton

/-!
# One correction family over a finite original breaking carrier

Only the label type is finite.  The parameter type may include arbitrarily
many neck lengths and different Banach source and target spaces.  In the
application it is the dependent pair of an original retained breaking and
an admitted neck.  The actual equations, right inverses and regions are
parameters, so the construction cannot replace their selected witnesses.

A positive minimum of the member rates, a positive common radius, and
upper bounds for all other constants are chosen before the parameter.
The common threshold is nonnegative, which justifies weakening each
exponential rate to the common minimum.  Newton then selects the zeros
once on the entire parameter type.
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology

namespace JainFirst.Unconditional.ContinuationCoherentCorrections

open JainFirst.StripGluing

set_option autoImplicit false

/-- Positive numbers indexed by a finite type have a positive common
lower bound.  The empty carrier is allowed. -/
theorem exists_positive_common_lower_bound {ι : Type*} [Finite ι]
    (a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ c > (0 : ℝ), ∀ i, c ≤ a i := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i ↦ (IsEmpty.false i).elim⟩
  · cases nonempty_fintype ι
    refine ⟨Finset.univ.inf' Finset.univ_nonempty a,
      (Finset.lt_inf'_iff _).2 (fun i _ ↦ ha i), fun i ↦ ?_⟩
    exact Finset.inf'_le a (Finset.mem_univ i)

/-- No maximum neck or upper-bound witness is chosen after a member. -/
theorem exists_common_upper_bound {ι : Type*} [Finite ι] (a : ι → ℝ) :
    ∃ c : ℝ, ∀ i, a i ≤ c := by
  obtain ⟨c, hc⟩ := (Set.finite_range a).bddAbove
  exact ⟨c, fun i ↦ hc (mem_range_self i)⟩

variable {ι P : Type*} {E F : P → Type*}
  [∀ p, NormedAddCommGroup (E p)] [∀ p, NormedSpace ℝ (E p)]
  [∀ p, CompleteSpace (E p)]
  [∀ p, NormedAddCommGroup (F p)] [∀ p, NormedSpace ℝ (F p)]

/-- The once-selected correction states for the original equations and
right inverses, with constants common to the supplied finite carrier. -/
structure FiniteSliceCorrections
    (member : P → ι) (length : P → ℝ)
    (f : ∀ p, E p → F p) (D : ∀ p, E p →L[ℝ] F p)
    (Q : ∀ p, F p →L[ℝ] E p) (region : ∀ p, Set (E p))
    (memberRadius memberRate memberStart : ι → ℝ) where
  rate : ℝ
  rate_pos : 0 < rate
  rate_le : ∀ i, rate ≤ memberRate i
  inverseBound : ℝ
  inverseBound_pos : 0 < inverseBound
  remainderConstant : ℝ
  remainderConstant_nonneg : 0 ≤ remainderConstant
  constant : ℝ
  constant_nonneg : 0 ≤ constant
  radius : ℝ
  radius_pos : 0 < radius
  radius_lt : ∀ i, radius < memberRadius i
  threshold : ℝ
  threshold_nonneg : 0 ≤ threshold
  member_start_le : ∀ i, memberStart i ≤ threshold
  right_inverse : ∀ p, (D p).comp (Q p) = ContinuousLinearMap.id ℝ (F p)
  inverse_bound : ∀ p, ‖Q p‖ ≤ inverseBound
  small : 4 * inverseBound * remainderConstant * radius ≤ 1
  quadratic : ∀ p, ∀ x ∈ closedBall (0 : E p) radius,
    ∀ y ∈ closedBall (0 : E p) radius,
    ‖remainder (f p) (D p) x - remainder (f p) (D p) y‖ ≤
      remainderConstant * (‖x‖ + ‖y‖) * ‖x - y‖
  correction : ∀ p, threshold ≤ length p → E p
  correction_spec : ∀ (p : P) (hp : threshold ≤ length p),
    closedBall (0 : E p) radius ⊆ region p ∧
    correction p hp ∈ closedBall (0 : E p) radius ∧ correction p hp ∈ region p ∧
    correction p hp ∈ (Q p).range ∧ f p (correction p hp) = 0 ∧
    ‖correction p hp‖ ≤ constant * Real.exp (-(rate * length p)) ∧
    ‖correction p hp‖ < radius / 2 ∧
    (∀ y ∈ closedBall (0 : E p) radius,
      y ∈ (Q p).range → f p y = 0 → y = correction p hp)

namespace FiniteSliceCorrections

variable {member : P → ι} {length : P → ℝ}
  {f : ∀ p, E p → F p} {D : ∀ p, E p →L[ℝ] F p}
  {Q : ∀ p, F p →L[ℝ] E p} {region : ∀ p, Set (E p)}
  {memberRadius memberRate memberStart : ι → ℝ}

/-- Restriction to a later neck keeps the original constants and the
literal correction at every remaining parameter. -/
def later
    (S : FiniteSliceCorrections member length f D Q region memberRadius memberRate memberStart)
    {N : ℝ} (hN : S.threshold ≤ N) :
    FiniteSliceCorrections member length f D Q region memberRadius memberRate memberStart :=
  { S with
    threshold := N
    threshold_nonneg := S.threshold_nonneg.trans hN
    member_start_le := fun i ↦ (S.member_start_le i).trans hN
    correction := fun p hp ↦ S.correction p (hN.trans hp)
    correction_spec := fun p hp ↦ S.correction_spec p (hN.trans hp) }

omit [∀ p, CompleteSpace (E p)] in
/-- The later family has the same selected zero, not a second choice. -/
theorem later_correction
    (S : FiniteSliceCorrections member length f D Q region memberRadius memberRate memberStart)
    {N : ℝ} (hN : S.threshold ≤ N) (p : P) (hp : N ≤ length p) :
    (S.later hN).correction p hp = S.correction p (hN.trans hp) := rfl

end FiniteSliceCorrections

/-- Construct the common constants and the zeros from memberwise bounds.
The finite type is the original allowed breaking carrier, not the set of
all parametrized strips.  The supplied inverse at every parameter is kept.
-/
theorem nonempty_finiteSliceCorrections [Finite ι]
    (member : P → ι) (length : P → ℝ)
    (f : ∀ p, E p → F p) (D : ∀ p, E p →L[ℝ] F p)
    (Q : ∀ p, F p →L[ℝ] E p) (region : ∀ p, Set (E p))
    (ρ B C κ A start : ι → ℝ)
    (hρ : ∀ i, 0 < ρ i) (_hB : ∀ i, 0 < B i)
    (_hC : ∀ i, 0 ≤ C i) (hκ : ∀ i, 0 < κ i) (_hA : ∀ i, 0 ≤ A i)
    (hregion : ∀ p, closedBall (0 : E p) (ρ (member p)) ⊆ region p)
    (hDQ : ∀ p, (D p).comp (Q p) = ContinuousLinearMap.id ℝ (F p))
    (hQ : ∀ p, ‖Q p‖ ≤ B (member p))
    (hquadratic : ∀ p, ∀ x ∈ closedBall (0 : E p) (ρ (member p)),
      ∀ y ∈ closedBall (0 : E p) (ρ (member p)),
      ‖remainder (f p) (D p) x - remainder (f p) (D p) y‖ ≤
        C (member p) * (‖x‖ + ‖y‖) * ‖x - y‖)
    (hresidual : ∀ p, start (member p) ≤ length p →
      ‖f p 0‖ ≤ A (member p) * Real.exp (-(κ (member p) * length p))) :
    Nonempty (FiniteSliceCorrections member length f D Q region ρ κ start) := by
  obtain ⟨ρ₀, hρ₀, hρle⟩ := exists_positive_common_lower_bound ρ hρ
  obtain ⟨κ₀, hκ₀, hκle⟩ := exists_positive_common_lower_bound κ hκ
  obtain ⟨B₀, hBle⟩ := exists_common_upper_bound B
  obtain ⟨C₀, hCle⟩ := exists_common_upper_bound C
  obtain ⟨A₀, hAle⟩ := exists_common_upper_bound A
  obtain ⟨N₀, hNle⟩ := exists_common_upper_bound start
  let M := max 1 B₀
  let K := max 0 C₀
  let L := max 0 A₀
  let N₁ := max 0 N₀
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hK : 0 ≤ K := le_max_left _ _
  have hL : 0 ≤ L := le_max_left _ _
  have hN₁ : 0 ≤ N₁ := le_max_left _ _
  have hBcommon (i : ι) : B i ≤ M := (hBle i).trans (le_max_right _ _)
  have hCcommon (i : ι) : C i ≤ K := (hCle i).trans (le_max_right _ _)
  have hAcommon (i : ι) : A i ≤ L := (hAle i).trans (le_max_right _ _)
  have hNcommon (i : ι) : start i ≤ N₁ := (hNle i).trans (le_max_right _ _)
  have hball (p : P) : closedBall (0 : E p) ρ₀ ⊆
      closedBall (0 : E p) (ρ (member p)) :=
    closedBall_subset_closedBall (hρle (member p))
  have hquad : ∀ p, ∀ x ∈ closedBall (0 : E p) ρ₀,
      ∀ y ∈ closedBall (0 : E p) ρ₀,
      ‖remainder (f p) (D p) x - remainder (f p) (D p) y‖ ≤
        K * (‖x‖ + ‖y‖) * ‖x - y‖ := by
    intro p x hx y hy
    refine (hquadratic p x (hball p hx) y (hball p hy)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hCcommon (member p))
        (add_nonneg (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)
  have hres : ∀ p, N₁ ≤ length p →
      ‖f p 0‖ ≤ L * Real.exp (-(κ₀ * length p)) := by
    intro p hp
    have hlen : 0 ≤ length p := hN₁.trans hp
    have hexp : Real.exp (-(κ (member p) * length p)) ≤
        Real.exp (-(κ₀ * length p)) := by
      apply Real.exp_le_exp.mpr
      exact neg_le_neg (mul_le_mul_of_nonneg_right (hκle (member p)) hlen)
    exact (hresidual p ((hNcommon (member p)).trans hp)).trans
      (mul_le_mul (hAcommon (member p)) hexp (Real.exp_pos _).le hL)
  obtain ⟨r, hr, hrρ, hsmall, N, hN, x, hx⟩ :=
    exists_uniform_exponential_slice_zeros length f D Q region
      hρ₀ hM hK hκ₀ hL
      (fun p ↦ (hball p).trans (hregion p)) hDQ
      (fun p ↦ (hQ p).trans (hBcommon (member p))) hquad hres
  refine ⟨{
    rate := κ₀
    rate_pos := hκ₀
    rate_le := hκle
    inverseBound := M
    inverseBound_pos := hM
    remainderConstant := K
    remainderConstant_nonneg := hK
    constant := 2 * M * L
    constant_nonneg := by positivity
    radius := r
    radius_pos := hr
    radius_lt := fun i ↦ hrρ.trans_le (hρle i)
    threshold := N
    threshold_nonneg := hN₁.trans hN
    member_start_le := fun i ↦ (hNcommon i).trans hN
    right_inverse := hDQ
    inverse_bound := fun p ↦ (hQ p).trans (hBcommon (member p))
    small := hsmall
    quadratic := fun p u hu v hv ↦ hquad p u
      (closedBall_subset_closedBall hrρ.le hu) v
      (closedBall_subset_closedBall hrρ.le hv)
    correction := x
    correction_spec := hx }⟩

end JainFirst.Unconditional.ContinuationCoherentCorrections
