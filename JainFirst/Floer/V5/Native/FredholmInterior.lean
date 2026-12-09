module

public import JainFirst.CornerCapFirstVariation
public import JainFirst.PolygonFredholmExcision
import all JainFirst.StripGluingSobolev
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Interior Hamiltonians and the native transverse-corner derivative

The coordinate residual uses the native convention `u_t - Y_t - J(u) (u_s - Y_s)`.
Its first variation retains both principal derivatives. Changing the interior
Hamiltonian contributes precisely a zeroth-order coefficient. A continuous coefficient
with compact support constructs an actual `L∞` multiplier, whose action on the existing
completed strip source is compact. Thus this contribution preserves a Fredholm index
once the unperturbed operator on the same completion has been constructed.

These results do not construct a geometric Banach chart, a weighted asymptotic inverse,
or polygon excision coordinates. They require no Hamiltonian chords.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open TauCeti.StripSobolev
open scoped ENNReal NNReal

namespace JainFirst.Floer.V5.Native

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The native CR residual in a coordinate fibre, including an interior one-form. -/
def interiorCR (J : ℝ × ℝ → V → V →L[ℝ] V)
    (Yₛ Yₜ : ℝ × ℝ → V → V) (u : ℝ × ℝ → V) (z : ℝ × ℝ) : V :=
  fderiv ℝ u z (0, 1) - Yₜ z (u z) -
    J z (u z) (fderiv ℝ u z (1, 0) - Yₛ z (u z))

/-- The Hamiltonian correction to the derivative, with the principal symbol fixed. -/
def interiorCoefficient (J : V →L[ℝ] V) (dJ : V →L[ℝ] V →L[ℝ] V)
    (Yₛ : V) (dYₛ dYₜ : V →L[ℝ] V) : V →L[ℝ] V :=
  -dYₜ + J.comp dYₛ + CornerCap.variationCoefficient dJ Yₛ

/-- The coefficient acts on the fibre value only, with the exact signs of the native residual. -/
theorem interiorCoefficient_apply (J : V →L[ℝ] V)
    (dJ : V →L[ℝ] V →L[ℝ] V) (Yₛ : V) (dYₛ dYₜ : V →L[ℝ] V) (v : V) :
    interiorCoefficient J dJ Yₛ dYₛ dYₜ v = -dYₜ v + J (dYₛ v) + dJ v Yₛ := by
  simp [interiorCoefficient]

/-- Pointwise control of all interior-Hamiltonian terms in the derivative. -/
theorem norm_interiorCoefficient_le (J : V →L[ℝ] V)
    (dJ : V →L[ℝ] V →L[ℝ] V) (Yₛ : V) (dYₛ dYₜ : V →L[ℝ] V) :
    ‖interiorCoefficient J dJ Yₛ dYₛ dYₜ‖ ≤
      ‖dYₜ‖ + ‖J‖ * ‖dYₛ‖ + ‖dJ‖ * ‖Yₛ‖ := by
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (by
      simpa only [norm_neg] using
        add_le_add le_rfl (ContinuousLinearMap.opNorm_comp_le J dYₛ)))
    (CornerCap.norm_variationCoefficient_le dJ Yₛ))

private theorem hasDerivAt_fibreLine (u ξ : V) :
    HasDerivAt (fun t : ℝ ↦ u + t • ξ) ξ 0 := by
  simpa only [one_smul, id_eq] using
    ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add u

/-- Classical first variation of the actual sign convention, including both derivatives of K.
This is a pointwise first-variation theorem, not a Banach-chart differentiability assertion. -/
theorem hasDerivAt_interiorCR
    {u ξ : ℝ × ℝ → V} {J : ℝ × ℝ → V → V →L[ℝ] V}
    {Yₛ Yₜ : ℝ × ℝ → V → V} {z : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u z) (hξ : DifferentiableAt ℝ ξ z)
    {dJ : V →L[ℝ] V →L[ℝ] V} (hJ : HasFDerivAt (J z) dJ (u z))
    {dYₛ dYₜ : V →L[ℝ] V}
    (hYₛ : HasFDerivAt (Yₛ z) dYₛ (u z))
    (hYₜ : HasFDerivAt (Yₜ z) dYₜ (u z)) :
    HasDerivAt (fun t : ℝ ↦ interiorCR J Yₛ Yₜ (fun w ↦ u w + t • ξ w) z)
      (fderiv ℝ ξ z (0, 1) - J z (u z) (fderiv ℝ ξ z (1, 0)) -
        dJ (ξ z) (fderiv ℝ u z (1, 0)) +
        interiorCoefficient (J z (u z)) dJ (Yₛ z (u z)) dYₛ dYₜ (ξ z)) 0 := by
  have hline := hasDerivAt_fibreLine (u z) (ξ z)
  have hJ₀ : HasFDerivAt (J z) dJ (u z + (0 : ℝ) • ξ z) := by simpa using hJ
  have hYₛ₀ : HasFDerivAt (Yₛ z) dYₛ (u z + (0 : ℝ) • ξ z) := by simpa using hYₛ
  have hYₜ₀ : HasFDerivAt (Yₜ z) dYₜ (u z + (0 : ℝ) • ξ z) := by simpa using hYₜ
  have hs := hasDerivAt_fibreLine (fderiv ℝ u z (1, 0)) (fderiv ℝ ξ z (1, 0))
  have ht := hasDerivAt_fibreLine (fderiv ℝ u z (0, 1)) (fderiv ℝ ξ z (0, 1))
  convert (ht.sub (hYₜ₀.comp_hasDerivAt 0 hline)).sub
    ((hJ₀.comp_hasDerivAt 0 hline).clm_apply
      (hs.sub (hYₛ₀.comp_hasDerivAt 0 hline))) using 1
  · funext t
    have hdt : HasFDerivAt (fun w ↦ u w + t • ξ w)
        (fderiv ℝ u z + t • fderiv ℝ ξ z) z := by
      simpa only [Pi.add_def, Pi.smul_def] using
        hu.hasFDerivAt.add (hξ.hasFDerivAt.const_smul t)
    simp only [interiorCR, hdt.fderiv, add_apply, smul_apply,
      Pi.sub_apply, Function.comp_apply]
  · simp only [Pi.sub_apply, Function.comp_apply, zero_smul, add_zero,
      interiorCoefficient_apply, map_sub]
    abel

/-- If the Hamiltonian coefficients vanish as fibre functions, their correction vanishes.
In particular this applies on each end where K is identically zero. -/
@[simp]
theorem interiorCoefficient_zero (J : V →L[ℝ] V)
    (dJ : V →L[ℝ] V →L[ℝ] V) : interiorCoefficient J dJ 0 0 0 = 0 := by
  ext v
  simp [interiorCoefficient_apply]

/-- A bounded coefficient supported in a finite strip window acts compactly.
The coefficient is constructed in `L∞`; local Rellich compactness is a conclusion of reuse. -/
theorem exists_compact_coefficient_of_window [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (F₀ F₁ : Submodule ℝ V) {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)
    {a : ℝ × ℝ → V →L[ℝ] W} (ha : AEStronglyMeasurable a stripMeasure)
    {M R : ℝ} (hM : 0 ≤ M) (hbound : ∀ᵐ z ∂stripMeasure, ‖a z‖ ≤ M)
    (hsupport : ∀ᵐ z ∂stripMeasure, R < |z.1| → a z = 0) :
    ∃ b : Lp (V →L[ℝ] W) ∞ stripMeasure,
      b =ᵐ[stripMeasure] a ∧
        IsCompactOperator ((Lp.operatorMultiplication p b).comp
          (StripGluing.Sobolev.valueL F₀ F₁ p)) := by
  have hm : MemLp a ∞ stripMeasure := memLp_top_of_bound ha M hbound
  let b := hm.toLp a
  refine ⟨b, hm.coeFn_toLp, ?_⟩
  have hdecay : ∀ᵐ z ∂stripMeasure,
      ‖b z‖ ≤ (M * Real.exp R) * Real.exp (-1 * |z.1|) := by
    filter_upwards [hm.coeFn_toLp, hbound, hsupport] with z hb hz hs
    rw [hb]
    by_cases h : R < |z.1|
    · rw [hs h, norm_zero]
      positivity
    · have he : (1 : ℝ) ≤ Real.exp (R - |z.1|) :=
        Real.one_le_exp_iff.2 (sub_nonneg.2 (le_of_not_gt h))
      calc
        ‖a z‖ ≤ M := hz
        _ ≤ M * Real.exp (R - |z.1|) := le_mul_of_one_le_right hM he
        _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  simpa only [ContinuousLinearMap.comp_id] using
    (PolygonFredholm.isCompactOperator_coefficient_of_strip_sobolev F₀ F₁ hp
      (ContinuousLinearMap.id ℝ _) b (mul_nonneg hM (Real.exp_pos R).le)
      (by norm_num : (0 : ℝ) < 1) hdecay)

/-- A continuous compactly supported coefficient yields the same actual compact multiplier.
No decay estimate or `L∞` representative is assumed. -/
theorem exists_compact_coefficient_of_compactSupport [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (F₀ F₁ : Submodule ℝ V) {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)
    {a : ℝ × ℝ → V →L[ℝ] W} (ha : Continuous a) (hsupport : HasCompactSupport a) :
    ∃ b : Lp (V →L[ℝ] W) ∞ stripMeasure,
      b =ᵐ[stripMeasure] a ∧
        IsCompactOperator ((Lp.operatorMultiplication p b).comp
          (StripGluing.Sobolev.valueL F₀ F₁ p)) := by
  obtain ⟨M, hM⟩ := ha.bounded_above_of_compact_support hsupport
  obtain ⟨R, hR⟩ := hsupport.isBounded.subset_closedBall (0 : ℝ × ℝ)
  apply exists_compact_coefficient_of_window F₀ F₁ hp ha.aestronglyMeasurable
    ((norm_nonneg _).trans (hM 0)) (ae_of_all _ hM)
  apply ae_of_all
  intro z hz
  by_contra h
  have hmem := hR (subset_tsupport a h)
  have hn : ‖z‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hmem
  have : |z.1| ≤ R := by simpa only [Real.norm_eq_abs] using (norm_fst_le z).trans hn
  exact (not_lt_of_ge this) hz

/-- A compactly supported interior term preserves Fredholmness and the integer index
on any completed strip realization with that coefficient difference. -/
theorem fredholm_index_of_interior_coefficient [FiniteDimensional ℝ V]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (F₀ F₁ : Submodule ℝ V) {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p)
    (T : StripGluing.Sobolev.W1p F₀ F₁ p →L[ℝ] Lp W p stripMeasure)
    (hT : T.IsFredholm) {a : ℝ × ℝ → V →L[ℝ] W}
    (ha : Continuous a) (hsupport : HasCompactSupport a) :
    ∃ b : Lp (V →L[ℝ] W) ∞ stripMeasure,
      b =ᵐ[stripMeasure] a ∧
        (T + (Lp.operatorMultiplication p b).comp
          (StripGluing.Sobolev.valueL F₀ F₁ p)).IsFredholm ∧
        (T + (Lp.operatorMultiplication p b).comp
          (StripGluing.Sobolev.valueL F₀ F₁ p)).index = T.index := by
  obtain ⟨b, hb, hcompact⟩ :=
    exists_compact_coefficient_of_compactSupport F₀ F₁ hp ha hsupport
  exact ⟨b, hb, hT.add_of_isCompactOperator hcompact,
    ContinuousLinearMap.index_add_of_isCompactOperator hT hcompact⟩

end JainFirst.Floer.V5.Native
