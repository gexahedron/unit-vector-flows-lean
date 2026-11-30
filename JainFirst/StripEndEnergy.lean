module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Strip
public import TauCeti.Analysis.Sobolev.Poincare.TransverseBoundary
public import Mathlib.Topology.UniformSpace.UniformConvergence
import TauCeti.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.DivergenceTheorem
import TauCeti.Analysis.Calculus.FDeriv.Submodule
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Energy estimates at an unperturbed strip end

The transverse path Poincaré inequality gives a lower bound for the absolute asymptotic
operator. Integrating the radial primitive on a slice gives an action estimate in terms
of that lower bound. The factor of one half in the primitive is needed to recover, from
the energy estimate, all pointwise decay rates strictly below the operator bound.
-/

public noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ContDiff Interval Topology RealInnerProductSpace

namespace JainFirst

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The unperturbed asymptotic operator on paths, with the boundary conditions imposed on
its domain. The endpoint values of the derivative do not affect its squared integral. -/
def stripAsymptoticOperator (J₀ : V →L[ℝ] V) (v : ℝ → V) (t : ℝ) : V :=
  -J₀ (deriv v t)

/-- A positive lower bound for the absolute asymptotic operator in the (L^2) norm.
The test domain consists of (C^1) paths with the two specified endpoint conditions. -/
def IsStripSpectralGap (J₀ : V →L[ℝ] V) (L₀ L₁ : Submodule ℝ V) (γ : ℝ) : Prop :=
  0 < γ ∧ ∀ v : ℝ → V, ContDiffOn ℝ 1 v (Icc 0 1) → v 0 ∈ L₀ → v 1 ∈ L₁ →
    γ ^ 2 * (∫ t in Icc (0 : ℝ) 1, ‖v t‖ ^ 2) ≤
      ∫ t in Icc (0 : ℝ) 1, ‖stripAsymptoticOperator J₀ v t‖ ^ 2

/-- Disjoint endpoint conditions give a positive (L^2) gap for the asymptotic operator
whenever the limiting complex structure is an isometry. -/
theorem exists_isStripSpectralGap [FiniteDimensional ℝ V] {J₀ : V →L[ℝ] V}
    (hJ₀ : ∀ v, ‖J₀ v‖ = ‖v‖) {L₀ L₁ : Submodule ℝ V} (hL : Disjoint L₀ L₁) :
    ∃ γ, IsStripSpectralGap J₀ L₀ L₁ γ := by
  obtain ⟨C, hC, hbound⟩ := L₀.exists_norm_sq_le_mul_integral_norm_deriv_sq_of_disjoint L₁ hL
  refine ⟨(Real.sqrt C)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hC), ?_⟩
  intro v hv hv₀ hv₁
  have hi : IntegrableOn (fun t ↦ ‖v t‖ ^ 2) (Icc (0 : ℝ) 1) :=
    (hv.continuousOn.norm.pow 2).integrableOn_Icc
  have hle : (∫ t in Icc (0 : ℝ) 1, ‖v t‖ ^ 2) ≤
      C * (∫ t in Icc (0 : ℝ) 1, ‖deriv v t‖ ^ 2) := by
    calc
      _ ≤ ∫ _ in Icc (0 : ℝ) 1, C * (∫ t in Icc (0 : ℝ) 1, ‖deriv v t‖ ^ 2) :=
        setIntegral_mono_on hi (integrableOn_const (by simp)) measurableSet_Icc
          (hbound v hv hv₀ hv₁)
      _ = _ := by simp
  simp only [stripAsymptoticOperator, norm_neg, hJ₀, inv_pow, Real.sq_sqrt hC.le]
  exact (inv_mul_le_iff₀ hC).mpr hle

/-- A path in the kernel of the unperturbed strip asymptotic operator is zero when the
endpoint subspaces are disjoint. The equation is only needed in the open interval. -/
theorem eqOn_zero_of_stripAsymptoticOperator_eq_zero [FiniteDimensional ℝ V]
    {J₀ : V →L[ℝ] V} (hJ₀ : ∀ w, ‖J₀ w‖ = ‖w‖)
    {L₀ L₁ : Submodule ℝ V} (hL : Disjoint L₀ L₁) {v : ℝ → V}
    (hv : ContDiffOn ℝ 1 v (Icc 0 1)) (hv₀ : v 0 ∈ L₀) (hv₁ : v 1 ∈ L₁)
    (hker : EqOn (stripAsymptoticOperator J₀ v) 0 (Ioo 0 1)) :
    EqOn v 0 (Icc 0 1) := by
  obtain ⟨C, _, hC⟩ := L₀.exists_norm_sq_le_mul_integral_norm_deriv_sq_of_disjoint L₁ hL
  have hi : (∫ t in Icc (0 : ℝ) 1, ‖deriv v t‖ ^ 2) = 0 := by
    rw [integral_Icc_eq_integral_Ioo]
    calc
      _ = ∫ _ in Ioo (0 : ℝ) 1, (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro t ht
        have hh := congrArg norm (hker ht)
        simp only [stripAsymptoticOperator, norm_neg, hJ₀, Pi.zero_apply, norm_zero] at hh
        simp [hh]
      _ = 0 := by simp
  intro t ht
  have h := hC v hv hv₀ hv₁ t ht
  rw [hi, mul_zero] at h
  have hz : ‖v t‖ * ‖v t‖ = 0 := by
    rw [← pow_two]
    exact le_antisymm h (sq_nonneg _)
  exact norm_eq_zero.mp ((mul_eq_zero.mp hz).elim id id)

/-- The slice action of the radial primitive of a constant symplectic form. -/
def stripSliceAction (σ : SymplecticForm V) (v : ℝ → V) : ℝ :=
  (1 / 2) * ∫ t in Icc (0 : ℝ) 1, σ (v t) (deriv v t)

/-- In coordinates normalized by the limiting compatible metric, the slice action is
bounded by the squared speed divided by twice the gap. -/
theorem abs_stripSliceAction_le_of_spectralGap
    [FiniteDimensional ℝ V] {σ : SymplecticForm V} {J₀ : V →L[ℝ] V}
    (hJ₀ : ∀ w, ‖J₀ w‖ = ‖w‖) (hσ : ∀ v w, σ v w = -⟪v, J₀ w⟫)
    {L₀ L₁ : Submodule ℝ V} {γ : ℝ} (hgap : IsStripSpectralGap J₀ L₀ L₁ γ)
    {v : ℝ → V} (hv : ContDiffOn ℝ 1 v (Icc 0 1)) (hv₀ : v 0 ∈ L₀) (hv₁ : v 1 ∈ L₁) :
    |stripSliceAction σ v| ≤ (2 * γ)⁻¹ * ∫ t in Icc (0 : ℝ) 1, ‖deriv v t‖ ^ 2 := by
  have hderiv := hv.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have heq : derivWithin v (Icc 0 1) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] deriv v := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
    exact derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  let B := σ.toBilinForm.toContinuousBilinearMap
  have hb (x y : V) : B x y = σ x y := by simp [B]
  have hi : IntegrableOn (fun t ↦ σ (v t) (deriv v t)) (Icc (0 : ℝ) 1) := by
    have hcont : ContinuousOn (fun t ↦ B (v t) (derivWithin v (Icc 0 1) t)) (Icc 0 1) :=
      ((continuousOn_const (c := B)).clm_apply hv.continuousOn).clm_apply hderiv
    refine hcont.integrableOn_Icc.congr ?_
    filter_upwards [heq] with t ht
    simp only [hb, ht]
  have hi' : IntegrableOn (fun t ↦ ‖deriv v t‖ ^ 2) (Icc (0 : ℝ) 1) :=
    (hderiv.norm.pow 2).integrableOn_Icc.congr
      (heq.mono fun _ ht ↦ congrArg (fun w : V ↦ ‖w‖ ^ 2) ht)
  have hgap' := hgap.2 v hv hv₀ hv₁
  simp only [stripAsymptoticOperator, norm_neg, hJ₀] at hgap'
  have hp : ∀ t : ℝ, 2 * γ * |σ (v t) (deriv v t)| ≤
      γ ^ 2 * ‖v t‖ ^ 2 + ‖deriv v t‖ ^ 2 := by
    intro t
    have hinner : |σ (v t) (deriv v t)| ≤ ‖v t‖ * ‖deriv v t‖ := by
      rw [hσ, abs_neg, ← Real.norm_eq_abs, ← hJ₀ (deriv v t)]
      exact norm_inner_le_norm _ _
    calc
      _ ≤ 2 * γ * (‖v t‖ * ‖deriv v t‖) :=
        mul_le_mul_of_nonneg_left hinner (by positivity [hgap.1])
      _ ≤ _ := by nlinarith only [sq_nonneg (γ * ‖v t‖ - ‖deriv v t‖)]
  have hvInt : IntegrableOn (fun t ↦ γ ^ 2 * ‖v t‖ ^ 2) (Icc (0 : ℝ) 1) :=
    (hv.continuousOn.norm.pow 2).integrableOn_Icc.const_mul _
  have hI' : (∫ t in Icc (0 : ℝ) 1, 2 * γ * |σ (v t) (deriv v t)|) ≤
      ∫ t in Icc (0 : ℝ) 1, γ ^ 2 * ‖v t‖ ^ 2 + ‖deriv v t‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, Pi.add_apply] using
      integral_mono (hi.norm.const_mul (2 * γ)) (hvInt.add hi')
        (fun t ↦ by simpa only [Real.norm_eq_abs, Pi.add_apply] using hp t)
  rw [integral_const_mul, integral_add hvInt hi', integral_const_mul] at hI'
  have h := (abs_integral_le_integral_abs (f := fun t ↦ σ (v t) (deriv v t))
    (μ := volume.restrict (Icc 0 1)))
  rw [stripSliceAction, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ) / 2)]
  apply (le_inv_mul_iff₀ (mul_pos two_pos hgap.1)).mpr
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * γ by positivity [hgap.1])
  nlinarith only [hI', hgap', hh]

/-- If a slice density is continuous and integrable on a positive end, and its
tail integral is bounded by `(2 * δ)⁻¹` times the slice density, then the tail energy
decays at rate `2 * δ`. -/
theorem stripTailEnergy_le_exp {e : ℝ → ℝ} {a δ : ℝ} (hδ : 0 < δ)
    (he : ContinuousOn e (Ici a)) (hi : IntegrableOn e (Ici a))
    (hbound : ∀ s ≥ a, (∫ r in Ici s, e r) ≤ (2 * δ)⁻¹ * e s) :
    ∀ s ≥ a, (∫ r in Ici s, e r) ≤ (∫ r in Ici a, e r) * Real.exp (-(2 * δ) * (s - a)) := by
  let E := fun s ↦ ∫ r in Ici s, e r
  have hdiff (s : ℝ) (hs : a ≤ s) : E s = E a - ∫ r in a..s, e r := by
    rw [← intervalIntegral.integral_Ici_sub_Ici' hi (hi.mono_set (Ici_subset_Ici.mpr hs))]
    abel
  let F := fun s ↦ E a - ∫ r in a..s, e r
  have hF (s : ℝ) (hs : a < s) : HasDerivAt F (-e s) s :=
    (intervalIntegral.integral_hasDerivAt_right
      ((hi.mono_set (by rw [uIcc_of_le hs.le]; exact Icc_subset_Ici_self)).intervalIntegrable)
      ((he.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi s hs)
      (he.continuousAt (Ici_mem_nhds hs))).const_sub _
  have hFc : ContinuousOn F (Ici a) := by
    intro s hs
    have hab : a ≤ s + 1 := hs.trans (le_add_of_nonneg_right zero_le_one)
    have hInt : IntegrableOn e (uIcc a (s + 1)) :=
      hi.mono_set (by rw [uIcc_of_le hab]; exact Icc_subset_Ici_self)
    have hc : ContinuousOn F (uIcc a (s + 1)) :=
      (continuousOn_const (c := E a)).sub (intervalIntegral.continuousOn_primitive_interval hInt)
    exact (hc s (by rw [uIcc_of_le hab]; exact ⟨hs, by linarith⟩)).mono_of_mem_nhdsWithin
      (by rw [uIcc_of_le hab, ← Ici_inter_Iic]; exact
        inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (lt_add_one s))))
  let G := fun s ↦ Real.exp (2 * δ * (s - a)) * F s
  have hG : AntitoneOn G (Ici a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici a) (by exact
      (by fun_prop : Continuous (fun s : ℝ ↦ Real.exp (2 * δ * (s - a)))).continuousOn.mul hFc)
    · intro s hs
      rw [interior_Ici] at hs
      have hd := ((((hasDerivAt_id s).sub_const a).const_mul (2 * δ)).exp).mul (hF s hs)
      exact hd.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hd := (((((hasDerivAt_id s).sub_const a).const_mul (2 * δ)).exp).mul (hF s hs)).deriv
      change deriv G s ≤ _
      rw [show deriv G s = _ from hd, show F s = E s from (hdiff s hs.le).symm]
      have hle := (le_inv_mul_iff₀ (mul_pos two_pos hδ)).mp (hbound s hs.le)
      simp only [id_eq, mul_one, mul_neg]
      nlinarith only [mul_le_mul_of_nonneg_left hle (Real.exp_nonneg (2 * δ * (s - a)))]
  intro s hs
  have hh := hG (self_mem_Ici : a ∈ Ici a) (show s ∈ Ici a from hs) hs
  change Real.exp _ * F s ≤ Real.exp _ * F a at hh
  rw [show F s = E s from (hdiff s hs).symm, show F a = E a from (hdiff a le_rfl).symm] at hh
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul] at hh
  rw [show -(2 * δ) * (s - a) = -(2 * δ * (s - a)) by ring, Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using hh)

/-- The symplectic area density `ω(∂ₛu, ∂ₜu)` in a constant symplectic chart. -/
def stripAreaDensity (σ : SymplecticForm V) (u : ℝ × ℝ → V) (z : ℝ × ℝ) : ℝ :=
  σ (fderiv ℝ u z (1, 0)) (fderiv ℝ u z (0, 1))

private theorem deriv_stripSlice {u : ℝ × ℝ → V} {s t : ℝ}
    (hu : DifferentiableAt ℝ u (s, t)) :
    deriv (fun r ↦ u (s, r)) t = fderiv ℝ u (s, t) (0, 1) := by
  have hp : HasDerivAt (fun r : ℝ ↦ (s, r)) (0, 1) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  exact (hu.hasFDerivAt.comp_hasDerivAt t hp).deriv

variable [FiniteDimensional ℝ V]

/-- The area of a compact strip window is the right slice action minus the left slice
action when both horizontal sides lie in fixed isotropic subspaces. -/
theorem integral_stripAreaDensity_eq_stripSliceAction_sub
    {σ : SymplecticForm V} {u : ℝ × ℝ → V} {L₀ L₁ : Submodule ℝ V} {a b : ℝ}
    (hab : a ≤ b) (hu : ∀ z ∈ Icc a b ×ˢ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 u z)
    (hL₀ : σ.IsIsotropic L₀) (hL₁ : σ.IsIsotropic L₁)
    (hu₀ : ∀ s ∈ Icc a b, u (s, 0) ∈ L₀) (hu₁ : ∀ s ∈ Icc a b, u (s, 1) ∈ L₁) :
    (∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, stripAreaDensity σ u z) =
      stripSliceAction σ (fun t ↦ u (b, t)) - stripSliceAction σ (fun t ↦ u (a, t)) := by
  let B := σ.toBilinForm.toContinuousBilinearMap
  have hB (v w : V) : B v w = σ v w := by simp [B]
  have hh {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {L : Submodule ℝ V} (hL : σ.IsIsotropic L)
      (hline : ∀ s ∈ Icc a b, u (s, t) ∈ L) :
      (∫ s in a..b, B (u (s, t)) (fderiv ℝ u (s, t) (1, 0))) = 0 := by
    calc _ = ∫ _ : ℝ in a..b, (0 : ℝ) := ?_
         _ = 0 := intervalIntegral.integral_zero
    apply intervalIntegral.integral_congr_Ioo_of_le hab
    intro s hs
    have hs' := Ioo_subset_Icc_self hs
    have hp : HasDerivAt (fun r : ℝ ↦ (r, t)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
    have hd := ((hu (s, t) ⟨hs', ht⟩).differentiableAt (by norm_num)).hasFDerivAt
      |>.comp_hasDerivAt s hp
    have hmem : ∀ᶠ r in 𝓝 s, u (r, t) - u (s, t) ∈ L := by
      filter_upwards [Icc_mem_nhds hs.1 hs.2] with r hr
      exact L.sub_mem (hline r hr) (hline s hs')
    have htangent := hd.hasFDerivAt.apply_mem_of_eventually_sub_mem
      L.isClosed_of_finiteDimensional hmem (1 : ℝ)
    exact hB _ _ |>.trans ((SymplecticForm.isIsotropic_iff.mp hL) _ (hline s hs') _
      (by simpa using htangent))
  have hv {s : ℝ} (hs : s ∈ Icc a b) :
      (∫ t in (0 : ℝ)..1, B (u (s, t)) (fderiv ℝ u (s, t) (0, 1))) =
        2 * stripSliceAction σ (fun t ↦ u (s, t)) := by
    rw [stripSliceAction, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul,
      intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      rw [hB, deriv_stripSlice ((hu _ ⟨hs, Ioc_subset_Icc_self ht⟩).differentiableAt
        (by norm_num))]
  have h := B.integral_bilinear_fderiv_sub_prod_Icc
    (a := (a, 0)) (b := (b, 1)) ⟨hab, zero_le_one⟩ (by rw [← Icc_prod_Icc]; exact hu)
  rw [← Icc_prod_Icc, hh ⟨zero_le_one, le_rfl⟩ hL₁ hu₁,
    hh ⟨le_rfl, zero_le_one⟩ hL₀ hu₀, hv ⟨hab, le_rfl⟩, hv ⟨le_rfl, hab⟩,
    sub_self, sub_zero] at h
  have hskew (v w : V) : B v w - B w v = 2 * σ v w := by
    rw [hB, hB, ← σ.neg_eq]
    ring
  simp only [hskew, integral_const_mul] at h
  unfold stripAreaDensity
  linarith only [h]

private theorem eq_zero_of_limit_action_le_integrable
    {A q : ℝ → ℝ} {a K l : ℝ} (hK : 0 < K) (hq : IntegrableOn q (Ici a))
    (hbound : ∀ s ≥ a, |A s| ≤ K * q s) (hlim : Tendsto A atTop (𝓝 l)) : l = 0 := by
  by_contra hne
  have hl := abs_pos.mpr hne
  obtain ⟨b, hb⟩ := eventually_atTop.mp <|
    Metric.tendsto_nhds.mp (hlim.abs) (|l| / 2) (half_pos hl)
  let d := |l| / (2 * K)
  have hd : 0 < d := div_pos hl (mul_pos two_pos hK)
  have hInt : IntegrableOn (fun _ : ℝ ↦ d) (Ici (max a b)) := by
    refine (hq.mono_set (Ici_subset_Ici.mpr (le_max_left _ _))).mono'
      aestronglyMeasurable_const ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with s hs
    have hs' : max a b ≤ s := hs
    have hnear := hb s ((le_max_right _ _).trans hs')
    rw [Real.dist_eq, abs_lt] at hnear
    rw [Real.norm_of_nonneg hd.le]
    apply (div_le_iff₀ (mul_pos two_pos hK)).mpr
    linarith only [hnear.1, hbound s ((le_max_left _ _).trans hs')]
  have hz := (integrableOn_const_iff (C := d)).mp hInt
  simp only [Real.volume_Ici, lt_self_iff_false, or_false, eNorm_eq_zero, hd.ne'] at hz

/-- In a constant symplectic chart straightening both boundaries, the tail area equals the
negative slice action. If the density dominates `c` times the squared vertical speed,
the tail energy decays at least as fast as `exp (-2 * (c * γ) * (s - a))`. -/
theorem stripAreaTail_le_exp_of_spectralGap
    {σ : SymplecticForm V} {J₀ : V →L[ℝ] V} {L₀ L₁ : Submodule ℝ V}
    {u : ℝ × ℝ → V} {a c γ : ℝ} (hc : 0 < c)
    (hJ₀ : ∀ w, ‖J₀ w‖ = ‖w‖) (hσ : ∀ v w, σ v w = -⟪v, J₀ w⟫)
    (hgap : IsStripSpectralGap J₀ L₀ L₁ γ)
    (hL₀ : σ.IsIsotropic L₀) (hL₁ : σ.IsIsotropic L₁)
    (hu : ∀ z ∈ Ici a ×ˢ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 u z)
    (hu₀ : ∀ s ≥ a, u (s, 0) ∈ L₀) (hu₁ : ∀ s ≥ a, u (s, 1) ∈ L₁)
    (he : IntegrableOn (stripAreaDensity σ u) (Ici a ×ˢ Icc (0 : ℝ) 1))
    (hcoercive : ∀ z ∈ Ici a ×ˢ Icc (0 : ℝ) 1,
      c * ‖fderiv ℝ u z (0, 1)‖ ^ 2 ≤ stripAreaDensity σ u z) :
    ∀ s ≥ a,
      (∫ z in Ici s ×ˢ Icc (0 : ℝ) 1, stripAreaDensity σ u z) =
        -stripSliceAction σ (fun t ↦ u (s, t)) ∧
      (∫ z in Ici s ×ˢ Icc (0 : ℝ) 1, stripAreaDensity σ u z) ≤
        (∫ z in Ici a ×ˢ Icc (0 : ℝ) 1, stripAreaDensity σ u z) *
          Real.exp (-(2 * (c * γ)) * (s - a)) := by
  let e := stripAreaDensity σ u
  let q := fun s : ℝ ↦ ∫ t in Icc (0 : ℝ) 1, e (s, t)
  let A := fun s : ℝ ↦ stripSliceAction σ (fun t ↦ u (s, t))
  let B := σ.toBilinForm.toContinuousBilinearMap
  have hD : ContinuousOn (fderiv ℝ u) (Ici a ×ˢ Icc (0 : ℝ) 1) :=
    fun z hz ↦ ((hu z hz).fderiv_right (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  have hec : ContinuousOn e (Ici a ×ˢ Icc (0 : ℝ) 1) := by
    change ContinuousOn (fun z ↦ B (fderiv ℝ u z (1, 0)) (fderiv ℝ u z (0, 1))) _
    exact ((continuousOn_const (c := B)).clm_apply (hD.clm_apply continuousOn_const)).clm_apply
      (hD.clm_apply continuousOn_const)
  have hqc : ContinuousOn q (Ici a) := by
    have hc' : ContinuousOn (fun s : ℝ ↦ ∫ t in (0 : ℝ)..1, e (s, t)) (Ici a) :=
      TauCeti.continuousOn_parametric_intervalIntegral_of_continuousOn
        (by rwa [uIcc_of_le zero_le_one])
    exact hc'.congr fun s _ ↦ by
      simp only [q, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  change Integrable e ((volume : Measure (ℝ × ℝ)).restrict (Ici a ×ˢ Icc (0 : ℝ) 1)) at he
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at he
  have hqi : IntegrableOn q (Ici a) := he.integral_prod_left
  have hFubini {T : Set ℝ} (hT : T ⊆ Ici a) :
      (∫ z in T ×ˢ Icc (0 : ℝ) 1, e z) = ∫ r in T, q r := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact integral_prod _ (he.mono_measure (Measure.prod_mono (Measure.restrict_mono hT le_rfl)
      le_rfl))
  have hAct (s : ℝ) (hs : a ≤ s) : |A s| ≤ (2 * (c * γ))⁻¹ * q s := by
    have hsmooth : ContDiffOn ℝ 1 (fun t ↦ u (s, t)) (Icc (0 : ℝ) 1) := by
      intro t ht
      have hst : ContDiffAt ℝ 1 u (s, t) := (hu (s, t) ⟨hs, ht⟩).of_le (by norm_num)
      exact (hst.comp t (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
    have hact := abs_stripSliceAction_le_of_spectralGap hJ₀ hσ hgap hsmooth (hu₀ s hs) (hu₁ s hs)
    have hd : ContinuousOn (fun t ↦ ‖fderiv ℝ u (s, t) (0, 1)‖ ^ 2) (Icc (0 : ℝ) 1) :=
      ((hD.clm_apply continuousOn_const).norm.pow 2).comp
        (continuous_const.prodMk continuous_id).continuousOn (fun _ ht ↦ ⟨hs, ht⟩)
    have hi : IntegrableOn (fun t ↦ e (s, t)) (Icc (0 : ℝ) 1) :=
      (hec.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ht ↦ ⟨hs, ht⟩)).integrableOn_Icc
    have hcoe := setIntegral_mono_on (hd.integrableOn_Icc.const_mul c) hi measurableSet_Icc
      (fun t ht ↦ hcoercive (s, t) ⟨hs, ht⟩)
    rw [integral_const_mul] at hcoe
    have hderive : (∫ t in Icc (0 : ℝ) 1, ‖deriv (fun r ↦ u (s, r)) t‖ ^ 2) =
        ∫ t in Icc (0 : ℝ) 1, ‖fderiv ℝ u (s, t) (0, 1)‖ ^ 2 :=
      setIntegral_congr_fun measurableSet_Icc (fun t ht ↦ congrArg (fun w : V ↦ ‖w‖ ^ 2)
        (deriv_stripSlice ((hu (s, t) ⟨hs, ht⟩).differentiableAt (by norm_num))))
    rw [hderive] at hact
    have hγ := hgap.1
    have hrate : 0 < 2 * (c * γ) := by positivity
    apply (le_inv_mul_iff₀ hrate).mpr
    have hact' := (le_inv_mul_iff₀ (mul_pos two_pos hγ)).mp hact
    change _ ≤ q s at hcoe
    calc
      2 * (c * γ) * |A s| = c * (2 * γ * |A s|) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hact' hc.le).trans hcoe
  have htail (s : ℝ) (hs : a ≤ s) : (∫ r in Ici s, q r) = -A s := by
    have hlim : Tendsto A atTop (𝓝 (A s + ∫ r in Ici s, q r)) := by
      refine (tendsto_integral_Ico_integral_Ici s (hqi.mono_set (Ici_subset_Ici.mpr hs))
        tendsto_id).const_add (A s) |>.congr' ?_
      filter_upwards [eventually_ge_atTop s] with b hb
      have hTb : Icc s b ⊆ Ici a := fun _ h ↦ hs.trans h.1
      have h := integral_stripAreaDensity_eq_stripSliceAction_sub hb
        (fun z hz ↦ hu z ⟨hTb hz.1, hz.2⟩) hL₀ hL₁
        (fun t ht ↦ hu₀ t (hTb ht)) (fun t ht ↦ hu₁ t (hTb ht))
      change (∫ z in Icc s b ×ˢ Icc (0 : ℝ) 1, e z) = A b - A s at h
      rw [hFubini hTb, integral_Icc_eq_integral_Ico] at h
      change _ + (∫ r in Ico s b, q r) = A b
      linarith only [h]
    have hf := eq_zero_of_limit_action_le_integrable (inv_pos.mpr
      (mul_pos two_pos (mul_pos hc hgap.1))) hqi hAct hlim
    linarith only [hf]
  have hode := stripTailEnergy_le_exp (mul_pos hc hgap.1) hqc hqi (fun s hs ↦ by
    rw [htail s hs]
    exact (neg_le_abs _).trans (hAct s hs))
  intro s hs
  rw [hFubini (Ici_subset_Ici.mpr hs), hFubini (Subset.rfl : Ici a ⊆ Ici a)]
  exact ⟨htail s hs, hode s hs⟩

/-- In a symplectic chart with linear boundary planes, convergence to the chart centre
and continuity of the complex structure yield the energy rate `2 * δ` for every positive
`δ` strictly less than the asymptotic operator bound `γ`. -/
theorem exists_stripAreaTail_le_exp_of_tendsto
    {σ : SymplecticForm V} {J : V → V →L[ℝ] V} {L₀ L₁ : Submodule ℝ V}
    {u : ℝ × ℝ → V} {a δ γ : ℝ} (hδ : 0 < δ) (hδγ : δ < γ)
    (hJ : ContinuousAt J 0) (hJ₀ : ∀ w, ‖J 0 w‖ = ‖w‖)
    (hJ₀sq : ∀ w, J 0 (J 0 w) = -w) (hσ : ∀ v w, σ v w = -⟪v, J 0 w⟫)
    (hgap : IsStripSpectralGap (J 0) L₀ L₁ γ)
    (hL₀ : σ.IsIsotropic L₀) (hL₁ : σ.IsIsotropic L₁)
    (hu : ∀ z ∈ Ici a ×ˢ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 u z)
    (hu₀ : ∀ s ≥ a, u (s, 0) ∈ L₀) (hu₁ : ∀ s ≥ a, u (s, 1) ∈ L₁)
    (he : IntegrableOn (stripAreaDensity σ u) (Ici a ×ˢ Icc (0 : ℝ) 1))
    (hcr : ∀ z ∈ Ici a ×ˢ Icc (0 : ℝ) 1,
      fderiv ℝ u z (0, 1) = J (u z) (fderiv ℝ u z (1, 0)))
    (hJsq : ∀ z ∈ Ici a ×ˢ Icc (0 : ℝ) 1, ∀ w, J (u z) (J (u z) w) = -w)
    (hlim : TendstoUniformlyOn (fun s t ↦ u (s, t)) (fun _ ↦ 0) atTop (Icc (0 : ℝ) 1)) :
    ∃ b ≥ a, ∀ s ≥ b,
      (∫ z in Ici s ×ˢ Icc (0 : ℝ) 1, stripAreaDensity σ u z) ≤
        (∫ z in Ici b ×ˢ Icc (0 : ℝ) 1, stripAreaDensity σ u z) *
          Real.exp (-(2 * δ) * (s - b)) := by
  let c := δ / γ
  have hγ := hgap.1
  have hc : 0 < c := div_pos hδ hγ
  have hc' : c < 1 := (div_lt_one hγ).mpr hδγ
  obtain ⟨ε, hε, hJε⟩ := Metric.continuousAt_iff.mp hJ (1 - c) (sub_pos.mpr hc')
  obtain ⟨b, hb⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hlim ε hε)
  let b' := max a b
  have hb'a : a ≤ b' := le_max_left _ _
  have hsub : Ici b' ×ˢ Icc (0 : ℝ) 1 ⊆ Ici a ×ˢ Icc (0 : ℝ) 1 :=
    prod_mono (Ici_subset_Ici.mpr hb'a) le_rfl
  have hcoerc (z : ℝ × ℝ) (hz : z ∈ Ici b' ×ˢ Icc (0 : ℝ) 1) :
      c * ‖fderiv ℝ u z (0, 1)‖ ^ 2 ≤ stripAreaDensity σ u z := by
    let v := fderiv ℝ u z (1, 0)
    let w := fderiv ℝ u z (0, 1)
    have hw : w = J (u z) v := hcr z (hsub hz)
    have hJw : J (u z) w = -v := by
      rw [hw, hJsq z (hsub hz)]
    have harea : stripAreaDensity σ u z = σ w (J (u z) w) := by
      change σ v w = _
      rw [hJw]
      calc
        σ v w = -σ w v := by rw [← σ.neg_eq v w, neg_neg]
        _ = σ w (-v) := by
          change _ = σ.toBilinForm w (-v)
          rw [map_neg]
    have hnear : ‖J (u z) - J 0‖ ≤ 1 - c := by
      apply le_of_lt
      rw [← dist_eq_norm]
      apply hJε
      have hbz := hb z.1 ((le_max_right a b).trans hz.1) z.2 hz.2
      rw [dist_comm (u z) 0]
      exact hbz
    have hΔ : σ w (J (u z) w) = ‖w‖ ^ 2 + σ w ((J (u z) - J 0) w) := by
      simp only [hσ, sub_apply, map_sub, inner_sub_right,
        hJ₀sq, inner_neg_right, real_inner_self_eq_norm_sq]
      ring
    have habs : |σ w ((J (u z) - J 0) w)| ≤ (1 - c) * ‖w‖ ^ 2 := by
      rw [hσ, abs_neg, ← Real.norm_eq_abs]
      calc
        _ ≤ ‖w‖ * ‖J 0 ((J (u z) - J 0) w)‖ := norm_inner_le_norm _ _
        _ = ‖w‖ * ‖(J (u z) - J 0) w‖ := by rw [hJ₀]
        _ ≤ ‖w‖ * ((1 - c) * ‖w‖) := mul_le_mul_of_nonneg_left
          (((J (u z) - J 0).le_opNorm w).trans (mul_le_mul_of_nonneg_right hnear (norm_nonneg _)))
          (norm_nonneg _)
        _ = _ := by ring
    rw [harea, hΔ]
    change c * ‖w‖ ^ 2 ≤ _
    linarith only [(abs_le.mp habs).1]
  have hdecay := stripAreaTail_le_exp_of_spectralGap (a := b') hc hJ₀ hσ hgap hL₀ hL₁
    (fun z hz ↦ hu z (hsub hz)) (fun s hs ↦ hu₀ s (hb'a.trans hs))
    (fun s hs ↦ hu₁ s (hb'a.trans hs)) (he.mono_set hsub) hcoerc
  have hr : c * γ = δ := div_mul_cancel₀ _ hγ.ne'
  exact ⟨b', hb'a, fun s hs ↦ by simpa only [hr] using (hdecay s hs).2⟩

/-- Scaling the slice by the radial parameter produces a cap whose area is the slice action.
This formula applies to isotropic linear boundary planes in the same symplectic chart. -/
theorem integral_stripRadialCap_eq_stripSliceAction
    {σ : SymplecticForm V} {v : ℝ → V} {L₀ L₁ : Submodule ℝ V}
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 v t)
    (hL₀ : σ.IsIsotropic L₀) (hL₁ : σ.IsIsotropic L₁)
    (hv₀ : v 0 ∈ L₀) (hv₁ : v 1 ∈ L₁) :
    (∫ z in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      stripAreaDensity σ (fun z : ℝ × ℝ ↦ z.1 • v z.2) z) = stripSliceAction σ v := by
  have h := integral_stripAreaDensity_eq_stripSliceAction_sub
    (u := fun z : ℝ × ℝ ↦ z.1 • v z.2) zero_le_one
    (fun z hz ↦ contDiffAt_fst.smul ((hv z.2 hz.2).comp z contDiffAt_snd))
    hL₀ hL₁ (fun s _ ↦ L₀.smul_mem s hv₀) (fun s _ ↦ L₁.smul_mem s hv₁)
  simpa [stripSliceAction] using h

/-- A strip-window mean-value estimate transfers a tail-area decay rate of `2 * δ` to
a coordinate `C¹` rate of `δ`. The transverse-boundary Poincaré inequality controls
the value on each slice, including its endpoints. -/
theorem exists_eventually_stripC1_le_exp_of_tailArea
    {u : ℝ × ℝ → V} {L₀ L₁ : Submodule ℝ V} (hL : Disjoint L₀ L₁)
    {σ : SymplecticForm V} {a δ K r : ℝ} (hK : 0 < K)
    (hu : ∀ z ∈ Ici a ×ˢ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 u z)
    (hu₀ : ∀ s ≥ a, u (s, 0) ∈ L₀) (hu₁ : ∀ s ≥ a, u (s, 1) ∈ L₁)
    (hdecay : ∀ s ≥ a,
      (∫ z in Ici s ×ˢ Icc (0 : ℝ) 1, stripAreaDensity σ u z) ≤
        (∫ z in Ici a ×ˢ Icc (0 : ℝ) 1, stripAreaDensity σ u z) *
          Real.exp (-(2 * δ) * (s - a)))
    (hmean : ∀ᶠ s : ℝ in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ u (s, t)‖ ^ 2 ≤
        K * ∫ z in Ici (s - r) ×ˢ Icc (0 : ℝ) 1, stripAreaDensity σ u z) :
    ∃ C > 0, ∀ᶠ s : ℝ in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (s, t)‖ + ‖fderiv ℝ u (s, t)‖ ≤ C * Real.exp (-δ * s) := by
  obtain ⟨P, hP, hpath⟩ := L₀.exists_norm_sq_le_mul_integral_norm_deriv_sq_of_disjoint L₁ hL
  let E := ∫ z in Ici a ×ˢ Icc (0 : ℝ) 1, stripAreaDensity σ u z
  let D := Real.sqrt (max 0 (K * E)) * Real.exp (δ * (r + a))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨(1 + Real.sqrt P) * (D + 1), by positivity, ?_⟩
  filter_upwards [hmean, eventually_ge_atTop a, eventually_ge_atTop (a + r)] with s hm hs hsr
  let R := D * Real.exp (-δ * s)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hR' : R ^ 2 = max 0 (K * E) * Real.exp (-(2 * δ) * (s - r - a)) := by
    dsimp only [R, D]
    rw [mul_assoc, ← Real.exp_add, mul_pow, Real.sq_sqrt (le_max_left _ _), pow_two,
      ← Real.exp_add]
    congr 2
    ring
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖fderiv ℝ u (s, t)‖ ≤ R := by
    apply (sq_le_sq₀ (norm_nonneg _) hR).mp
    rw [hR']
    calc
      _ ≤ K * (E * Real.exp (-(2 * δ) * (s - r - a))) :=
        (hm t ht).trans (mul_le_mul_of_nonneg_left (hdecay _ (by linarith)) hK.le)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
  let v := fun t : ℝ ↦ u (s, t)
  have hv : ContDiffOn ℝ 1 v (Icc (0 : ℝ) 1) := by
    intro t ht
    have hc : ContDiffAt ℝ 1 u (s, t) := (hu (s, t) ⟨hs, ht⟩).of_le (by norm_num)
    exact (hc.comp t (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  have hv' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : deriv v t = fderiv ℝ u (s, t) (0, 1) :=
    deriv_stripSlice ((hu (s, t) ⟨hs, ht⟩).differentiableAt (by norm_num))
  have hcont : ContinuousOn (fun t ↦ deriv v t) (Icc (0 : ℝ) 1) := by
    have hdu : ContinuousOn (fun t ↦ fderiv ℝ u (s, t)) (Icc (0 : ℝ) 1) :=
      fun t ht ↦ (((hu (s, t) ⟨hs, ht⟩).fderiv_right (m := 1) (by norm_num)).continuousAt.comp
        (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
    exact (hdu.clm_apply continuousOn_const).congr hv'
  have hq : (∫ t in Icc (0 : ℝ) 1, ‖deriv v t‖ ^ 2) ≤ R ^ 2 := by
    calc
      _ ≤ ∫ _ in Icc (0 : ℝ) 1, R ^ 2 := by
        apply setIntegral_mono_on (hcont.norm.pow 2).integrableOn_Icc
          (integrableOn_const (by simp)) measurableSet_Icc
        intro t ht
        have hb := (fderiv ℝ u (s, t)).le_opNorm (0, 1)
        have h1 : ‖((0, 1) : ℝ × ℝ)‖ = 1 := by simp [Prod.norm_def]
        rw [h1, mul_one] at hb
        exact pow_le_pow_left₀ (norm_nonneg _) (by rw [hv' t ht]; exact hb.trans (hd t ht)) 2
      _ = R ^ 2 := by simp
  intro t ht
  have hvbound : ‖v t‖ ≤ Real.sqrt P * R := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt hP.le]
    exact (hpath v hv (hu₀ s hs) (hu₁ s hs) t ht).trans
      (mul_le_mul_of_nonneg_left hq hP.le)
  calc
    _ ≤ Real.sqrt P * R + R := add_le_add hvbound (hd t ht)
    _ = (1 + Real.sqrt P) * D * Real.exp (-δ * s) := by dsimp [R]; ring
    _ ≤ _ := by gcongr; linarith

end JainFirst
