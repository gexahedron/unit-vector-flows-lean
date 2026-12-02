module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Neck
import all TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Neck
import all TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Isoperimetric

/-!
# Finite sphere-neck energy for source-dependent structures

The annular action estimate and its radial differential inequality use only the
actual Cauchy--Riemann identity, a taming constant and an operator bound along the
map. The structure may therefore depend arbitrarily on the source point. The
result concerns finite annuli; it assumes no extension across their holes and
does not assert a bubble-tree extraction or target-chart confinement.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti
open scoped Real RealInnerProductSpace Topology

namespace JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {u : ℂ → V} {A : ℂ → V →L[ℝ] V} {z₀ : ℂ} {c M : ℝ}

private theorem annulus_angularEnergy_le_of_sourceDependent_structure {r : ℝ} (hr : 0 ≤ r)
    (hu : ∀ θ, ContDiffAt ℝ 1 u (circleMap z₀ r θ))
    (hCR : ∀ θ, fderiv ℝ u (circleMap z₀ r θ) I =
      A (circleMap z₀ r θ) (fderiv ℝ u (circleMap z₀ r θ) 1))
    (hA : ∀ θ, ‖A (circleMap z₀ r θ)‖ ≤ M) :
    (∫ θ in -π..π, ‖deriv (fun θ ↦ u (circleMap z₀ r θ)) θ‖ ^ 2) ≤
      (1 + M) ^ 2 * r ^ 2 *
        ∫ θ in -π..π, ‖fderiv ℝ u (circleMap z₀ r θ) 1‖ ^ 2 := by
  have hdu : Continuous (fun θ ↦ fderiv ℝ u (circleMap z₀ r θ)) :=
    continuous_iff_continuousAt.mpr fun θ ↦
      (hu θ).continuousAt_fderiv (by norm_num) |>.comp
        (continuous_circleMap z₀ r).continuousAt
  have hd (θ : ℝ) := ((hu θ).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt θ
    (hasDerivAt_circleMap z₀ r θ)
  have heq (θ : ℝ) : deriv (fun θ ↦ u (circleMap z₀ r θ)) θ =
      fderiv ℝ u (circleMap z₀ r θ) (circleMap 0 r θ * I) := hd θ |>.deriv
  have hcont : Continuous (fun θ ↦ ‖deriv (fun θ ↦ u (circleMap z₀ r θ)) θ‖ ^ 2) := by
    simp_rw [heq]
    exact (hdu.clm_apply ((continuous_circleMap 0 r).mul continuous_const)).norm.pow 2
  have hbcont : Continuous (fun θ ↦ ‖fderiv ℝ u (circleMap z₀ r θ) 1‖ ^ 2) :=
    (hdu.clm_apply continuous_const).norm.pow 2
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    (hcont.intervalIntegrable _ _) ((hbcont.const_mul _).intervalIntegrable _ _)
  intro θ _
  have hs : ‖deriv (fun θ ↦ u (circleMap z₀ r θ)) θ‖ ≤
      (1 + M) * r * ‖fderiv ℝ u (circleMap z₀ r θ) 1‖ := by
    rw [heq]
    calc _ ≤ ‖fderiv ℝ u (circleMap z₀ r θ)‖ * ‖circleMap 0 r θ * I‖ :=
          (fderiv ℝ u (circleMap z₀ r θ)).le_opNorm _
      _ ≤ ((1 + M) * ‖fderiv ℝ u (circleMap z₀ r θ) 1‖) * r := by
          rw [norm_mul, norm_I, mul_one, norm_circleMap_zero, abs_of_nonneg hr]
          gcongr
          exact (fderiv ℝ u (circleMap z₀ r θ)).norm_le_of_apply_I_eq (hCR θ) (hA θ) le_rfl
      _ = _ := by ring
  calc
    _ ≤ ((1 + M) * r * ‖fderiv ℝ u (circleMap z₀ r θ) 1‖) ^ 2 := by gcongr
    _ = _ := by ring

variable [FiniteDimensional ℝ V] {ω : SymplecticForm V} {J₀ : AlmostComplexStructure V}

private theorem annulus_dirichletEnergy_le_angularEnergies {a b : ℝ}
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 < c)
    (hu : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 2 u z)
    (hCR : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
      fderiv ℝ u z I = A z (fderiv ℝ u z 1))
    (htame : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ∀ v,
      c * ‖v‖ ^ 2 ≤ ω v (A z v)) :
    (∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ‖fderiv ℝ u z 1‖ ^ 2) ≤
      ((∫ θ in -π..π, ‖deriv (fun θ ↦ u (circleMap z₀ b θ)) θ‖ ^ 2) +
        ∫ θ in -π..π, ‖deriv (fun θ ↦ u (circleMap z₀ a θ)) θ‖ ^ 2) / (2 * c) := by
  let S := {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}
  have hcompact : IsCompact S := isCompact_setOf_le_norm_sub_le z₀ a b
  have hDu : ContinuousOn (fderiv ℝ u) S := fun z hz ↦
    ((hu z hz).continuousAt_fderiv (by norm_num)).continuousWithinAt
  have hE : IntegrableOn (fun z ↦ c * ‖fderiv ℝ u z 1‖ ^ 2) S :=
    (continuousOn_const.mul ((hDu.clm_apply continuousOn_const).norm.pow 2)).integrableOn_compact
      hcompact
  have harea := ω.integrableOn_fderiv_apply_of_contDiffAt hcompact fun z hz ↦
    (hu z hz).of_le one_le_two
  have hmono := setIntegral_mono_on hE harea hcompact.measurableSet fun z hz ↦ by
    rw [hCR z hz]
    exact htame z hz (fderiv ℝ u z 1)
  rw [integral_const_mul] at hmono
  have hbound := ω.abs_integral_fderiv_apply_annulus_le z₀ hg ha hab hu
  have h := hmono.trans ((le_abs_self _).trans hbound)
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Full-circle finite-annulus energy is controlled by its two actual endpoint densities.
Only the equation and uniform taming/operator bounds on the source-dependent `A` are used. -/
theorem annulus_dirichletEnergy_le_endpointDensities {a b : ℝ}
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 < c)
    (hu : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 2 u z)
    (hCR : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
      fderiv ℝ u z I = A z (fderiv ℝ u z 1))
    (htame : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ∀ v,
      c * ‖v‖ ^ 2 ≤ ω v (A z v))
    (hA : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ‖A z‖ ≤ M) :
    2 * c * (∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
        ‖fderiv ℝ u z 1‖ ^ 2) ≤
      (1 + M) ^ 2 * (b * (b * ∫ θ in -π..π, ‖fderiv ℝ u (circleMap z₀ b θ) 1‖ ^ 2) +
        a * (a * ∫ θ in -π..π, ‖fderiv ℝ u (circleMap z₀ a θ) 1‖ ^ 2)) := by
  have hmem (r : ℝ) (hr : r ∈ Icc a b) (θ : ℝ) :=
    circleMap_mem_setOf_le_norm_sub_le (z₀ := z₀) ha hr θ
  have hbound := annulus_dirichletEnergy_le_angularEnergies hg ha hab hc hu hCR htame
  have hb := annulus_angularEnergy_le_of_sourceDependent_structure (ha.trans hab)
    (fun θ ↦ (hu _ (hmem b ⟨hab, le_rfl⟩ θ)).of_le one_le_two)
    (fun θ ↦ hCR _ (hmem b ⟨hab, le_rfl⟩ θ)) (fun θ ↦ hA _ (hmem b ⟨hab, le_rfl⟩ θ))
  have ha' := annulus_angularEnergy_le_of_sourceDependent_structure ha
    (fun θ ↦ (hu _ (hmem a ⟨le_rfl, hab⟩ θ)).of_le one_le_two)
    (fun θ ↦ hCR _ (hmem a ⟨le_rfl, hab⟩ θ)) (fun θ ↦ hA _ (hmem a ⟨le_rfl, hab⟩ θ))
  rw [le_div_iff₀ (by positivity)] at hbound
  nlinarith

/-- Vanishing densities on the two physical circles force the energy of the entire
finite annulus to vanish, independently of its logarithmic length. -/
theorem tendsto_annulus_dirichletEnergy_zero_of_endpointDensities
    {u : ℕ → ℂ → V} {A : ℕ → ℂ → V →L[ℝ] V} {z₀ : ℕ → ℂ} {a b : ℕ → ℝ}
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) (hc : 0 < c)
    (ha : ∀ n, 0 ≤ a n) (hab : ∀ n, a n ≤ b n)
    (hu : ∀ n, ∀ z ∈ {z : ℂ | a n ≤ ‖z - z₀ n‖ ∧ ‖z - z₀ n‖ ≤ b n},
      ContDiffAt ℝ 2 (u n) z)
    (hCR : ∀ n, ∀ z ∈ {z : ℂ | a n ≤ ‖z - z₀ n‖ ∧ ‖z - z₀ n‖ ≤ b n},
      fderiv ℝ (u n) z I = A n z (fderiv ℝ (u n) z 1))
    (htame : ∀ n, ∀ z ∈ {z : ℂ | a n ≤ ‖z - z₀ n‖ ∧ ‖z - z₀ n‖ ≤ b n}, ∀ v,
      c * ‖v‖ ^ 2 ≤ ω v (A n z v))
    (hA : ∀ n, ∀ z ∈ {z : ℂ | a n ≤ ‖z - z₀ n‖ ∧ ‖z - z₀ n‖ ≤ b n}, ‖A n z‖ ≤ M)
    (hinner : Tendsto (fun n ↦ a n * (a n * ∫ θ in -π..π,
      ‖fderiv ℝ (u n) (circleMap (z₀ n) (a n) θ) 1‖ ^ 2)) atTop (𝓝 0))
    (houter : Tendsto (fun n ↦ b n * (b n * ∫ θ in -π..π,
      ‖fderiv ℝ (u n) (circleMap (z₀ n) (b n) θ) 1‖ ^ 2)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ z in {z : ℂ | a n ≤ ‖z - z₀ n‖ ∧ ‖z - z₀ n‖ ≤ b n},
      ‖fderiv ℝ (u n) z 1‖ ^ 2) atTop (𝓝 0) := by
  have hlim := ((houter.add hinner).const_mul ((1 + M) ^ 2)).div_const (2 * c)
  simp only [add_zero, mul_zero, zero_div] at hlim
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ hlim
  intro n
  have h := annulus_dirichletEnergy_le_endpointDensities hg (ha n) (hab n) hc
    (hu n) (hCR n) (htame n) (hA n)
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- Exponential decay on a symmetrically trimmed finite annulus, for arbitrary
source-dependent structures with common taming and operator bounds. -/
theorem annulus_dirichletEnergy_le_exp_mul {a b T : ℝ}
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) (hc : 0 < c) (ha : 0 < a)
    (hu : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 2 u z)
    (hCR : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
      fderiv ℝ u z I = A z (fderiv ℝ u z 1))
    (htame : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ∀ v,
      c * ‖v‖ ^ 2 ≤ ω v (A z v))
    (hA : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ‖A z‖ ≤ M)
    (hT : 0 ≤ T) (hTab : a * Real.exp T ≤ b * Real.exp (-T)) :
    (∫ z in {z : ℂ | a * Real.exp T ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b * Real.exp (-T)},
        ‖fderiv ℝ u z 1‖ ^ 2) ≤
      Real.exp (-(2 * c / (1 + M) ^ 2 * T)) *
        ∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ‖fderiv ℝ u z 1‖ ^ 2 := by
  have hT' := TauCeti.SymplecticForm.radii_mem ha hTab ⟨hT, le_rfl⟩
  have hab : a ≤ b := hT'.1.trans (hT'.2.1.trans hT'.2.2)
  have hM : 0 ≤ M := (norm_nonneg _).trans
    (hA _ (circleMap_mem_setOf_le_norm_sub_le ha.le ⟨le_rfl, hab⟩ 0))
  have he := TauCeti.SymplecticForm.continuousOn_norm_fderiv_one_sq_annulus
    fun z hz ↦ (hu z hz).of_le one_le_two
  set G : ℝ → ℝ := fun r ↦ r * ∫ θ in -π..π, ‖fderiv ℝ u (circleMap z₀ r θ) 1‖ ^ 2
  have hpolar (r₁ r₂ : ℝ) (h₁ : a ≤ r₁) (h₁₂ : r₁ ≤ r₂) (h₂ : r₂ ≤ b) :
      (∫ z in {z : ℂ | r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂}, ‖fderiv ℝ u z 1‖ ^ 2) =
        ∫ r in r₁..r₂, G r := by
    simpa only [smul_eq_mul] using integral_annulus_eq_integral_circleMap
      (ha.le.trans h₁) h₁₂ (he.mono (setOf_le_norm_sub_le_subset h₁ h₂))
  have hkey := TauCeti.SymplecticForm.exp_mul_integral_le_integral
    (κ := 2 * c / (1 + M) ^ 2) ha hT hTab
    (by simpa only [smul_eq_mul] using he.smul_integral_comp_circleMap ha.le) fun t ht ↦ by
      have hrad := TauCeti.SymplecticForm.radii_mem ha hTab (Ioo_subset_Icc_self ht)
      obtain ⟨h₁, h₁₂, h₂⟩ := hrad
      have hbd := annulus_dirichletEnergy_le_endpointDensities hg (ha.le.trans h₁) h₁₂ hc
        (fun z hz ↦ hu z (setOf_le_norm_sub_le_subset h₁ h₂ hz))
        (fun z hz ↦ hCR z (setOf_le_norm_sub_le_subset h₁ h₂ hz))
        (fun z hz ↦ htame z (setOf_le_norm_sub_le_subset h₁ h₂ hz))
        (fun z hz ↦ hA z (setOf_le_norm_sub_le_subset h₁ h₂ hz))
      rw [hpolar _ _ h₁ h₁₂ h₂] at hbd
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
  rw [← hpolar _ _ hT'.1 hT'.2.1 hT'.2.2, ← hpolar _ _ le_rfl hab le_rfl] at hkey
  rwa [Real.exp_neg (2 * c / (1 + M) ^ 2 * T), inv_mul_eq_div, le_div_iff₀' (Real.exp_pos _)]

/-- A subannulus whose two removed logarithmic collars are long carries a power-small
fraction of the full annular energy. -/
theorem annulus_dirichletEnergy_le_rpow_mul {a b r₁ r₂ : ℝ}
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) (hc : 0 < c) (ha : 0 < a)
    (hu : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 2 u z)
    (hCR : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
      fderiv ℝ u z I = A z (fderiv ℝ u z 1))
    (htame : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ∀ v,
      c * ‖v‖ ^ 2 ≤ ω v (A z v))
    (hA : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ‖A z‖ ≤ M)
    (h₁ : a ≤ r₁) (h₁₂ : r₁ ≤ r₂) (h₂ : r₂ ≤ b) :
    (∫ z in {z : ℂ | r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂}, ‖fderiv ℝ u z 1‖ ^ 2) ≤
      max (a / r₁) (r₂ / b) ^ (2 * c / (1 + M) ^ 2) *
        ∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ‖fderiv ℝ u z 1‖ ^ 2 := by
  have hr₁ : 0 < r₁ := ha.trans_le h₁
  have hr₂ : 0 < r₂ := hr₁.trans_le h₁₂
  have hb : 0 < b := hr₂.trans_le h₂
  set m := max (a / r₁) (r₂ / b)
  have hm : 0 < m := lt_max_of_lt_left (div_pos ha hr₁)
  set T := -Real.log m with hT_def
  have hexp : Real.exp (-T) = m := by rw [hT_def, neg_neg, Real.exp_log hm]
  have hT : 0 ≤ T :=
    neg_nonneg.2 (Real.log_nonpos hm.le (max_le ((div_le_one hr₁).2 h₁) ((div_le_one hb).2 h₂)))
  have h₁T : a * Real.exp T ≤ r₁ := by
    rw [hT_def, Real.exp_neg, Real.exp_log hm, mul_inv_le_iff₀ hm, ← div_le_iff₀' hr₁]
    exact le_max_left _ _
  have h₂T : r₂ ≤ b * Real.exp (-T) := by
    rw [hexp, ← div_le_iff₀' hb]
    exact le_max_right _ _
  have hdecay := annulus_dirichletEnergy_le_exp_mul hg hc ha hu hCR htame hA hT
    (h₁T.trans (h₁₂.trans h₂T))
  have hsub : {z : ℂ | r₁ ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ r₂} ⊆
      {z : ℂ | a * Real.exp T ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b * Real.exp (-T)} :=
    setOf_le_norm_sub_le_subset h₁T h₂T
  have hab : b * Real.exp (-T) ≤ b := mul_le_of_le_one_right hb.le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hT))
  have hmono := setIntegral_mono_set
    (TauCeti.SymplecticForm.integrableOn_norm_fderiv_one_sq_annulus
      (fun z hz ↦ (hu z hz).of_le one_le_two)
      (le_mul_of_one_le_right ha.le (Real.one_le_exp hT)) hab)
    (ae_of_all _ fun z ↦ sq_nonneg _) hsub.eventuallySubset
  rw [← hexp, ← Real.exp_mul,
    show -T * (2 * c / (1 + M) ^ 2) = -(2 * c / (1 + M) ^ 2 * T) by ring]
  exact hmono.trans hdecay

/-- Bounded annular energy vanishes after logarithmic collars tending to infinity
are trimmed from both ends. The maps, centres, radii and source structures may all vary. -/
theorem tendsto_trimmed_annulus_dirichletEnergy_zero
    {u : ℕ → ℂ → V} {A : ℕ → ℂ → V →L[ℝ] V} {z₀ : ℕ → ℂ}
    {a b T : ℕ → ℝ} {B : ℝ}
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) (hc : 0 < c) (ha : ∀ n, 0 < a n)
    (hu : ∀ n, ∀ z ∈ {z : ℂ | a n ≤ ‖z - z₀ n‖ ∧ ‖z - z₀ n‖ ≤ b n},
      ContDiffAt ℝ 2 (u n) z)
    (hCR : ∀ n, ∀ z ∈ {z : ℂ | a n ≤ ‖z - z₀ n‖ ∧ ‖z - z₀ n‖ ≤ b n},
      fderiv ℝ (u n) z I = A n z (fderiv ℝ (u n) z 1))
    (htame : ∀ n, ∀ z ∈ {z : ℂ | a n ≤ ‖z - z₀ n‖ ∧ ‖z - z₀ n‖ ≤ b n}, ∀ v,
      c * ‖v‖ ^ 2 ≤ ω v (A n z v))
    (hA : ∀ n, ∀ z ∈ {z : ℂ | a n ≤ ‖z - z₀ n‖ ∧ ‖z - z₀ n‖ ≤ b n}, ‖A n z‖ ≤ M)
    (hT : ∀ n, 0 ≤ T n) (hTab : ∀ n, a n * Real.exp (T n) ≤ b n * Real.exp (-T n))
    (hTlim : Tendsto T atTop atTop)
    (hB : ∀ n, (∫ z in {z : ℂ | a n ≤ ‖z - z₀ n‖ ∧ ‖z - z₀ n‖ ≤ b n},
      ‖fderiv ℝ (u n) z 1‖ ^ 2) ≤ B) :
    Tendsto (fun n ↦ ∫ z in
      {z : ℂ | a n * Real.exp (T n) ≤ ‖z - z₀ n‖ ∧ ‖z - z₀ n‖ ≤ b n * Real.exp (-T n)},
      ‖fderiv ℝ (u n) z 1‖ ^ 2) atTop (𝓝 0) := by
  have hab : a 0 ≤ b 0 := by
    have h := TauCeti.SymplecticForm.radii_mem (ha 0) (hTab 0) ⟨hT 0, le_rfl⟩
    exact h.1.trans (h.2.1.trans h.2.2)
  have hM : 0 ≤ M := (norm_nonneg _).trans
    (hA 0 _ (circleMap_mem_setOf_le_norm_sub_le (ha 0).le ⟨le_rfl, hab⟩ 0))
  have hκ : 0 < 2 * c / (1 + M) ^ 2 := div_pos (by positivity) (by positivity)
  have hlim : Tendsto (fun n ↦ Real.exp (-(2 * c / (1 + M) ^ 2 * T n)) * B)
      atTop (𝓝 0) := by
    simpa only [zero_mul, Function.comp_def] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hTlim.const_mul_atTop hκ)).mul_const B
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ hlim
  intro n
  exact (annulus_dirichletEnergy_le_exp_mul hg hc (ha n) (hu n) (hCR n) (htame n) (hA n)
    (hT n) (hTab n)).trans (mul_le_mul_of_nonneg_left (hB n) (Real.exp_pos _).le)

omit [FiniteDimensional ℝ V] in
/-- The geometric arc-and-ray estimate used for a finite annular neck. This needs
only the displayed derivative bound, so it also applies to source-dependent equations. -/
theorem annulus_norm_sub_le_of_weighted_derivative_bound {a b r₁ r₂ K γ : ℝ}
    (hK : 0 ≤ K) (hγ : 0 < γ) (ha : 0 < a) (hb : 0 ≤ b)
    (h₁ : 2 * a ≤ r₁) (h₂ : 3 * r₂ ≤ 2 * b)
    (hdiff : ∀ z, 2 * a ≤ ‖z - z₀‖ → 3 * ‖z - z₀‖ ≤ 2 * b → DifferentiableAt ℝ u z)
    (hd : ∀ z, 2 * a ≤ ‖z - z₀‖ → 3 * ‖z - z₀‖ ≤ 2 * b →
      ‖fderiv ℝ u z‖ ≤ K * ((2 * a / ‖z - z₀‖) ^ γ +
        (‖z - z₀‖ * (3 / (2 * b))) ^ γ) / ‖z - z₀‖)
    {w₁ w₂ : ℂ} (hw₁ : r₁ ≤ ‖w₁ - z₀‖ ∧ ‖w₁ - z₀‖ ≤ r₂)
    (hw₂ : r₁ ≤ ‖w₂ - z₀‖ ∧ ‖w₂ - z₀‖ ≤ r₂) :
    ‖u w₁ - u w₂‖ ≤ K * (2 * π + 1 / γ) *
      ((2 * a / r₁) ^ γ + (r₂ * (3 / (2 * b))) ^ γ) :=
  TauCeti.SymplecticForm.norm_sub_le_of_forall_norm_fderiv_le
    hK hγ ha hb h₁ h₂ hdiff hd hw₁ hw₂

end JainFirst.StripCompactness
