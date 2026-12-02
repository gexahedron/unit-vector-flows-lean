module

public import JainFirst.BubbleAnnulusEnergy
public import JainFirst.BubbleAnnulusGraph
public import JainFirst.Unconditional.Extraction.SmallEnergy.EuclideanFamily
import all TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Neck
import TauCeti.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# One annulus threshold for a genuinely varying family

Spatial `C²` convergence on a common compact image gives one mean-value threshold
for the entire family. Combining that estimate with finite-annulus energy decay
gives uniform pointwise decay and oscillation. The actual source graph then handles
structures depending on both source and target; its source-area energy is retained.
No per-member thresholds or confinement conclusion are assumed or substituted.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti
open scoped Real RealInnerProductSpace Topology

namespace JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

open JainFirst.Unconditional.Extraction.SmallEnergy

/-- Compact-image `C²` convergence gives one pointwise annulus estimate for all
members of the family, with their actual Dirichlet energies. -/
theorem exists_uniform_annulus_pointwise_of_tendstoContDiffAt
    {ω : SymplecticForm V} {J₀ : AlmostComplexStructure V}
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫)
    {J : OnePoint ℕ → V → V →L[ℝ] V} {W K : Set V} (hW : IsOpen W)
    (hJ : ∀ p, ContDiffOn ℝ 2 (J p) W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hconv : ∀ x ∈ K, TendstoContDiffAt ℝ 2 (fun n : ℕ ↦ J n) (J OnePoint.infty) atTop x)
    (hJsq : ∀ p, ∀ x ∈ K, ∀ v, J p x (J p x v) = -v) :
    ∃ δ > 0, ∀ ⦃p : OnePoint ℕ⦄ ⦃u : ℂ → V⦄ ⦃z₀ : ℂ⦄ ⦃a b c M : ℝ⦄,
      0 < a → 0 < c →
      (∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 3 u z) →
      (∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
        fderiv ℝ u z I = J p (u z) (fderiv ℝ u z 1)) →
      (∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ∀ v,
        c * ‖v‖ ^ 2 ≤ ω v (J p (u z) v)) →
      (∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ‖J p (u z)‖ ≤ M) →
      (∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, u z ∈ K) →
      (∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ‖fderiv ℝ u z 1‖ ^ 2) < δ →
      ∀ z, 2 * a ≤ ‖z - z₀‖ → 3 * ‖z - z₀‖ ≤ 2 * b →
        π * ‖z - z₀‖ ^ 2 * ‖fderiv ℝ u z 1‖ ^ 2 ≤
          32 * (max (2 * a / ‖z - z₀‖) (3 * ‖z - z₀‖ / (2 * b)) ^ (2 * c / (1 + M) ^ 2) *
            ∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ‖fderiv ℝ u z 1‖ ^ 2) := by
  obtain ⟨δ, hδ, hmv⟩ := exists_uniform_meanValue_of_tendstoContDiffAt hW hJ hK hKW hconv hJsq
  refine ⟨δ, hδ, fun p u z₀ a b c M ha hc hu hCR htame hJM huK hE z hz₁ hz₂ ↦ ?_⟩
  set ρ := ‖z - z₀‖
  have hρ : 0 < ρ := by linarith
  have hball : closedBall z (ρ / 2) ⊆ {w : ℂ | ρ / 2 ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ 3 * ρ / 2} := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have h1 := norm_sub_le_norm_sub_add_norm_sub z w z₀
    have h2 := norm_sub_le_norm_sub_add_norm_sub w z z₀
    rw [norm_sub_rev z w] at h1
    exact ⟨by linarith, by linarith⟩
  have hsub : {w : ℂ | ρ / 2 ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ 3 * ρ / 2} ⊆
      {w : ℂ | a ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ b} :=
    setOf_le_norm_sub_le_subset (by linarith) (by linarith)
  have hu1 (w : ℂ) (hw : w ∈ {w : ℂ | a ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ b}) : ContDiffAt ℝ 1 u w :=
    (hu w hw).of_le (by norm_num)
  have hEball := setIntegral_mono_set
    (TauCeti.SymplecticForm.integrableOn_norm_fderiv_one_sq_annulus hu1 (a := a) (b := b)
      (r₁ := ρ / 2) (r₂ := 3 * ρ / 2) (by linarith) (by linarith))
    (ae_of_all _ fun w ↦ sq_nonneg _) (ball_subset_closedBall.trans hball).eventuallySubset
  have hEann := setIntegral_mono_set
    (TauCeti.SymplecticForm.integrableOn_norm_fderiv_one_sq_annulus hu1 (a := a) (b := b)
      le_rfl le_rfl) (ae_of_all _ fun w ↦ sq_nonneg _) hsub.eventuallySubset
  have hdecay := annulus_dirichletEnergy_le_rpow_mul hg hc ha
    (fun w hw ↦ (hu w hw).of_le (by norm_num)) hCR htame hJM (r₁ := ρ / 2) (r₂ := 3 * ρ / 2)
    (by linarith) (by linarith) (by linarith)
  have hmean := hmv (p := p) (u := u) (z₀ := z) (r := ρ / 2) (by positivity)
    (fun w hw ↦ (hu w (hsub (hball (ball_subset_closedBall hw)))).contDiffWithinAt)
    (fun w hw ↦ ((((hu w (hsub (hball hw))).continuousAt_fderiv (by norm_num)).clm_apply
      continuousAt_const)).continuousWithinAt)
    (fun w hw ↦ hCR w (hsub (hball (ball_subset_closedBall hw))))
    (fun w hw ↦ huK w (hsub (hball (ball_subset_closedBall hw))))
    ((hEball.trans hEann).trans_lt hE)
  have h2a : a / (ρ / 2) = 2 * a / ρ := by field_simp
  have h3b : 3 * ρ / 2 / b = 3 * ρ / (2 * b) := div_div _ _ _
  rw [h2a, h3b] at hdecay
  calc π * ρ ^ 2 * ‖fderiv ℝ u z 1‖ ^ 2 = 4 * (π * (ρ / 2) ^ 2 * ‖fderiv ℝ u z 1‖ ^ 2) := by ring
    _ ≤ 4 * (8 * ∫ w in ball z (ρ / 2), ‖fderiv ℝ u w 1‖ ^ 2) := by gcongr
    _ ≤ 32 * ∫ w in {w : ℂ | ρ / 2 ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ 3 * ρ / 2},
          ‖fderiv ℝ u w 1‖ ^ 2 := by linarith
    _ ≤ _ := by gcongr

/-- One compact-family threshold controls the image diameter of every middle annulus. -/
theorem exists_uniform_annulus_oscillation_of_tendstoContDiffAt
    {ω : SymplecticForm V} {J₀ : AlmostComplexStructure V}
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫)
    {J : OnePoint ℕ → V → V →L[ℝ] V} {W K : Set V} (hW : IsOpen W)
    (hJ : ∀ p, ContDiffOn ℝ 2 (J p) W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hconv : ∀ x ∈ K, TendstoContDiffAt ℝ 2 (fun n : ℕ ↦ J n) (J OnePoint.infty) atTop x)
    (hJsq : ∀ p, ∀ x ∈ K, ∀ v, J p x (J p x v) = -v) :
    ∃ δ > 0, ∀ ⦃p : OnePoint ℕ⦄ ⦃u : ℂ → V⦄ ⦃z₀ : ℂ⦄ ⦃a b c M : ℝ⦄,
      0 < a → 0 < c →
      (∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 3 u z) →
      (∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
        fderiv ℝ u z I = J p (u z) (fderiv ℝ u z 1)) →
      (∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ∀ v,
        c * ‖v‖ ^ 2 ≤ ω v (J p (u z) v)) →
      (∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ‖J p (u z)‖ ≤ M) →
      (∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, u z ∈ K) →
      (∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ‖fderiv ℝ u z 1‖ ^ 2) < δ →
      ∀ ⦃r₁ r₂ : ℝ⦄, 2 * a ≤ r₁ → 3 * r₂ ≤ 2 * b →
      ∀ w₁ ∈ {w : ℂ | r₁ ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ r₂},
      ∀ w₂ ∈ {w : ℂ | r₁ ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ r₂},
        ‖u w₁ - u w₂‖ ≤ (1 + M) * (2 * π + (1 + M) ^ 2 / c) *
          √(32 * (∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ‖fderiv ℝ u z 1‖ ^ 2) / π) *
          ((2 * a / r₁) ^ (c / (1 + M) ^ 2) + (3 * r₂ / (2 * b)) ^ (c / (1 + M) ^ 2)) := by
  obtain ⟨δ, hδ, hpt⟩ := exists_uniform_annulus_pointwise_of_tendstoContDiffAt hg hW hJ hK hKW hconv hJsq
  refine ⟨δ, hδ, fun p u z₀ a b c M ha hc hu hCR htame hJM huK hE r₁ r₂ h₁ h₂ w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  have hb : 0 ≤ b := by linarith [hw₁.1, hw₁.2]
  have hM : 0 ≤ M := (norm_nonneg _).trans
    (hJM _ (circleMap_mem_setOf_le_norm_sub_le ha.le ⟨le_rfl, by linarith [hw₁.1, hw₁.2]⟩ 0))
  have hmem {z : ℂ} (hz₁ : 2 * a ≤ ‖z - z₀‖) (hz₂ : 3 * ‖z - z₀‖ ≤ 2 * b) :
      z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} := ⟨by linarith, by linarith⟩
  have h := annulus_norm_sub_le_of_weighted_derivative_bound
    (γ := c / (1 + M) ^ 2) (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
    (by positivity) ha hb h₁ h₂
    (fun z hz₁ hz₂ ↦ (hu z (hmem hz₁ hz₂)).differentiableAt (by norm_num))
    (fun z hz₁ hz₂ ↦ TauCeti.SymplecticForm.norm_fderiv_le_of_pi_mul_sq_mul_norm_fderiv_one_sq_le
      ha.le hb (integral_nonneg fun _ ↦ sq_nonneg _) (by linarith)
      (hCR _ (hmem hz₁ hz₂)) (hJM _ (hmem hz₁ hz₂))
      (hpt (p := p) ha hc hu hCR htame hJM huK hE z hz₁ hz₂)) hw₁ hw₂
  rw [show r₂ * (3 / (2 * b)) = 3 * r₂ / (2 * b) by ring, one_div_div] at h
  refine h.trans_eq ?_
  ring

/-- Pointwise decay for the actual source graph of the entire converging family.
The source area remains in both the smallness premise and the energy bound. -/
theorem exists_uniform_sourceDependent_annulus_pointwise
    {ω : SymplecticForm V} {J₀ : AlmostComplexStructure V}
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫)
    {J : OnePoint ℕ → ℂ × V → V →L[ℝ] V} {W : Set (ℂ × V)} {D : Set ℂ} {K : Set V}
    (hW : IsOpen W) (hJ : ∀ p, ContDiffOn ℝ 2 (J p) W)
    (hD : IsCompact D) (hK : IsCompact K) (hDKW : D ×ˢ K ⊆ W)
    (hconv : ∀ q ∈ D ×ˢ K,
      TendstoContDiffAt ℝ 2 (fun n : ℕ ↦ J n) (J OnePoint.infty) atTop q)
    (hJsq : ∀ p, ∀ z ∈ D, ∀ x ∈ K, ∀ v, J p (z, x) (J p (z, x) v) = -v) :
    ∃ δ > 0, ∀ ⦃p : OnePoint ℕ⦄ ⦃u : ℂ → V⦄ ⦃z₀ : ℂ⦄ ⦃a b c M : ℝ⦄,
      0 < a → 0 < c → c ≤ 1 → 1 ≤ M →
      (∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 3 u z) →
      (∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
        fderiv ℝ u z I = J p (z, u z) (fderiv ℝ u z 1)) →
      (∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ∀ v,
        c * ‖v‖ ^ 2 ≤ ω v (J p (z, u z) v)) →
      (∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ‖J p (z, u z)‖ ≤ M) →
      (∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, z ∈ D ∧ u z ∈ K) →
      (∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, (1 + ‖fderiv ℝ u z 1‖ ^ 2)) < δ →
      ∀ z, 2 * a ≤ ‖z - z₀‖ → 3 * ‖z - z₀‖ ≤ 2 * b →
        π * ‖z - z₀‖ ^ 2 * ‖fderiv ℝ u z 1‖ ^ 2 ≤
          32 * (max (2 * a / ‖z - z₀‖) (3 * ‖z - z₀‖ / (2 * b)) ^ (2 * c / (1 + M) ^ 2) *
            ∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, (1 + ‖fderiv ℝ u z 1‖ ^ 2)) := by
  let Q : Set (WithLp 2 (ℂ × V)) := WithLp.ofLp ⁻¹' (D ×ˢ K)
  have hQ : IsCompact Q :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ V).toHomeomorph.isCompact_preimage.2 (hD.prod hK)
  have hGconv (q : WithLp 2 (ℂ × V)) (hq : q ∈ Q) :
      TendstoContDiffAt ℝ 2 (fun n : ℕ ↦ TauCeti.Floer.graphStructure (J n) 0)
        (TauCeti.Floer.graphStructure (J OnePoint.infty) 0) atTop q :=
    tendstoContDiffAt_graphStructure (X := fun _ ↦ 0) hW hJ (fun _ ↦ contDiffOn_const) (hDKW hq)
      (hconv q.ofLp hq) contDiffAt_const.tendstoContDiffAt_const
  obtain ⟨δ, hδ, hpt⟩ := exists_uniform_annulus_pointwise_of_tendstoContDiffAt
    (bubbleGraphForm_reference hg) (hW.preimage (WithLp.prod_continuous_ofLp 2 ℂ V))
    (fun p ↦ TauCeti.Floer.contDiffOn_graphStructure (hJ p) contDiffOn_const) hQ
    (preimage_mono hDKW) hGconv
    (fun p q hq v ↦ TauCeti.Floer.graphStructure_graphStructure (hJsq p _ hq.1 _ hq.2) v)
  refine ⟨δ, hδ, ?_⟩
  intro p u z₀ a b c M ha hc hc1 hM hu hcr htame hJM huK hE z hz₁ hz₂
  let U : ℂ → WithLp 2 (ℂ × V) := fun z ↦ WithLp.toLp 2 (z, u z)
  have hdiff (w : ℂ) (hw : w ∈ {w : ℂ | a ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ b}) :
      DifferentiableAt ℝ u w := (hu w hw).differentiableAt (by norm_num)
  have hnorm (w : ℂ) (hw : w ∈ {w : ℂ | a ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ b}) :
      ‖fderiv ℝ U w 1‖ ^ 2 = 1 + ‖fderiv ℝ u w 1‖ ^ 2 := by
    rw [fderiv_toLp_prodMk_apply differentiableAt_fun_id (hdiff w hw), WithLp.prod_norm_sq_eq_of_L2]
    simp
  have hint : (∫ w in {w : ℂ | a ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ b}, ‖fderiv ℝ U w 1‖ ^ 2) =
      ∫ w in {w : ℂ | a ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ b}, (1 + ‖fderiv ℝ u w 1‖ ^ 2) :=
    setIntegral_congr_fun (isCompact_setOf_le_norm_sub_le z₀ a b).measurableSet hnorm
  have h := hpt (p := p) (u := U) ha hc
    (fun w hw ↦ WithLp.contDiff_toLp.contDiffAt.comp w ((contDiffAt_id).prodMk (hu w hw)))
    (fun w hw ↦ (TauCeti.Floer.fderiv_toLp_prodMk_I_eq_graphStructure_iff
      (X := 0) (hdiff w hw)).2 (by simpa using hcr w hw))
    (fun w hw ↦ bubbleGraphForm_tame hc1 (htame w hw))
    (fun w hw ↦ graphStructure_zero_norm_le hM (hJM w hw)) huK (by rwa [hint]) z hz₁ hz₂
  have hz : z ∈ {w : ℂ | a ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ b} := ⟨by linarith, by linarith⟩
  rw [hint, hnorm z hz] at h
  nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg ‖z - z₀‖)]

/-- The threshold is chosen once for the converging source-dependent family on
`D × K`. The energy on the right includes the actual source area of the graph. -/
theorem exists_uniform_sourceDependent_annulus_oscillation
    {ω : SymplecticForm V} {J₀ : AlmostComplexStructure V}
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫)
    {J : OnePoint ℕ → ℂ × V → V →L[ℝ] V} {W : Set (ℂ × V)} {D : Set ℂ} {K : Set V}
    (hW : IsOpen W) (hJ : ∀ p, ContDiffOn ℝ 2 (J p) W)
    (hD : IsCompact D) (hK : IsCompact K) (hDKW : D ×ˢ K ⊆ W)
    (hconv : ∀ q ∈ D ×ˢ K,
      TendstoContDiffAt ℝ 2 (fun n : ℕ ↦ J n) (J OnePoint.infty) atTop q)
    (hJsq : ∀ p, ∀ z ∈ D, ∀ x ∈ K, ∀ v, J p (z, x) (J p (z, x) v) = -v) :
    ∃ δ > 0, ∀ ⦃p : OnePoint ℕ⦄ ⦃u : ℂ → V⦄ ⦃z₀ : ℂ⦄ ⦃a b c M : ℝ⦄,
      0 < a → 0 < c → c ≤ 1 → 1 ≤ M →
      (∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 3 u z) →
      (∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
        fderiv ℝ u z I = J p (z, u z) (fderiv ℝ u z 1)) →
      (∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ∀ v,
        c * ‖v‖ ^ 2 ≤ ω v (J p (z, u z) v)) →
      (∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ‖J p (z, u z)‖ ≤ M) →
      (∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, z ∈ D ∧ u z ∈ K) →
      (∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, (1 + ‖fderiv ℝ u z 1‖ ^ 2)) < δ →
      ∀ ⦃r₁ r₂ : ℝ⦄, 2 * a ≤ r₁ → 3 * r₂ ≤ 2 * b →
      ∀ w₁ ∈ {w : ℂ | r₁ ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ r₂},
      ∀ w₂ ∈ {w : ℂ | r₁ ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ r₂},
        ‖u w₁ - u w₂‖ ≤ (1 + M) * (2 * π + (1 + M) ^ 2 / c) *
          √(32 * (∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
            (1 + ‖fderiv ℝ u z 1‖ ^ 2)) / π) *
          ((2 * a / r₁) ^ (c / (1 + M) ^ 2) + (3 * r₂ / (2 * b)) ^ (c / (1 + M) ^ 2)) := by
  let Q : Set (WithLp 2 (ℂ × V)) := WithLp.ofLp ⁻¹' (D ×ˢ K)
  have hQ : IsCompact Q :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ V).toHomeomorph.isCompact_preimage.2 (hD.prod hK)
  have hGconv (q : WithLp 2 (ℂ × V)) (hq : q ∈ Q) :
      TendstoContDiffAt ℝ 2 (fun n : ℕ ↦ TauCeti.Floer.graphStructure (J n) 0)
        (TauCeti.Floer.graphStructure (J OnePoint.infty) 0) atTop q :=
    tendstoContDiffAt_graphStructure (X := fun _ ↦ 0) hW hJ (fun _ ↦ contDiffOn_const) (hDKW hq)
      (hconv q.ofLp hq) contDiffAt_const.tendstoContDiffAt_const
  obtain ⟨δ, hδ, hneck⟩ := exists_uniform_annulus_oscillation_of_tendstoContDiffAt
    (bubbleGraphForm_reference hg) (hW.preimage (WithLp.prod_continuous_ofLp 2 ℂ V))
    (fun p ↦ TauCeti.Floer.contDiffOn_graphStructure (hJ p) contDiffOn_const) hQ
    (preimage_mono hDKW) hGconv
    (fun p q hq v ↦ TauCeti.Floer.graphStructure_graphStructure (hJsq p _ hq.1 _ hq.2) v)
  refine ⟨δ, hδ, ?_⟩
  intro p u z₀ a b c M ha hc hc1 hM hu hcr htame hJM huK hE r₁ r₂ h₁ h₂ w₁ hw₁ w₂ hw₂
  let U : ℂ → WithLp 2 (ℂ × V) := fun z ↦ WithLp.toLp 2 (z, u z)
  have hdiff (z : ℂ) (hz : z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}) :
      DifferentiableAt ℝ u z := (hu z hz).differentiableAt (by norm_num)
  have hnorm (z : ℂ) (hz : z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}) :
      ‖fderiv ℝ U z 1‖ ^ 2 = 1 + ‖fderiv ℝ u z 1‖ ^ 2 := by
    rw [fderiv_toLp_prodMk_apply differentiableAt_fun_id (hdiff z hz), WithLp.prod_norm_sq_eq_of_L2]
    simp
  have hint : (∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ‖fderiv ℝ U z 1‖ ^ 2) =
      ∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, (1 + ‖fderiv ℝ u z 1‖ ^ 2) :=
    setIntegral_congr_fun (isCompact_setOf_le_norm_sub_le z₀ a b).measurableSet hnorm
  have h := hneck (p := p) (u := U) ha hc
    (fun z hz ↦ WithLp.contDiff_toLp.contDiffAt.comp z ((contDiffAt_id).prodMk (hu z hz)))
    (fun z hz ↦ (TauCeti.Floer.fderiv_toLp_prodMk_I_eq_graphStructure_iff
      (X := 0) (hdiff z hz)).2 (by simpa using hcr z hz))
    (fun z hz ↦ bubbleGraphForm_tame hc1 (htame z hz))
    (fun z hz ↦ graphStructure_zero_norm_le hM (hJM z hz)) huK (by rwa [hint])
    h₁ h₂ w₁ hw₁ w₂ hw₂
  rw [hint] at h
  exact (WithLp.norm_snd_le (x := U w₁ - U w₂)).trans h

end JainFirst.StripCompactness
