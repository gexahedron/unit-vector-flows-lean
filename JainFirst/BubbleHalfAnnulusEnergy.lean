module

public import JainFirst.CompactnessG3cBoundaryRemoval
import all JainFirst.CompactnessG3cBoundaryRemoval
import all JainFirst.CompactnessG3cHalfAnnulus
import all TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Neck

/-!
# Physical finite half-annulus energy with source-dependent structures

The endpoint action estimate applies to a finite bubble neck. The structure may
vary with the source: only its actual Cauchy--Riemann identity, taming constant and
operator bound along the map enter. No punctured-disc extension is assumed.
-/

public noncomputable section

open Bornology Complex Filter MeasureTheory Metric Set TauCeti
open scoped Real RealInnerProductSpace Topology

namespace JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {u : ℂ → V} {A : ℂ → V →L[ℝ] V} {L : Submodule ℝ V} {x₀ : ℂ} {c M : ℝ}

private theorem angularEnergy_le_of_sourceDependent_structure {D : ℂ → ℂ →L[ℝ] V} {z₀ : ℂ} {r α β : ℝ} (hr : 0 ≤ r)
    (hαβ : α ≤ β) (hD : ContinuousOn (fun θ ↦ D (circleMap z₀ r θ)) (Icc α β))
    (hCR : ∀ θ ∈ Icc α β,
      D (circleMap z₀ r θ) I = A (circleMap z₀ r θ) (D (circleMap z₀ r θ) 1))
    (hJ : ∀ θ ∈ Icc α β, ‖A (circleMap z₀ r θ)‖ ≤ M) :
    (∫ θ in α..β, ‖D (circleMap z₀ r θ) (circleMap 0 r θ * I)‖ ^ 2) ≤
      (1 + M) ^ 2 * r ^ 2 * ∫ θ in α..β, ‖D (circleMap z₀ r θ) 1‖ ^ 2 := by
  have hcont : ContinuousOn (fun θ ↦ ‖D (circleMap z₀ r θ) (circleMap 0 r θ * I)‖ ^ 2) (Icc α β) :=
    (hD.clm_apply ((continuous_circleMap 0 r).mul continuous_const).continuousOn).norm.pow 2
  have hbcont : ContinuousOn (fun θ ↦ ‖D (circleMap z₀ r θ) 1‖ ^ 2) (Icc α β) :=
    (hD.clm_apply continuousOn_const).norm.pow 2
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hαβ (hcont.intervalIntegrable_of_Icc hαβ)
    ((hbcont.const_mul _).intervalIntegrable_of_Icc hαβ)
  intro θ hθ
  have hs : ‖D (circleMap z₀ r θ) (circleMap 0 r θ * I)‖ ≤
      (1 + M) * r * ‖D (circleMap z₀ r θ) 1‖ := by
    calc _ ≤ ‖D (circleMap z₀ r θ)‖ * ‖circleMap 0 r θ * I‖ := (D (circleMap z₀ r θ)).le_opNorm _
      _ ≤ ((1 + M) * ‖D (circleMap z₀ r θ) 1‖) * r := by
          rw [norm_mul, norm_I, mul_one, norm_circleMap_zero, abs_of_nonneg hr]
          gcongr
          exact (D (circleMap z₀ r θ)).norm_le_of_apply_I_eq (hCR θ hθ) (hJ θ hθ) le_rfl
      _ = _ := by ring
  calc
    _ ≤ ((1 + M) * r * ‖D (circleMap z₀ r θ) 1‖) ^ 2 := by
      gcongr
    _ = _ := by ring


variable [FiniteDimensional ℝ V] {ω : SymplecticForm V}

/-- The actual finite half-annulus Dirichlet energy is bounded by the two physical
endpoint circle densities, uniformly for source-dependent structures. -/
theorem halfAnnulus_dirichletEnergy_le_endpointDensities
    {O : Set ℂ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hx₀ : x₀.im = 0)
    (hO : IsOpen O) (hSO : {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b} ⊆ O)
    (hu : ContDiffOn ℝ 2 u ({z : ℂ | 0 ≤ z.im} ∩ O))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b},
      fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} z I = A z (fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} z 1))
    (htame : ∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b}, ∀ v,
      c * ‖v‖ ^ 2 ≤ ω v (A z v))
    (hJ : ∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b}, ‖A z‖ ≤ M)
    (hLω : ∀ v ∈ L, ∀ w ∈ L, ω v w = 0) (huL : ∀ z ∈ O, z.im = 0 → u z ∈ L) :
    2 * c * (∫ z in {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b},
        ‖fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} z 1‖ ^ 2) ≤
      (boundaryPunctureEnergyConstant ω M) * (b * (b * ∫ θ in 0..π,
          ‖fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} (circleMap x₀ b θ) 1‖ ^ 2) +
        a * (a * ∫ θ in 0..π, ‖fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} (circleMap x₀ a θ) 1‖ ^ 2)) := by
  set S := {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b}
  let D := fderivWithin ℝ u {z : ℂ | 0 ≤ z.im}
  have hSc : IsCompact S := by
    have hnorm : Continuous fun z : ℂ ↦ ‖z - x₀‖ := by fun_prop
    exact (isCompact_closedBall x₀ b).of_isClosed_subset
      (isClosed_upper.inter ((isClosed_le continuous_const hnorm).inter
        (isClosed_le hnorm continuous_const))) fun z hz ↦ mem_closedBall_iff_norm.2 hz.2.2
  have hDu : ContinuousOn D S :=
    (boundary_fderivWithin_continuousOn hO (by norm_num) hu).mono
      fun z hz ↦ ⟨hz.1, hSO hz⟩
  have hE : IntegrableOn (fun z ↦ c * ‖D z 1‖ ^ 2) S :=
    (continuousOn_const.mul ((hDu.clm_apply continuousOn_const).norm.pow 2)).integrableOn_compact
      hSc
  have harea : IntegrableOn (fun z ↦ ω (D z 1) (D z I)) S :=
    (ω.continuousOn_apply_comp (hDu.clm_apply continuousOn_const)
      (hDu.clm_apply continuousOn_const)).integrableOn_compact hSc
  have hmono := setIntegral_mono_on hE harea hSc.measurableSet fun z hz ↦ by
    change c * ‖D z 1‖ ^ 2 ≤ ω (D z 1) (fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} z I)
    rw [hCR z hz]
    exact htame z hz (D z 1)
  rw [integral_const_mul] at hmono
  let action (r : ℝ) := ∫ θ in 0..π, ω (u (circleMap x₀ r θ))
    (D (circleMap x₀ r θ) (circleMap 0 r θ * I))
  have hStokes : (∫ z in S, ω (D z 1) (D z I)) = (1 / 2 : ℝ) * (action b - action a) := by
    simpa only [hx₀] using symplecticArea_upperHalfAnnulus_eq ω x₀ hO ha hab
      (by simpa only [hx₀] using hSO) (by simpa only [hx₀] using hu) hLω
      (by simpa only [hx₀] using huL)
  let density (r : ℝ) := r * (r * ∫ θ in 0..π, ‖D (circleMap x₀ r θ) 1‖ ^ 2)
  have hdens (r : ℝ) (hr : r ∈ Icc a b) :
      |action r| ≤ boundaryPunctureEnergyConstant ω M * density r := by
    have hr₀ : 0 ≤ r := ha.trans hr.1
    have hmem (θ : ℝ) (hθ : θ ∈ Icc 0 π) : circleMap x₀ r θ ∈ S := by
      refine ⟨?_, circleMap_mem_setOf_le_norm_sub_le ha hr θ⟩
      have hs := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
      simpa [circleMap, Complex.exp_mul_I, Complex.mul_im, ← Complex.ofReal_sin, hx₀] using
        mul_nonneg hr₀ hs
    have hO' (θ : ℝ) (hθ : θ ∈ Icc 0 π) : circleMap x₀ r θ ∈ O := hSO (hmem θ hθ)
    have hArc : |action r| ≤ (‖ω.toBilinForm.toContinuousBilinearMap‖ * π) *
        (∫ θ in 0..π, ‖D (circleMap x₀ r θ) (circleMap 0 r θ * I)‖ ^ 2) := by
      simpa only [action, D, hx₀] using
        abs_symplecticAction_upperHalfCircle_le ω hO hr₀ hO'
          (by simpa only [hx₀] using hu) hLω (by simpa only [hx₀] using huL)
    have hAngle := angularEnergy_le_of_sourceDependent_structure hr₀ Real.pi_pos.le
      (hDu.comp (continuous_circleMap x₀ r).continuousOn hmem)
      (fun θ hθ ↦ hCR _ (hmem θ hθ)) (fun θ hθ ↦ hJ _ (hmem θ hθ))
    have hnonneg : 0 ≤ density r :=
      mul_nonneg hr₀ (mul_nonneg hr₀ (intervalIntegral.integral_nonneg
        Real.pi_pos.le fun _ _ ↦ sq_nonneg _))
    refine (hArc.trans (mul_le_mul_of_nonneg_left hAngle (by positivity))).trans ?_
    simp only [density, boundaryPunctureEnergyConstant] at hnonneg ⊢
    nlinarith [mul_nonneg (sq_nonneg (1 + M)) hnonneg]
  have habs : action b - action a ≤ |action b| + |action a| :=
    (le_abs_self _).trans (abs_sub _ _)
  have hbound := habs.trans (add_le_add (hdens b ⟨hab, le_rfl⟩) (hdens a ⟨le_rfl, hab⟩))
  rw [← mul_add] at hbound
  exact (by linarith [hmono, hStokes] :
    2 * c * (∫ z in S, ‖D z 1‖ ^ 2) ≤ action b - action a).trans hbound

/-- Removing logarithmic collars of length `T` from both ends of a finite
half-annulus decreases its real-direction energy by an exponential factor.
The almost-complex structure may depend on the source. The estimate uses its
actual Cauchy--Riemann identity, taming and operator bounds, and the fixed
isotropic linear boundary condition; it assumes no extension across the hole. -/
theorem halfAnnulus_dirichletEnergy_le_exp_mul
    {O : Set ℂ} {a b T : ℝ} (hc : 0 < c) (ha : 0 < a) (hx₀ : x₀.im = 0)
    (hO : IsOpen O) (hSO : {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b} ⊆ O)
    (hu : ContDiffOn ℝ 2 u ({z : ℂ | 0 ≤ z.im} ∩ O))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b},
      fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} z I = A z (fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} z 1))
    (htame : ∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b}, ∀ v,
      c * ‖v‖ ^ 2 ≤ ω v (A z v))
    (hJ : ∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b}, ‖A z‖ ≤ M)
    (hLω : ∀ v ∈ L, ∀ w ∈ L, ω v w = 0) (huL : ∀ z ∈ O, z.im = 0 → u z ∈ L)
    (hT : 0 ≤ T) (hTab : a * Real.exp T ≤ b * Real.exp (-T)) :
    (∫ z in {z : ℂ | 0 ≤ z.im ∧ a * Real.exp T ≤ ‖z - x₀‖ ∧
        ‖z - x₀‖ ≤ b * Real.exp (-T)}, ‖fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} z 1‖ ^ 2) ≤
      Real.exp (-(2 * c / boundaryPunctureEnergyConstant ω M * T)) *
        ∫ z in {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b},
          ‖fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} z 1‖ ^ 2 := by
  have hT' := TauCeti.SymplecticForm.radii_mem ha hTab ⟨hT, le_rfl⟩
  have hab : a ≤ b := hT'.1.trans (hT'.2.1.trans hT'.2.2)
  have hM : 0 ≤ M := (norm_nonneg _).trans
    (hJ (circleMap x₀ a 0) (by
      simpa only [hx₀] using JainFirst.circleMap_mem_upperHalfAnnulus (z₀ := x₀) ha.le
        (show a ∈ Icc a b from ⟨le_rfl, hab⟩) (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl, Real.pi_pos.le⟩)))
  have hden : 0 < boundaryPunctureEnergyConstant ω M :=
    boundaryPunctureEnergyConstant_pos hM
  have hrate : 0 < 2 * c / boundaryPunctureEnergyConstant ω M := div_pos (by positivity) hden
  have hsub {r₁ r₂ : ℝ} (h₁ : a ≤ r₁) (h₂ : r₂ ≤ b) :
      {z : ℂ | 0 ≤ z.im ∧ r₁ ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ r₂} ⊆
        {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b} :=
    fun _ hz ↦ ⟨hz.1, h₁.trans hz.2.1, hz.2.2.trans h₂⟩
  have hDu : ContinuousOn (fderivWithin ℝ u {z : ℂ | 0 ≤ z.im})
      {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b} :=
    (boundary_fderivWithin_continuousOn hO (by norm_num) hu).mono
      (show {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b} ⊆
        {z : ℂ | 0 ≤ z.im} ∩ O from fun z hz ↦ ⟨hz.1, hSO hz⟩)
  have he : ContinuousOn
      (fun z ↦ ‖fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} z 1‖ ^ 2)
      {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b} :=
    (hDu.clm_apply continuousOn_const).norm.pow 2
  let G : ℝ → ℝ := fun r ↦ r * ∫ θ in 0..π,
    ‖fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} (circleMap x₀ r θ) 1‖ ^ 2
  have hpolar (r₁ r₂ : ℝ) (h₁ : a ≤ r₁) (h₁₂ : r₁ ≤ r₂) (h₂ : r₂ ≤ b) :
      (∫ z in {z : ℂ | 0 ≤ z.im ∧ r₁ ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ r₂},
        ‖fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} z 1‖ ^ 2) = ∫ r in r₁..r₂, G r := by
    simpa only [hx₀, smul_eq_mul] using
      JainFirst.integral_upperHalfAnnulus_eq_integral_circleMap
        (f := fun z ↦ ‖fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} z 1‖ ^ 2)
        (z₀ := x₀) (a := r₁) (b := r₂)
        (ha.le.trans h₁) h₁₂
        (by simpa only [hx₀] using he.mono (hsub h₁ h₂))
  have hG : ContinuousOn G (Icc a b) := by
    simpa only [hx₀, smul_eq_mul] using
      JainFirst.continuousOn_smul_integral_comp_circleMap_zero_pi
        (f := fun z ↦ ‖fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} z 1‖ ^ 2)
        (z₀ := x₀) (a := a) (b := b)
        (by simpa only [hx₀] using he) ha.le
  have hkey := TauCeti.SymplecticForm.exp_mul_integral_le_integral
    (κ := 2 * c / boundaryPunctureEnergyConstant ω M) ha hT hTab hG fun t ht ↦ by
      obtain ⟨h₁, h₁₂, h₂⟩ := TauCeti.SymplecticForm.radii_mem ha hTab (Ioo_subset_Icc_self ht)
      have hbd := halfAnnulus_dirichletEnergy_le_endpointDensities (ω := ω)
        (ha.le.trans h₁) h₁₂ hx₀ hO (fun _ hz ↦ hSO (hsub h₁ h₂ hz)) hu
        (fun z hz ↦ hCR z (hsub h₁ h₂ hz)) (fun z hz ↦ htame z (hsub h₁ h₂ hz))
        (fun z hz ↦ hJ z (hsub h₁ h₂ hz)) hLω huL
      rw [hpolar _ _ h₁ h₁₂ h₂] at hbd
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      simpa only [G, mul_assoc, mul_comm, mul_left_comm] using hbd
  rw [← hpolar _ _ hT'.1 hT'.2.1 hT'.2.2, ← hpolar _ _ le_rfl hab le_rfl] at hkey
  have hexp : 0 < Real.exp (2 * c / boundaryPunctureEnergyConstant ω M * T) :=
    zero_lt_one.trans_le (Real.one_le_exp (mul_nonneg hrate.le hT))
  rwa [Real.exp_neg (2 * c / boundaryPunctureEnergyConstant ω M * T), inv_mul_eq_div,
    le_div_iff₀' hexp]

/-- The finite half-annulus decay estimate for any nested pair of radii. Its
factor records the smaller logarithmic distance to the two original ends. -/
theorem halfAnnulus_dirichletEnergy_le_rpow_mul
    {O : Set ℂ} {a b r₁ r₂ : ℝ} (hc : 0 < c) (ha : 0 < a) (hx₀ : x₀.im = 0)
    (hO : IsOpen O) (hSO : {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b} ⊆ O)
    (hu : ContDiffOn ℝ 2 u ({z : ℂ | 0 ≤ z.im} ∩ O))
    (hCR : ∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b},
      fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} z I = A z (fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} z 1))
    (htame : ∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b}, ∀ v,
      c * ‖v‖ ^ 2 ≤ ω v (A z v))
    (hJ : ∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b}, ‖A z‖ ≤ M)
    (hLω : ∀ v ∈ L, ∀ w ∈ L, ω v w = 0) (huL : ∀ z ∈ O, z.im = 0 → u z ∈ L)
    (h₁ : a ≤ r₁) (h₁₂ : r₁ ≤ r₂) (h₂ : r₂ ≤ b) :
    (∫ z in {z : ℂ | 0 ≤ z.im ∧ r₁ ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ r₂},
      ‖fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} z 1‖ ^ 2) ≤
      max (a / r₁) (r₂ / b) ^ (2 * c / boundaryPunctureEnergyConstant ω M) *
        ∫ z in {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b},
          ‖fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} z 1‖ ^ 2 := by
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
  have hdecay := halfAnnulus_dirichletEnergy_le_exp_mul hc ha hx₀ hO hSO hu hCR htame hJ
    hLω huL hT (h₁T.trans (h₁₂.trans h₂T))
  have hsub : {z : ℂ | 0 ≤ z.im ∧ r₁ ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ r₂} ⊆
      {z : ℂ | 0 ≤ z.im ∧ a * Real.exp T ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b * Real.exp (-T)} :=
    fun _ hz ↦ ⟨hz.1, h₁T.trans hz.2.1, hz.2.2.trans h₂T⟩
  have hleft : a ≤ a * Real.exp T := le_mul_of_one_le_right ha.le (Real.one_le_exp hT)
  have hright : b * Real.exp (-T) ≤ b := mul_le_of_le_one_right hb.le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hT))
  have hcompact : IsCompact
      {z : ℂ | 0 ≤ z.im ∧ a * Real.exp T ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b * Real.exp (-T)} := by
    simpa only [hx₀] using
      (isCompact_setOf_le_norm_sub_le x₀ (a * Real.exp T) (b * Real.exp (-T))).of_isClosed_subset
        (JainFirst.isClosed_upperHalfAnnulus x₀ _ _) (fun _ hz ↦ hz.2)
  have hDu : ContinuousOn (fderivWithin ℝ u {z : ℂ | 0 ≤ z.im})
      {z : ℂ | 0 ≤ z.im ∧ a * Real.exp T ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b * Real.exp (-T)} :=
    (boundary_fderivWithin_continuousOn hO (by norm_num) hu).mono
      (show {z : ℂ | 0 ≤ z.im ∧ a * Real.exp T ≤ ‖z - x₀‖ ∧
          ‖z - x₀‖ ≤ b * Real.exp (-T)} ⊆ {z : ℂ | 0 ≤ z.im} ∩ O from
        fun z hz ↦ ⟨hz.1, hSO ⟨hz.1, hleft.trans hz.2.1, hz.2.2.trans hright⟩⟩)
  have he : ContinuousOn
      (fun z ↦ ‖fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} z 1‖ ^ 2)
      {z : ℂ | 0 ≤ z.im ∧ a * Real.exp T ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b * Real.exp (-T)} :=
    (hDu.clm_apply continuousOn_const).norm.pow 2
  have hmono := setIntegral_mono_set (μ := volume)
    (he.integrableOn_compact (μ := volume) hcompact)
    (ae_of_all _ fun z ↦ sq_nonneg _) hsub.eventuallySubset
  rw [← hexp, ← Real.exp_mul,
    show -T * (2 * c / boundaryPunctureEnergyConstant ω M) =
      -(2 * c / boundaryPunctureEnergyConstant ω M * T) by ring]
  exact hmono.trans hdecay

end JainFirst.StripCompactness
