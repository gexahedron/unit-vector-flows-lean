module

public import JainFirst.Pairwise.TrineHeightCriticalNeckBoundaryDecay
public import JainFirst.BubbleHalfAnnulusEnergy
import all JainFirst.CompactnessG3cBoundaryRemoval
import all TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Neck

/-!
# Uniform pointwise decay on a closed finite half-annulus

The interior and boundary mean-value inequalities combine with the actual
finite-half-annulus energy decay. The estimate holds on the entire closed
half-annulus, including both real rays, without extension across its hole.
One threshold works for every member of the converging family.
-/

@[expose] public noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Metric Real Set Topology TauCeti
open scoped OnePoint InnerProductSpace

namespace JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- One threshold gives pointwise decay throughout every closed finite
boundary neck in the converging family. -/
theorem exists_uniform_halfAnnulus_pointwise
    {J : OnePoint ℕ → V → V →L[ℝ] V} {W K : Set V} {L : Submodule ℝ V}
    (hW : IsOpen W) (hJ : ∀ p, ContDiffOn ℝ 2 (J p) W)
    (hK : IsCompact K) (hKW : K ⊆ W)
    (hconv : ∀ x ∈ K, TendstoContDiffAt ℝ 2 (fun n : ℕ ↦ J n) (J ∞) atTop x)
    (hJsq : ∀ p, ∀ x ∈ K, ∀ v, J p x (J p x v) = -v)
    (hJL : ∀ p, ∀ x ∈ (L : Set V) ∩ W, ∀ v ∈ L, ∀ w ∈ L, ⟪v, J p x w⟫_ℝ = 0) :
    ∃ δ > 0, ∀ ⦃p : OnePoint ℕ⦄ ⦃u : ℂ → V⦄ ⦃ω : SymplecticForm V⦄
      ⦃O : Set ℂ⦄ ⦃z₀ : ℂ⦄ ⦃a b c M : ℝ⦄,
      0 < a → 0 < c → z₀.im = 0 → IsOpen O →
      {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} ⊆ O →
      ContDiffOn ℝ 3 u (boundaryHalfPlane ∩ O) →
      (∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
        fderivWithin ℝ u boundaryHalfPlane z I =
          J p (u z) (fderivWithin ℝ u boundaryHalfPlane z 1)) →
      (∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ∀ v,
        c * ‖v‖ ^ 2 ≤ ω v (J p (u z) v)) →
      (∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
        ‖J p (u z)‖ ≤ M) →
      (∀ v ∈ L, ∀ w ∈ L, ω v w = 0) →
      (∀ z ∈ O, z.im = 0 → u z ∈ L) →
      (∀ z ∈ {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, u z ∈ K) →
      (∫ z in {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
        ‖fderivWithin ℝ u boundaryHalfPlane z 1‖ ^ 2) < δ →
      ∀ z, 0 ≤ z.im → 2 * a ≤ ‖z - z₀‖ → 3 * ‖z - z₀‖ ≤ 2 * b →
        π * ‖z - z₀‖ ^ 2 * ‖fderivWithin ℝ u boundaryHalfPlane z 1‖ ^ 2 ≤
          2048 * (max (2 * a / ‖z - z₀‖) (3 * ‖z - z₀‖ / (2 * b)) ^
            (2 * c / boundaryPunctureEnergyConstant ω M) *
            ∫ z in {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
              ‖fderivWithin ℝ u boundaryHalfPlane z 1‖ ^ 2) := by
  obtain ⟨δB, hδB, hmeanB⟩ := exists_uniform_boundary_meanValue_of_tendstoContDiffAt
    hW hJ hK hKW hconv hJsq L.isClosed_of_finiteDimensional hJL
  obtain ⟨δI, hδI, hmeanI⟩ :=
    JainFirst.Unconditional.Extraction.SmallEnergy.exists_uniform_meanValue_of_tendstoContDiffAt
      hW hJ hK hKW hconv hJsq
  refine ⟨min δB δI, lt_min hδB hδI, ?_⟩
  intro p u ω O z₀ a b c M ha hc hz₀ hO hSO hu hCR htame hJM hLω huL huK hE z hz hza hzb
  let ρ := ‖z - z₀‖
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  let S := {y : ℂ | 0 ≤ y.im ∧ a ≤ ‖y - z₀‖ ∧ ‖y - z₀‖ ≤ b}
  let T := {y : ℂ | 0 ≤ y.im ∧ ρ / 2 ≤ ‖y - z₀‖ ∧ ‖y - z₀‖ ≤ 3 * ρ / 2}
  have hTS : T ⊆ S := fun y hy ↦ ⟨hy.1, by linarith [hy.2.1], by linarith [hy.2.2]⟩
  have hSc : IsCompact S := by
    apply (isCompact_closedBall z₀ b).of_isClosed_subset
    · exact (isClosed_le continuous_const continuous_im).inter
        ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
          (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
    · exact fun y hy ↦ mem_closedBall_iff_norm.2 hy.2.2
  have hDc : ContinuousOn (fderivWithin ℝ u boundaryHalfPlane) (boundaryHalfPlane ∩ O) :=
    boundary_fderivWithin_continuousOn hO (by norm_num : (1 : WithTop ℕ∞) ≤ 3) hu
  have hEnergy : IntegrableOn (fun y ↦ ‖fderivWithin ℝ u boundaryHalfPlane y 1‖ ^ 2) S :=
    (((hDc.clm_apply continuousOn_const).norm.pow 2).mono
      (fun y (hy : y ∈ S) ↦ ⟨hy.1, hSO hy⟩)).integrableOn_compact hSc
  have hMassT : (∫ y in T, ‖fderivWithin ℝ u boundaryHalfPlane y 1‖ ^ 2) ≤
      ∫ y in S, ‖fderivWithin ℝ u boundaryHalfPlane y 1‖ ^ 2 :=
    setIntegral_mono_set hEnergy (ae_of_all _ fun _ ↦ sq_nonneg _) hTS.eventuallySubset
  have hBound : π * ρ ^ 2 * ‖fderivWithin ℝ u boundaryHalfPlane z 1‖ ^ 2 ≤
      2048 * ∫ y in T, ‖fderivWithin ℝ u boundaryHalfPlane y 1‖ ^ 2 := by
    by_cases hFar : ρ / 8 ≤ z.im
    · have hball : closedBall z (ρ / 16) ⊆ T := by
        intro y hy
        have hdist : ‖y - z‖ ≤ ρ / 16 := mem_closedBall_iff_norm.1 hy
        have him : 0 < y.im := by
          have h := Complex.im_le_norm (z - y)
          rw [Complex.sub_im, norm_sub_rev z y] at h
          linarith
        have h₁ := norm_sub_le_norm_sub_add_norm_sub z y z₀
        have h₂ := norm_sub_le_norm_sub_add_norm_sub y z z₀
        rw [norm_sub_rev z y] at h₁
        exact ⟨him.le, by dsimp [ρ] at *; linarith, by dsimp [ρ] at *; linarith⟩
      have hH (y : ℂ) (hy : y ∈ closedBall z (ρ / 16)) : boundaryHalfPlane ∈ 𝓝 y := by
        have hdist : ‖y - z‖ ≤ ρ / 16 := mem_closedBall_iff_norm.1 hy
        have hi := Complex.im_le_norm (z - y)
        rw [Complex.sub_im, norm_sub_rev z y] at hi
        have hpos : 0 < y.im := by linarith
        exact mem_of_superset ((isOpen_lt continuous_const continuous_im).mem_nhds hpos)
          (fun _ hh ↦ hh.le)
      have hfd (y : ℂ) (hy : y ∈ closedBall z (ρ / 16)) :
          fderivWithin ℝ u boundaryHalfPlane y = fderiv ℝ u y :=
        fderivWithin_of_mem_nhds (hH y hy)
      have hAt (y : ℂ) (hy : y ∈ closedBall z (ρ / 16)) : ContDiffAt ℝ 3 u y :=
        hu.contDiffAt (inter_mem (hH y hy) (hO.mem_nhds (hSO (hTS (hball hy)))))
      have hMass : (∫ y in ball z (ρ / 16), ‖fderiv ℝ u y 1‖ ^ 2) =
          ∫ y in ball z (ρ / 16), ‖fderivWithin ℝ u boundaryHalfPlane y 1‖ ^ 2 :=
        setIntegral_congr_fun measurableSet_ball fun y hy ↦ by rw [hfd y (ball_subset_closedBall hy)]
      have hLocal : (∫ y in ball z (ρ / 16), ‖fderiv ℝ u y 1‖ ^ 2) ≤
          ∫ y in T, ‖fderivWithin ℝ u boundaryHalfPlane y 1‖ ^ 2 := by
        rw [hMass]
        exact setIntegral_mono_set (hEnergy.mono_set hTS) (ae_of_all _ fun _ ↦ sq_nonneg _)
          (ball_subset_closedBall.trans hball).eventuallySubset
      have hm := hmeanI (p := p) (u := u) (z₀ := z) (r := ρ / 16) (by positivity)
        (fun y hy ↦ (hAt y (ball_subset_closedBall hy)).contDiffWithinAt)
        (fun y hy ↦ ((hAt y hy).continuousAt_fderiv (by norm_num)).clm_apply
          continuousAt_const |>.continuousWithinAt)
        (fun y hy ↦ by
          have h := hCR y (hTS (hball (ball_subset_closedBall hy)))
          rwa [hfd y (ball_subset_closedBall hy)] at h)
        (fun y hy ↦ huK y (hTS (hball (ball_subset_closedBall hy))))
        ((hLocal.trans hMassT).trans_lt (hE.trans_le (min_le_right _ _)))
      rw [← hfd z (mem_closedBall_self (by positivity))] at hm
      calc
        _ = 256 * (π * (ρ / 16) ^ 2 * ‖fderivWithin ℝ u boundaryHalfPlane z 1‖ ^ 2) := by ring
        _ ≤ 256 * (8 * ∫ y in ball z (ρ / 16), ‖fderiv ℝ u y 1‖ ^ 2) := by gcongr
        _ ≤ _ := by linarith
    · have hNear : z.im < ρ / 8 := lt_of_not_ge hFar
      let x : ℂ := (z.re : ℂ)
      have hx : x.im = 0 := by simp [x]
      have hxz : ‖x - z‖ = z.im := by
        have he : x - z = -(z.im • I) := by
          dsimp [x]
          rw [eq_neg_iff_add_eq_zero]
          apply Complex.ext <;> simp
        rw [he, norm_neg, norm_smul, norm_I, mul_one, Real.norm_eq_abs, abs_of_nonneg hz]
      have hxnorm : ‖x - z₀‖ ≤ ρ := by
        have he : x - z₀ = ((z - z₀).re : ℂ) := by apply Complex.ext <;> simp [x, hz₀]
        rw [he, Complex.norm_real, Real.norm_eq_abs]
        exact Complex.abs_re_le_norm _
      have hxlow : 7 * ρ / 8 < ‖x - z₀‖ := by
        have h := norm_sub_le_norm_sub_add_norm_sub z x z₀
        rw [norm_sub_rev z x, hxz] at h
        dsimp only [ρ] at *
        linarith
      have hball : boundaryHalfPlane ∩ closedBall x (ρ / 4) ⊆ T := by
        intro y hy
        have hdist : ‖y - x‖ ≤ ρ / 4 := mem_closedBall_iff_norm.1 hy.2
        have h₁ := norm_sub_le_norm_sub_add_norm_sub x y z₀
        have h₂ := norm_sub_le_norm_sub_add_norm_sub y x z₀
        rw [norm_sub_rev x y] at h₁
        exact ⟨hy.1, by linarith, by linarith⟩
      have hballs : ball z (ρ / 8) ⊆ ball x (ρ / 4) := by
        intro y hy
        have hy' : ‖y - z‖ < ρ / 8 := mem_ball_iff_norm.1 hy
        have h := norm_sub_le_norm_sub_add_norm_sub y z x
        rw [norm_sub_rev z x, hxz] at h
        exact mem_ball_iff_norm.2 (by linarith)
      have hlocal : boundaryHalfPlane ∩ ball x (ρ / 4) ⊆ T :=
        (inter_subset_inter_right _ ball_subset_closedBall).trans hball
      have hLocal : (∫ y in boundaryHalfPlane ∩ ball x (ρ / 4),
          ‖fderivWithin ℝ u boundaryHalfPlane y 1‖ ^ 2) ≤
            ∫ y in T, ‖fderivWithin ℝ u boundaryHalfPlane y 1‖ ^ 2 :=
        setIntegral_mono_set (hEnergy.mono_set hTS) (ae_of_all _ fun _ ↦ sq_nonneg _)
          hlocal.eventuallySubset
      have hm := hmeanB (p := p) (u := u) hx hz (by positivity : 0 ≤ ρ / 8) hballs
        (hu.mono (fun y hy ↦ ⟨hy.1, hSO (hTS (hlocal hy))⟩))
        ((hDc.clm_apply continuousOn_const).mono
          (fun y hy ↦ ⟨hy.1, hSO (hTS (hball hy))⟩))
        (fun y hy ↦ hCR y (hTS (hlocal hy)))
        (fun y hy hy0 ↦ huL y (hSO (hTS (hlocal ⟨hy0.ge, hy⟩))) hy0)
        (fun y hy ↦ huK y (hTS (hlocal hy)))
        ((hLocal.trans hMassT).trans_lt (hE.trans_le (min_le_left _ _)))
      have hNonneg : 0 ≤ ∫ y in T, ‖fderivWithin ℝ u boundaryHalfPlane y 1‖ ^ 2 := by positivity
      calc
        _ = 64 * (π * (ρ / 8) ^ 2 * ‖fderivWithin ℝ u boundaryHalfPlane z 1‖ ^ 2) := by ring
        _ ≤ 64 * (16 * ∫ y in boundaryHalfPlane ∩ ball x (ρ / 4),
            ‖fderivWithin ℝ u boundaryHalfPlane y 1‖ ^ 2) := by gcongr
        _ ≤ _ := by linarith
  have hdecay := halfAnnulus_dirichletEnergy_le_rpow_mul (ω := ω) hc ha hz₀ hO hSO
    (hu.of_le (by norm_num)) hCR htame hJM hLω huL
    (r₁ := ρ / 2) (r₂ := 3 * ρ / 2) (by linarith) (by linarith) (by linarith)
  have hRat₁ : a / (ρ / 2) = 2 * a / ρ := by field_simp
  have hRat₂ : 3 * ρ / 2 / b = 3 * ρ / (2 * b) := div_div _ _ _
  rw [hRat₁, hRat₂] at hdecay
  refine hBound.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2048))
  simpa only [T, ρ, boundaryHalfPlane] using hdecay

end JainFirst.StripCompactness
