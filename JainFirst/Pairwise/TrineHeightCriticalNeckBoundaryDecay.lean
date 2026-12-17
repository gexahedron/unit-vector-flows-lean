module

public import JainFirst.Pairwise.TrineHeightCriticalNeckMeanValue
public import JainFirst.BubbleHalfAnnulusEnergy
import all JainFirst.CompactnessG3cBoundaryRemoval
import all TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Neck

/-!
# Uniform decay on the real boundary of a finite half-annulus

The common boundary mean-value threshold combines with finite-half-annulus
energy decay. No map extends across the missing half-disc. The estimate
uses the original within derivative on both real boundary rays and is
uniform for a family converging in `C²` on its common compact image.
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

/-- One threshold gives pointwise decay along both real sides of every
finite boundary neck in the converging family. -/
theorem exists_uniform_halfAnnulus_boundary_pointwise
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
      ∀ z, z.im = 0 → 2 * a ≤ ‖z - z₀‖ → 3 * ‖z - z₀‖ ≤ 2 * b →
        π * ‖z - z₀‖ ^ 2 * ‖fderivWithin ℝ u boundaryHalfPlane z 1‖ ^ 2 ≤
          256 * (max (2 * a / ‖z - z₀‖) (3 * ‖z - z₀‖ / (2 * b)) ^
            (2 * c / boundaryPunctureEnergyConstant ω M) *
            ∫ z in {z : ℂ | 0 ≤ z.im ∧ a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
              ‖fderivWithin ℝ u boundaryHalfPlane z 1‖ ^ 2) := by
  obtain ⟨δ, hδ, hmean⟩ := exists_uniform_boundary_meanValue_of_tendstoContDiffAt
    hW hJ hK hKW hconv hJsq L.isClosed_of_finiteDimensional hJL
  refine ⟨δ, hδ, ?_⟩
  intro p u ω O z₀ a b c M ha hc hz₀ hO hSO hu hCR htame hJM hLω huL huK hE z hz hza hzb
  let ρ := ‖z - z₀‖
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  let S := {y : ℂ | 0 ≤ y.im ∧ a ≤ ‖y - z₀‖ ∧ ‖y - z₀‖ ≤ b}
  let T := {y : ℂ | 0 ≤ y.im ∧ ρ / 2 ≤ ‖y - z₀‖ ∧ ‖y - z₀‖ ≤ 3 * ρ / 2}
  have hTS : T ⊆ S := fun y hy ↦ ⟨hy.1, by linarith [hy.2.1], by linarith [hy.2.2]⟩
  have hball : boundaryHalfPlane ∩ closedBall z (ρ / 4) ⊆ T := by
    intro y hy
    have hdist : ‖y - z‖ ≤ ρ / 4 := mem_closedBall_iff_norm.1 hy.2
    have h₁ := norm_sub_le_norm_sub_add_norm_sub z y z₀
    have h₂ := norm_sub_le_norm_sub_add_norm_sub y z z₀
    rw [norm_sub_rev z y] at h₁
    exact ⟨hy.1, by dsimp [ρ] at *; linarith, by dsimp [ρ] at *; linarith⟩
  have hlocal : boundaryHalfPlane ∩ ball z (ρ / 4) ⊆ S :=
    ((inter_subset_inter_right _ ball_subset_closedBall).trans hball).trans hTS
  have hlocalO : boundaryHalfPlane ∩ ball z (ρ / 4) ⊆ boundaryHalfPlane ∩ O :=
    fun y hy ↦ ⟨hy.1, hSO (hlocal hy)⟩
  have hclosedO : boundaryHalfPlane ∩ closedBall z (ρ / 4) ⊆ boundaryHalfPlane ∩ O :=
    fun y hy ↦ ⟨hy.1, hSO (hTS (hball hy))⟩
  have hSc : IsCompact S := by
    apply (isCompact_closedBall z₀ b).of_isClosed_subset
    · exact (isClosed_le continuous_const continuous_im).inter
        ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
          (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
    · exact fun y hy ↦ mem_closedBall_iff_norm.2 hy.2.2
  have hDc := boundary_fderivWithin_continuousOn hO (by norm_num : (1 : WithTop ℕ∞) ≤ 3) hu
  have hEnergy : IntegrableOn (fun y ↦ ‖fderivWithin ℝ u boundaryHalfPlane y 1‖ ^ 2) S :=
    (((hDc.clm_apply continuousOn_const).norm.pow 2).mono
      (fun y (hy : y ∈ S) ↦ ⟨hy.1, hSO hy⟩)).integrableOn_compact hSc
  have hMassT : (∫ y in T, ‖fderivWithin ℝ u boundaryHalfPlane y 1‖ ^ 2) ≤
      ∫ y in S, ‖fderivWithin ℝ u boundaryHalfPlane y 1‖ ^ 2 :=
    setIntegral_mono_set hEnergy (ae_of_all _ fun _ ↦ sq_nonneg _) hTS.eventuallySubset
  have hMassLocal : (∫ y in boundaryHalfPlane ∩ ball z (ρ / 4),
      ‖fderivWithin ℝ u boundaryHalfPlane y 1‖ ^ 2) ≤
        ∫ y in T, ‖fderivWithin ℝ u boundaryHalfPlane y 1‖ ^ 2 :=
    setIntegral_mono_set (hEnergy.mono_set hTS) (ae_of_all _ fun _ ↦ sq_nonneg _)
      ((inter_subset_inter_right _ ball_subset_closedBall).trans hball).eventuallySubset
  have hm := hmean (p := p) (u := u) hz hz.ge (by positivity : 0 ≤ ρ / 4)
    (Subset.rfl : ball z (ρ / 4) ⊆ ball z (ρ / 4))
    (hu.mono hlocalO) ((hDc.clm_apply continuousOn_const).mono hclosedO)
    (fun y hy ↦ hCR y (hlocal hy))
    (fun y hy hy0 ↦ huL y (hSO (hlocal ⟨hy0.ge, hy⟩)) hy0)
    (fun y hy ↦ huK y (hlocal hy)) ((hMassLocal.trans hMassT).trans_lt hE)
  have hdecay := halfAnnulus_dirichletEnergy_le_rpow_mul (ω := ω) hc ha hz₀ hO hSO
    (hu.of_le (by norm_num)) hCR htame hJM hLω huL
    (r₁ := ρ / 2) (r₂ := 3 * ρ / 2) (by linarith) (by linarith) (by linarith)
  have hRat₁ : a / (ρ / 2) = 2 * a / ρ := by field_simp
  have hRat₂ : 3 * ρ / 2 / b = 3 * ρ / (2 * b) := div_div _ _ _
  rw [hRat₁, hRat₂] at hdecay
  calc
    π * ρ ^ 2 * ‖fderivWithin ℝ u boundaryHalfPlane z 1‖ ^ 2 =
        16 * (π * (ρ / 4) ^ 2 * ‖fderivWithin ℝ u boundaryHalfPlane z 1‖ ^ 2) := by ring
    _ ≤ 16 * (16 * ∫ y in boundaryHalfPlane ∩ ball z (ρ / 4),
        ‖fderivWithin ℝ u boundaryHalfPlane y 1‖ ^ 2) := by gcongr
    _ ≤ 256 * ∫ y in T, ‖fderivWithin ℝ u boundaryHalfPlane y 1‖ ^ 2 := by linarith
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 256)
      simpa only [T, ρ, boundaryHalfPlane] using hdecay

end JainFirst.StripCompactness
