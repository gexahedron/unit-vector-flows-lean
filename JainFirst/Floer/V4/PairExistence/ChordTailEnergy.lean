module

public import JainFirst.StripEndscEnergy
import all JainFirst.StripEndEnergy
import all TauCeti.Geometry.Symplectic.AlmostComplex

/-!
# Tail energy for time-dependent tame structures in Darboux coordinates

Uniform compactness of the coordinates gives one positive bound comparing the
vertical speed and symplectic area. The same slice-action inequality applies
even when the tame coefficient depends on strip time.
-/

public noncomputable section

open MeasureTheory Metric Set TauCeti
open scoped ContDiff RealInnerProductSpace

namespace JainFirst.Floer.V4

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- A continuous tame family on a compact parameter and spatial set has uniform
positive coercivity for the same symplectic quadratic pairing. -/
theorem exists_uniform_tameFamily_coercive {Q : Type*} [TopologicalSpace Q]
    (σ : SymplecticForm V) {K : Set Q} (hK : IsCompact K) {J : Q → V →L[ℝ] V}
    (hJ : ContinuousOn J K) (htame : ∀ x ∈ K, ∀ v ≠ 0, 0 < σ v (J x v)) :
    ∃ c > 0, ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ σ v (J x v) := by
  let D := K ×ˢ sphere (0 : V) 1
  let q (p : Q × V) := σ p.2 (J p.1 p.2)
  let B := σ.toBilinForm.toContinuousBilinearMap
  have hD : IsCompact D := hK.prod (isCompact_sphere _ _)
  have hq : ContinuousOn q D := by
    change ContinuousOn (fun p : Q × V ↦ B p.2 (J p.1 p.2)) D
    have hJ' : ContinuousOn (fun p : Q × V ↦ J p.1) D :=
      hJ.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
    exact (continuousOn_const.clm_apply continuous_snd.continuousOn).clm_apply
      (hJ'.clm_apply continuous_snd.continuousOn)
  have hmin : ∃ c > 0, ∀ p ∈ D, c ≤ q p := by
    by_cases hne : D.Nonempty
    · obtain ⟨p, hp, hqmin⟩ := hD.exists_isMinOn hne hq
      have hnorm : ‖p.2‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hp.2
      have hp₀ : p.2 ≠ 0 := by
        intro h
        simp only [h, norm_zero, zero_ne_one] at hnorm
      exact ⟨q p, htame p.1 hp.1 p.2 hp₀, fun r hr ↦ hqmin hr⟩
    · exact ⟨1, one_pos, fun p hp ↦ (hne ⟨p, hp⟩).elim⟩
  obtain ⟨c, hc, hcb⟩ := hmin
  refine ⟨c, hc, fun x hx v ↦ ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  let w := ‖v‖⁻¹ • v
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hw : ‖w‖ = 1 := by simp [w, norm_smul, hvn.ne']
  have hvw : ‖v‖ • w = v := by simp [w, smul_smul, hvn.ne']
  have hxw : (x, w) ∈ D := ⟨hx, by simpa only [mem_sphere, dist_zero_right] using hw⟩
  have hscale : σ v (J x v) = (q (x, w)) * ‖v‖ ^ 2 := by
    conv_lhs => rw [← hvw, map_smul]
    change (B (‖v‖ • w)) (‖v‖ • J x w) = B w (J x w) * ‖v‖ ^ 2
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [hscale]
  exact mul_le_mul_of_nonneg_right (hcb (x, w) hxw) (sq_nonneg _)

/-- In a fixed Darboux end chart, a time-dependent tame family and transverse
linear trace planes give exponential tail energy. The positive energy exponent
depends on the compact coordinate region and the transverse slice gap. -/
theorem exists_stripEnd_areaTail_le_exp_of_timeDependentTame
    {σ : SymplecticForm V} {J₀ : V →L[ℝ] V} {L₀ L₁ : Submodule ℝ V}
    {u : ℝ × ℝ → V} {a γ : ℝ}
    (hJ₀ : ∀ w, ‖J₀ w‖ = ‖w‖) (hσ : ∀ v w, σ v w = -⟪v, J₀ w⟫)
    (hgap : IsStripSpectralGap J₀ L₀ L₁ γ)
    (hL₀ : σ.IsIsotropic L₀) (hL₁ : σ.IsIsotropic L₁)
    (hu : ContDiffOn ℝ 2 u (Ici a ×ˢ Icc (0 : ℝ) 1))
    (hu₀ : ∀ s ≥ a, u (s, 0) ∈ L₀) (hu₁ : ∀ s ≥ a, u (s, 1) ∈ L₁)
    {J : ℝ × V → V →L[ℝ] V} {K : Set V} (hK : IsCompact K)
    (hJ : ContinuousOn J (Icc (0 : ℝ) 1 ×ˢ K))
    (htame : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, ∀ v ≠ 0, 0 < σ v (J (t, y) v))
    (hmap : MapsTo u (Ici a ×ˢ Icc (0 : ℝ) 1) K)
    (hCR : ∀ z ∈ Ici a ×ˢ Icc (0 : ℝ) 1,
      fderivWithin ℝ u (Ici a ×ˢ Icc (0 : ℝ) 1) z (1, 0) =
        -J (z.2, u z) (fderivWithin ℝ u (Ici a ×ˢ Icc (0 : ℝ) 1) z (0, 1)))
    {e : ℝ × ℝ → ℝ} (he : IntegrableOn e (Ici a ×ˢ Icc (0 : ℝ) 1))
    (harea : ∀ z ∈ Ici a ×ˢ Icc (0 : ℝ) 1, e z =
      σ (fderivWithin ℝ u (Ici a ×ˢ Icc (0 : ℝ) 1) z (1, 0))
        (fderivWithin ℝ u (Ici a ×ˢ Icc (0 : ℝ) 1) z (0, 1))) :
    ∃ α > 0, ∀ s ≥ a, (∫ z in Ici s ×ˢ Icc (0 : ℝ) 1, e z) ≤
      (∫ z in Ici a ×ˢ Icc (0 : ℝ) 1, e z) * Real.exp (-α * (s - a)) := by
  obtain ⟨c, hc, hcoercive⟩ := exists_uniform_tameFamily_coercive σ
    (isCompact_Icc.prod hK) hJ (fun q hq v hv ↦ htame q.1 hq.1 q.2 hq.2 v hv)
  have hbound z (hz : z ∈ Ici a ×ˢ Icc (0 : ℝ) 1) :
      c * ‖fderivWithin ℝ u (Ici a ×ˢ Icc (0 : ℝ) 1) z (0, 1)‖ ^ 2 ≤ e z := by
    have h := hcoercive (z.2, u z) ⟨hz.2, hmap hz⟩
      (fderivWithin ℝ u (Ici a ×ˢ Icc (0 : ℝ) 1) z (0, 1))
    rw [harea z hz, hCR z hz]
    refine h.trans_eq ?_
    rw [← σ.neg_eq (J (z.2, u z) _)]
    change -(σ.toBilinForm _ _) = σ.toBilinForm (-_) _
    exact (DFunLike.congr_fun (map_neg σ.toBilinForm _) _).symm
  exact ⟨2 * (c * γ), mul_pos (by norm_num) (mul_pos hc hgap.1),
    stripEnd_areaTail_le_exp_of_coercive hc hJ₀ hσ hgap hL₀ hL₁ hu hu₀ hu₁ he harea hbound⟩

end JainFirst.Floer.V4
