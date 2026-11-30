module

public import JainFirst.CompactnessG3bRemovable
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import TauCeti.Analysis.Calculus.FDeriv.Inv
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Normed.Field.Inversion
import TauCeti.Analysis.RCLike.OperatorNorm
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.LinearAlgebra.Complex.Module
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Smooth removal at infinity

Inversion takes the exterior of a disc to a punctured disc, preserves the
Cauchy–Riemann equation and preserves finiteness of the energy. The extended curve
is smooth in the preferred coordinate of the Riemann sphere at infinity.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff Manifold OnePoint TauCeti.ComplexManifold

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {σ : SymplecticForm V} {J₀ : AlmostComplexStructure V}
  {u : ℂ → V} {J : V → V →L[ℝ] V} {R c : ℝ} {W K : Set V} {ℓ : ℕ∞}

private theorem integrableOn_inversion_energy {B : ℝ}
    (hCR : ∀ z ∈ (closedBall (0 : ℂ) R)ᶜ, fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1))
    (hB : ∀ z ∈ (closedBall (0 : ℂ) R)ᶜ, ‖J (u z)‖ ≤ B)
    (henergy : IntegrableOn (fun z ↦ ‖fderiv ℝ u z 1‖ ^ 2) (closedBall 0 R)ᶜ) :
    IntegrableOn (fun z ↦ ‖fderiv ℝ (fun w ↦ u w⁻¹) z 1‖ ^ 2) (ball 0 R⁻¹) := by
  let : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  let D : Set ℂ := ball 0 R⁻¹ \ {0}
  have hmaps := mapsTo_inv_ball_diff_singleton_compl_closedBall (𝕜 := ℂ) R
  have hDm : MeasurableSet D := measurableSet_ball.diff (measurableSet_singleton 0)
  have hfull : IntegrableOn (fun z ↦ ‖fderiv ℝ u z‖ ^ 2) (closedBall 0 R)ᶜ := by
    refine (henergy.const_mul ((1 + B) ^ 2)).mono'
      ((measurable_fderiv ℝ u).norm.pow_const 2).aestronglyMeasurable
      (ae_restrict_of_forall_mem isClosed_closedBall.isOpen_compl.measurableSet fun z hz ↦ ?_)
    rw [norm_pow, norm_norm, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((fderiv ℝ u z).norm_le_of_apply_I_eq (hCR z hz) (hB z hz) le_rfl) 2
  have hD : IntegrableOn (fun z ↦ ‖fderiv ℝ (fun w ↦ u w⁻¹) z‖ ^ 2) D :=
    (integrableOn_norm_fderiv_comp_inv_sq_iff hDm).2 (hfull.mono_set hmaps.image_subset)
  have hD₁ : IntegrableOn (fun z ↦ ‖fderiv ℝ (fun w ↦ u w⁻¹) z 1‖ ^ 2) D := by
    refine hD.mono' ((measurable_fderiv_apply_const ℝ _ 1).norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (by simpa using (fderiv ℝ (fun w ↦ u w⁻¹) z).le_opNorm (1 : ℂ)) 2
  exact hD₁.congr_set_ae (sdiff_null_ae_eq_self (measure_singleton 0)).symm

open Classical in
/-- A finite-energy pseudoholomorphic map on the exterior of a disc extends across infinity
in the inverse chart. The extension has the regularity of the target structure and satisfies
the Cauchy–Riemann equation throughout the chart disc. -/
theorem exists_contDiffOn_update_comp_inv_of_finite_energy (hℓ : 2 ≤ ℓ)
    (hg : ∀ v w, σ v (J₀ w) = inner ℝ v w) (hc : 0 < c)
    (hW : IsOpen W) (hJ : ContDiffOn ℝ ℓ J W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v)
    (hu : ContDiffOn ℝ 3 u (closedBall 0 R)ᶜ)
    (hCR : ∀ z ∈ (closedBall (0 : ℂ) R)ᶜ, fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1))
    (huK : MapsTo u (closedBall 0 R)ᶜ K)
    (htame : ∀ z ∈ (closedBall (0 : ℂ) R)ᶜ, ∀ v, c * ‖v‖ ^ 2 ≤ σ v (J (u z) v))
    (henergy : IntegrableOn (fun z ↦ ‖fderiv ℝ u z 1‖ ^ 2) (closedBall 0 R)ᶜ) :
    ∃ q ∈ K, Tendsto u (cocompact ℂ) (𝓝 q) ∧
      let v := Function.update (fun w ↦ u w⁻¹) 0 q
      MapsTo v (ball 0 R⁻¹) K ∧ ContDiffOn ℝ ℓ v (ball 0 R⁻¹) ∧
        ∀ z ∈ ball (0 : ℂ) R⁻¹, fderiv ℝ v z I = J (v z) (fderiv ℝ v z 1) := by
  wlog hR : 0 < R generalizing R
  · have hS : (closedBall (0 : ℂ) 1)ᶜ ⊆ (closedBall (0 : ℂ) R)ᶜ :=
      compl_subset_compl.2 (closedBall_subset_closedBall (by linarith [not_lt.1 hR]))
    obtain ⟨q, hq, hlim, -⟩ := this (hu.mono hS) (fun z hz ↦ hCR z (hS hz))
      (huK.mono_left hS) (fun z hz ↦ htame z (hS hz)) (henergy.mono_set hS) one_pos
    have hB : ball (0 : ℂ) R⁻¹ = ∅ := ball_eq_empty.2 (inv_nonpos.2 (not_lt.1 hR))
    exact ⟨q, hq, hlim, hB ▸ mapsTo_empty _ _, hB ▸ contDiffOn_empty, by simp [hB]⟩
  have hmaps := mapsTo_inv_ball_diff_singleton_compl_closedBall (𝕜 := ℂ) R
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hJ.continuousOn.mono hKW)
  have hCRv (z : ℂ) (hz : z ∈ ball 0 R⁻¹ \ {0}) :
      fderiv ℝ (fun w ↦ u w⁻¹) z I = J (u z⁻¹) (fderiv ℝ (fun w ↦ u w⁻¹) z 1) := by
    rw [fderiv_comp_inv_apply hz.2, fderiv_comp_inv_apply hz.2, mul_one]
    exact (fderiv ℝ u z⁻¹ : ℂ →ₗ[ℝ] V).apply_mul_I_eq_of_apply_I_eq (A := J (u z⁻¹))
      (hCR _ (hmaps hz)) (hJsq _ (huK (hmaps hz))) _
  obtain ⟨q, hq, hlim, hmap, hv, hEq⟩ := σ.exists_contDiffOn_update_of_finite_energy
    hℓ hg hc (inv_pos.2 hR) hW hJ hK hKW hJsq
    (hu.comp ((contDiffOn_inv ℝ).mono fun _ hz ↦ hz.2) hmaps) hCRv
    (huK.comp hmaps) (fun z hz ↦ htame _ (hmaps hz))
    (integrableOn_inversion_energy hCR (fun z hz ↦ hB _ (huK hz)) henergy)
  refine ⟨q, hq, ?_, hmap, hv, hEq⟩
  rw [← Metric.cobounded_eq_cocompact]
  simpa [Function.comp_def] using hlim.comp tendsto_inv₀_cobounded'

open Classical in
private theorem onePoint_elim_eventuallyEq_invChart {M : Type*} (u : ℂ → M) (q : M) :
    (fun x : OnePoint ℂ ↦ x.elim q u) =ᶠ[𝓝 (∞ : OnePoint ℂ)]
      Function.update (fun w ↦ u w⁻¹) 0 q ∘ OnePoint.invChart := by
  filter_upwards [OnePoint.invChart.open_source.mem_nhds
    (by simp [OnePoint.invChart_source])] with x hx
  induction x using OnePoint.rec with
  | infty => simp
  | coe z =>
    have hz : z ≠ 0 := fun h ↦ by simp [OnePoint.invChart_source, h] at hx
    simp [OnePoint.invChart_coe, hz]

private theorem onePoint_elim_eventuallyEq_affineChart {M : Type*} (u : ℂ → M) (q : M) (z : ℂ) :
    (fun x : OnePoint ℂ ↦ x.elim q u) =ᶠ[𝓝 (z : OnePoint ℂ)] u ∘ OnePoint.affineChart := by
  filter_upwards [isOpen_compl_singleton.mem_nhds (OnePoint.coe_ne_infty z)] with x hx
  induction x using OnePoint.rec with
  | infty => exact absurd rfl hx
  | coe w => simp

omit [FiniteDimensional ℝ V] in
private theorem contMDiffAt_and_mfderiv_of_onePoint_chart {x : OnePoint ℂ} {f : OnePoint ℂ → V}
    {v : ℂ → V} (hℓ : 2 ≤ ℓ)
    (hv : ContDiffAt ℝ ℓ v (extChartAt 𝓘(ℝ, ℂ) x x))
    (heq : f =ᶠ[𝓝 x] v ∘ extChartAt 𝓘(ℝ, ℂ) x) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ℓ f x ∧
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f x = fderiv ℝ v (extChartAt 𝓘(ℝ, ℂ) x x) := by
  have hc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ℓ (extChartAt 𝓘(ℝ, ℂ) x) x :=
    contMDiffAt_extChartAt
  refine ⟨(hv.contMDiffAt.comp x hc).congr_of_eventuallyEq heq, ?_⟩
  have hl : (0 : ℕ∞) < ℓ := lt_of_lt_of_le (by norm_num) hℓ
  have hn : (ℓ : ℕ∞ω) ≠ 0 := (WithTop.coe_lt_coe.2 hl : (0 : ℕ∞ω) < ℓ).ne'
  have hv' : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) v (extChartAt 𝓘(ℝ, ℂ) x x)
      (fderiv ℝ v (extChartAt 𝓘(ℝ, ℂ) x x)) :=
    (hv.differentiableAt hn).hasFDerivAt.hasMFDerivAt
  have hc' : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) x) x
      (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) x)) := by
    simpa only [mfderiv_extChartAt_self] using (hc.mdifferentiableAt hn).hasMFDerivAt
  exact ((hv'.comp x hc').congr_of_eventuallyEq_abuse heq).mfderiv.trans
    (ContinuousLinearMap.comp_id _)

open Classical in
/-- A finite-energy pseudoholomorphic plane with compact coordinate image extends to a
pseudoholomorphic map on the Riemann sphere. Its regularity is that of the target structure,
and the equation holds in the preferred tangent coordinate at every point. -/
theorem exists_contMDiff_onePoint_elim_of_finite_energy (hℓ : 2 ≤ ℓ)
    (hg : ∀ v w, σ v (J₀ w) = inner ℝ v w) (hc : 0 < c)
    (hW : IsOpen W) (hJ : ContDiffOn ℝ ℓ J W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v) (hu : ContDiff ℝ 3 u)
    (hCR : ∀ z, fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1)) (huK : ∀ z, u z ∈ K)
    (htame : ∀ z v, c * ‖v‖ ^ 2 ≤ σ v (J (u z) v))
    (henergy : Integrable (fun z ↦ ‖fderiv ℝ u z 1‖ ^ 2)) :
    ∃ q ∈ K, let f : OnePoint ℂ → V := fun x ↦ x.elim q u
      (∀ x, f x ∈ K) ∧ ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ℓ f ∧
        ∀ x, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f x I =
          J (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f x (1 : ℂ)) := by
  obtain ⟨q, hq, -, -, hv, hvCR⟩ := σ.exists_contDiffOn_update_comp_inv_of_finite_energy
    (R := 1) hℓ hg hc hW hJ hK hKW hJsq hu.contDiffOn (fun z _ ↦ hCR z)
    (fun z _ ↦ huK z) (fun z _ ↦ htame z) henergy.integrableOn
  have hu' : ContDiff ℝ ℓ u := contDiffOn_univ.1 <|
    contDiffOn_of_fderiv_apply_I_eq isOpen_univ hW hJ (hu.contDiffOn.of_le (by norm_num))
      (fun z _ ↦ hKW (huK z)) (fun z _ ↦ hJsq _ (huK z)) fun z _ ↦ hCR z
  let f : OnePoint ℂ → V := fun x ↦ x.elim q u
  suffices ∀ x, f x ∈ K ∧ ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ℓ f x ∧
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f x I =
        J (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f x (1 : ℂ)) from
    ⟨q, hq, fun x ↦ (this x).1, fun x ↦ (this x).2.1, fun x ↦ (this x).2.2⟩
  intro x
  induction x using OnePoint.rec with
  | infty =>
    let v := Function.update (fun w ↦ u w⁻¹) 0 q
    have hchart : ⇑(extChartAt 𝓘(ℝ, ℂ) (∞ : OnePoint ℂ)) = OnePoint.invChart := by
      simp [OnePoint.chartAt_infty]
    have h₀ : ContDiffAt ℝ ℓ v 0 := hv.contDiffAt (ball_mem_nhds 0 (by norm_num))
    obtain ⟨hf, hD⟩ := contMDiffAt_and_mfderiv_of_onePoint_chart
      (x := (∞ : OnePoint ℂ)) (f := f) (v := v) hℓ
      (by simpa [hchart] using h₀) (by simpa [hchart] using onePoint_elim_eventuallyEq_invChart u q)
    refine ⟨hq, hf, ?_⟩
    rw [hD, hchart, OnePoint.invChart_infty]
    change fderiv ℝ v 0 I = J q (fderiv ℝ v 0 1)
    simpa [v] using hvCR 0 (mem_ball_self (by norm_num))
  | coe z =>
    have hchart : ⇑(extChartAt 𝓘(ℝ, ℂ) (z : OnePoint ℂ)) = OnePoint.affineChart := by
      simp [OnePoint.chartAt_coe]
    obtain ⟨hf, hD⟩ := contMDiffAt_and_mfderiv_of_onePoint_chart
      (x := (z : OnePoint ℂ)) (f := f) (v := u) hℓ
      (by simpa [hchart] using hu'.contDiffAt (x := z))
      (by simpa [hchart] using onePoint_elim_eventuallyEq_affineChart u q z)
    refine ⟨huK z, hf, ?_⟩
    rw [hD, hchart, OnePoint.affineChart_coe]
    exact hCR z

end TauCeti.SymplecticForm
