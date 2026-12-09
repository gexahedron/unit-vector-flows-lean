module

public import JainFirst.StripLevelsMatching
public import JainFirst.StripLevelsNeck
import all JainFirst.Floer.Strip
import all JainFirst.StripCompactnessEnergy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Hamiltonian energy of a whole closed neck

The native rectangle identity extends to the two Lagrangian sides using actual within
derivatives. Uniform convergence of both cut slices to the same Hamiltonian chord
cancels the Hamiltonian correction. Consequently vanishing geometric neck area implies
vanishing Floer energy, also for a nonzero Hamiltonian and time-dependent structures.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "P" => 𝓘(ℝ, ℝ × ℝ)

set_option backward.isDefEq.respectTransparency false in
/-- The energy-area identity on a full closed neck, including both Lagrangian sides.
No extension across either side is an input. -/
theorem Strip.integral_density_closed_neck [FiniteDimensional ℝ E] (hω : form.IsNondegenerate)
    (u : Strip D input output) {a b : ℝ} (hab : a ≤ b) :
    (∫ z in Icc a b ×ˢ T, stripDensity D u.map z) =
      (∫ z in Icc a b ×ˢ T, stripSymplecticAreaDensity form (stripMap u.map) z) +
        (∫ t in T, D.hamiltonian (t, stripMap u.map (b, t))) -
        ∫ t in T, D.hamiltonian (t, stripMap u.map (a, t)) := by
  let f := stripMap u.map
  let F := fun z : ℝ × ℝ ↦ D.hamiltonian (z.2, f z)
  let d := fun z ↦ fderivWithin ℝ F S z (1, 0)
  let R := Icc a b ×ˢ T
  have hRS : R ⊆ S := prod_mono (subset_univ _) Subset.rfl
  have htime : ContMDiffOn P 𝓘(ℝ) 2 (fun z : ℝ × ℝ ↦ z.2) S :=
    (contDiff_snd : ContDiff ℝ 2 (fun z : ℝ × ℝ ↦ z.2)).contMDiff.contMDiffOn
  have hsm : ContMDiffOn P I 2 f S :=
    (u.smooth.mono (show S ⊆ closedStrip from fun _ hz ↦ hz.2)).of_le (by simp)
  have hpair : ContMDiffOn P (𝓘(ℝ).prod I) 2 (fun z : ℝ × ℝ ↦ (z.2, f z)) S :=
    htime.prodMk hsm
  have hF : ContDiffOn ℝ 2 F S :=
    contMDiffOn_iff_contDiffOn.mp
      ((D.hamiltonian.contMDiff.of_le (by simp)).comp_contMDiffOn hpair)
  have hdc : ContinuousOn d S :=
    (hF.continuousOn_fderivWithin (uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one)
      (by norm_num)).clm_apply continuousOn_const
  have hdi : IntegrableOn d R := (hdc.mono hRS).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)
  have hEi : IntegrableOn (stripDensity D u.map) R := by
    have hi : IntegrableOn (stripDensity D u.map) S := by
      have hS : S = (univ : Set ℝ) ×ˢ T := rfl
      rw [IntegrableOn, hS, ← restrict_openStrip_eq_closedStrip]
      exact u.finiteEnergy
    exact hi.mono_set hRS
  have hvol : (volume : Measure (ℝ × ℝ)).restrict R =
      volume.restrict (Icc a b ×ˢ Ioo (0 : ℝ) 1) := by
    dsimp only [R]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
      restrict_Ioo_eq_restrict_Icc]
  have hae : stripDensity D u.map =ᵐ[volume.restrict R]
      (fun z ↦ stripSymplecticAreaDensity form f z + d z) := by
    rw [hvol]
    filter_upwards [self_mem_ae_restrict (measurableSet_Icc.prod measurableSet_Ioo)] with z hz
    have hS : S ∈ 𝓝 z := prod_mem_nhds univ_mem (Icc_mem_nhds hz.2.1 hz.2.2)
    simpa only [d, fderivWithin_of_mem_nhds hS] using
      u.density_eq_area_add_hamiltonian_derivative hω hz.2
  have hAi : IntegrableOn (stripSymplecticAreaDensity form f) R :=
    (hEi.sub hdi).congr (hae.mono fun z hz ↦ by
      change stripDensity D u.map z - d z = stripSymplecticAreaDensity form f z
      change stripDensity D u.map z = stripSymplecticAreaDensity form f z + d z at hz
      linarith only [hz])
  have hder (t : ℝ) (ht : t ∈ T) (s : ℝ) :
      HasDerivAt (fun r : ℝ ↦ F (r, t)) (d (s, t)) s := by
    have hp : HasDerivAt (fun r : ℝ ↦ (r, t)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
    have hd := (hF.differentiableOn (by norm_num) (s, t)
      ⟨mem_univ _, ht⟩).hasFDerivWithinAt
    exact (hd.comp_hasDerivWithinAt s hp.hasDerivWithinAt
      (show MapsTo (fun r : ℝ ↦ (r, t)) univ S from
        fun _ _ ↦ ⟨mem_univ _, ht⟩)).hasDerivAt univ_mem
  have hslice (t : ℝ) (ht : t ∈ T) :
      (∫ s in Icc a b, d (s, t)) = F (b, t) - F (a, t) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hder t ht s)
    have hcont : Continuous (fun s ↦ d (s, t)) := continuousOn_univ.mp
      (hdc.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ _ ↦ ⟨mem_univ _, ht⟩))
    exact hcont.intervalIntegrable _ _
  have hdint : (∫ z in R, d z) =
      (∫ t in T, D.hamiltonian (t, f (b, t))) -
        ∫ t in T, D.hamiltonian (t, f (a, t)) := by
    have hprod : Integrable d
        ((volume.restrict (Icc a b)).prod (volume.restrict T)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hdi
    have h := integral_prod_symm d hprod
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at h
    rw [h, setIntegral_congr_fun measurableSet_Icc hslice]
    exact integral_sub
      ((hF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ht ↦ ⟨mem_univ _, ht⟩)).integrableOn_Icc)
      ((hF.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ht ↦ ⟨mem_univ _, ht⟩)).integrableOn_Icc)
  rw [integral_congr_ae hae, integral_add hAi hdi, hdint]
  ring

/-- The Hamiltonian integral is continuous as a function of the entire chord slice.
The interval is compact, so convergence here is uniform convergence of chord maps. -/
theorem continuous_hamiltonian_slice_integral :
    Continuous (fun v : C(ChordInterval, M) ↦
      ∫ t in T, D.hamiltonian (t, v (chordParameter t))) := by
  let F (v : C(ChordInterval, M)) (t : ℝ) := D.hamiltonian (t, v (chordParameter t))
  have hparam : Continuous chordParameter := continuous_projIcc
  have hp : Continuous (fun p : C(ChordInterval, M) × ℝ ↦
      (p.1, chordParameter p.2)) := continuous_fst.prodMk (hparam.comp continuous_snd)
  have hf : Continuous F.uncurry := D.hamiltonian.contMDiff.continuous.comp
    (continuous_snd.prodMk (continuous_eval.comp hp))
  have h := intervalIntegral.continuous_parametric_primitive_of_continuous
    (a₀ := 0) hf (μ := (volume : Measure ℝ))
  have h' := h.comp (continuous_id.prodMk (continuous_const (y := (1 : ℝ))))
  simpa only [Function.comp_def, id_eq, F, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc] using h'

/-- When both moving cuts converge uniformly to the same chord, their Hamiltonian
corrections cancel. Vanishing symplectic area therefore gives vanishing actual Floer
energy on the whole neck, for arbitrary native time-dependent Floer data. -/
theorem tendsto_closed_neck_energy_zero [FiniteDimensional ℝ E] (hω : form.IsNondegenerate)
    (u : ℕ → Strip D input output) {a b : ℕ → ℝ} {x : HamiltonianChord D L₀ L₁}
    (hab : ∀ n, a n ≤ b n)
    (hleft : Tendsto (fun n ↦ (u n).slice (a n)) atTop (𝓝 x.val))
    (hright : Tendsto (fun n ↦ (u n).slice (b n)) atTop (𝓝 x.val))
    (harea : Tendsto (fun n ↦ ∫ z in Icc (a n) (b n) ×ˢ T,
      stripSymplecticAreaDensity form (stripMap (u n).map) z) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ z in Icc (a n) (b n) ×ˢ T,
      stripDensity D (u n).map z) atTop (𝓝 0) := by
  have h₀ := (continuous_hamiltonian_slice_integral (D := D)).continuousAt.tendsto.comp hleft
  have h₁ := (continuous_hamiltonian_slice_integral (D := D)).continuousAt.tendsto.comp hright
  have hlim := (harea.add h₁).sub h₀
  simp only [zero_add, sub_self] at hlim
  have hlim' : Tendsto (fun n ↦
      (∫ z in Icc (a n) (b n) ×ˢ T,
        stripSymplecticAreaDensity form (stripMap (u n).map) z) +
        (∫ t in T, D.hamiltonian (t, stripMap (u n).map (b n, t))) -
        ∫ t in T, D.hamiltonian (t, stripMap (u n).map (a n, t))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Strip.slice_apply, stripMap] using hlim
  exact hlim'.congr (fun n ↦ ((u n).integral_density_closed_neck hω (hab n)).symm)

end JainFirst.Floer
