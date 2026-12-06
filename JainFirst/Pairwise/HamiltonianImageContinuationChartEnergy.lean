module

public import JainFirst.Pairwise.HamiltonianImageContinuationChartC1
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Module.Alternating.Curry
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Original local energy of a retained continuation chart limit

The selected `v` and subsequence from `exists_continuationChart_C1_subseq_off_finset`
already converge with their first derivatives. This file reads their local energy in
the ORIGINAL smooth two-form and with the ORIGINAL continuation Hamiltonian. The
physical limit is literally `(extChartAt _ a).symm ∘ v`; no new map is selected.
Only compact interior subsets are covered. The labels and endpoints remain in the
input-strip type; this does not assert that the interior limit extends to them.

The PaperLib search lead was
`CurveRegularity.tendsto_setIntegral_norm_fderiv_sub_sq_zero_of_tendstoLocallyUniformlyOn`
at revision 642cfe616ff9cac7357068d0bb3f4043ef4a7be6. No PaperLib code is copied: the
native C¹ theorem is stronger for the actual source-dependent continuation equation.
The chart identity below adapts TauCeti's
`SmoothTwoForm.continuousLinearMapAt_perturbedMFDeriv_apply` and
`SmoothTwoForm.floerEnergyDensity_eq_inChartAt` (Apache-2.0, Tau Ceti contributors),
without imposing an equation on the limiting map. The final compact-integration
argument is the real-source version of the existing native
`StableExtraction.tendsto_setIntegral_of_locallyUniformlyOn`.
-/

@[expose] public noncomputable section

open Bundle Filter Function MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false

local notation "R2" => ℝ × ℝ

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  {form : SmoothTwoForm 𝓘(ℝ, E) M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "Iₑ" => 𝓘(ℝ, E)

/-- Coordinate evaluation of the original physical density, used only inside the proof. -/
private def continuationChartJetDensity (D : ContinuationData form) (a : M)
    (p : (R2 × E) × (R2 →L[ℝ] E)) : ℝ :=
  ContinuousAlternatingMap.flatL ℝ E ℝ
    (RoughForm.inChartAt (form : RoughForm Iₑ M ℝ 2) a p.1.2)
    (p.2 (1, 0))
    (p.2 (0, 1) - form.hamiltonianVectorFieldInChartAt a
      (fun z x ↦ D.hamiltonian (z, x)) p.1)

omit [FiniteDimensional ℝ E] in
/-- The chart jet formula equals the intrinsic perturbed density for any differentiable
map; the equation is not needed for this identity. -/
private theorem continuationChartJetDensity_eq_intrinsic
    (a : M) {w : R2 → M} {z : R2}
    (hw : MDifferentiableAt 𝓘(ℝ, R2) Iₑ w z)
    (hchart : w z ∈ (extChartAt Iₑ a).source) :
    continuationChartJetDensity D a
        ((z, extChartAt Iₑ a (w z)), fderiv ℝ (extChartAt Iₑ a ∘ w) z) =
      form.floerEnergyDensity (fun _ _ ↦ 0) (fun q x ↦ D.hamiltonian (q, x)) w z := by
  let T := trivializationAt E (TangentSpace Iₑ) a
  have hb : w z ∈ T.baseSet := by
    simpa only [T, TangentBundle.trivializationAt_baseSet, ← extChartAt_source Iₑ] using hchart
  have hzero (p : R2 × E) :
      form.hamiltonianVectorFieldInChartAt a (fun _ _ ↦ 0) p = 0 := by
    rw [SmoothTwoForm.hamiltonianVectorFieldInChartAt_apply]
    simp
  have hs := form.continuousLinearMapAt_perturbedMFDeriv_apply
    (Ks := fun _ _ ↦ 0) (Kt := fun q x ↦ D.hamiltonian (q, x)) hw hchart (1, 0)
  have ht := form.continuousLinearMapAt_perturbedMFDeriv_apply
    (Ks := fun _ _ ↦ 0) (Kt := fun q x ↦ D.hamiltonian (q, x)) hw hchart (0, 1)
  simp only [zero_smul, one_smul, sub_zero, hzero] at hs ht
  have hS := TangentBundle.symmL_trivializationAt (I := Iₑ) (𝕜 := ℝ) (x₀ := a)
    (by simpa only [extChartAt_source] using hchart)
  rw [continuationChartJetDensity, ContinuousAlternatingMap.flatL_apply_apply,
    RoughForm.inChartAt_apply, (extChartAt Iₑ a).left_inv hchart,
    ← hS, ← hs, ← ht, SmoothTwoForm.floerEnergyDensity_def, SmoothBundleForm.eval₂_apply]
  congr 1
  funext i
  fin_cases i
  · change T.symmL ℝ (w z) (T.continuousLinearMapAt ℝ (w z)
      (form.perturbedMFDeriv (fun _ _ ↦ 0) (fun q x ↦ D.hamiltonian (q, x)) w z (1, 0))) = _
    exact Trivialization.symmL_continuousLinearMapAt T hb _
  · change T.symmL ℝ (w z) (T.continuousLinearMapAt ℝ (w z)
      (form.perturbedMFDeriv (fun _ _ ↦ 0) (fun q x ↦ D.hamiltonian (q, x)) w z (0, 1))) = _
    exact Trivialization.symmL_continuousLinearMapAt T hb _

private theorem continuousOn_continuationChartJetDensity
    (hω : form.IsNondegenerate) (a : M) :
    ContinuousOn (continuationChartJetDensity D a)
      ((univ ×ˢ (extChartAt Iₑ a).target) ×ˢ univ) := by
  have hX : ContinuousOn
      (form.hamiltonianVectorFieldInChartAt a (fun z x ↦ D.hamiltonian (z, x)))
      (univ ×ˢ (extChartAt Iₑ a).target) := by
    simpa using
      (JainFirst.UREG.contDiffOn_hamiltonianVectorFieldInChartAt form hω
        (n := 1) (by simp) (D.hamiltonian.contMDiff.of_le (by simp)) a).continuousOn
  have hform : ContinuousOn
      (fun p : (R2 × E) × (R2 →L[ℝ] E) ↦ ContinuousAlternatingMap.flatL ℝ E ℝ
        (RoughForm.inChartAt (form : RoughForm Iₑ M ℝ 2) a p.1.2))
      ((univ ×ˢ (extChartAt Iₑ a).target) ×ˢ univ) :=
    (ContinuousAlternatingMap.flatL ℝ E ℝ).continuous.comp_continuousOn
    ((form.isSmoothForm.continuousOn_inChartAt a).comp continuousOn_fst.snd
      (fun _ hp ↦ hp.1.2))
  exact (hform.clm_apply (continuousOn_snd.clm_apply continuousOn_const)).clm_apply
    ((continuousOn_snd.clm_apply continuousOn_const).sub
      (hX.comp continuousOn_fst (fun _ hp ↦ hp.1)))

/-- A retained C¹ chart limit has locally uniform convergence of the ORIGINAL
continuation density to the intrinsic density of its literal inverse-chart readback.
Apply to `u ∘ φ`, `Ω \ Z`, and the same `v` returned by ChartC1; this theorem does not
select a further subsequence or change the Hamiltonian, endpoints, or boundary labels. -/
theorem tendstoLocallyUniformlyOn_continuationDensity_of_chartC1
    (hω : form.IsNondegenerate) (a : M)
    (u : ℕ → ContinuationStrip D lower upper input output)
    {Ω : Set R2} (hΩ : IsOpen Ω) (hΩstrip : Ω ⊆ openStrip)
    (hchart : ∀ n, MapsTo (stripMap (u n).map) Ω (extChartAt Iₑ a).source)
    {v : R2 → E} (hv : ContDiffOn ℝ 1 v Ω)
    (hvchart : MapsTo v Ω (extChartAt Iₑ a).target)
    (hval : TendstoLocallyUniformlyOn
      (fun n ↦ extChartAt Iₑ a ∘ stripMap (u n).map) v atTop Ω)
    (hder : TendstoLocallyUniformlyOn
      (fun n ↦ fderiv ℝ (extChartAt Iₑ a ∘ stripMap (u n).map))
      (fderiv ℝ v) atTop Ω) :
    TendstoLocallyUniformlyOn (fun n ↦ continuationDensity D (u n).map)
      (form.floerEnergyDensity (fun _ _ ↦ 0) (fun z x ↦ D.hamiltonian (z, x))
        ((extChartAt Iₑ a).symm ∘ v)) atTop Ω := by
  let w := (extChartAt Iₑ a).symm ∘ v
  let f (n : ℕ) := extChartAt Iₑ a ∘ stripMap (u n).map
  let G (z : R2) := ((z, v z), fderiv ℝ v z)
  let F := continuationChartJetDensity D a
  let S : Set ((R2 × E) × (R2 →L[ℝ] E)) :=
    (univ ×ˢ (extChartAt Iₑ a).target) ×ˢ univ
  have hS : IsOpen S := (isOpen_univ.prod (isOpen_extChartAt_target a)).prod isOpen_univ
  have hF : ContinuousOn F S := continuousOn_continuationChartJetDensity hω a
  have hG : ContinuousOn G Ω :=
    (continuousOn_id.prodMk hv.continuousOn).prodMk
      (hv.continuousOn_fderiv_of_isOpen hΩ le_rfl)
  have hGS : MapsTo G Ω S := fun z hz ↦ ⟨⟨mem_univ _, hvchart hz⟩, mem_univ _⟩
  have hc : ContinuousOn (F ∘ G) Ω := hF.comp hG hGS
  have hid : TendstoLocallyUniformlyOn (fun (_ : ℕ) (z : R2) ↦ z) id atTop Ω :=
    (TauCeti.tendstoLocallyUniformly_const id).tendstoLocallyUniformlyOn
  have hjet : TendstoLocallyUniformlyOn
      (fun n z ↦ ((z, f n z), fderiv ℝ (f n) z)) G atTop Ω :=
    (hid.prodMk hval).prodMk hder
  have hlocal : TendstoLocallyUniformlyOn
      (fun n z ↦ F ((z, f n z), fderiv ℝ (f n) z)) (F ∘ G) atTop Ω := by
    rw [hΩ.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn hc]
    intro z hz
    exact ((hF.continuousAt (hS.mem_nhds (hGS hz))).tendsto).comp
      ((hΩ.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn hG).1 hjet z hz)
  have hw : ContMDiffOn 𝓘(ℝ, R2) Iₑ 1 w Ω :=
    (contMDiffOn_extChartAt_symm (n := 1) a).comp hv.contMDiffOn hvchart
  have hround : EqOn (extChartAt Iₑ a ∘ w) v Ω :=
    fun z hz ↦ (extChartAt Iₑ a).right_inv (hvchart hz)
  have hu (n : ℕ) : ContMDiffOn 𝓘(ℝ, R2) Iₑ 1 (stripMap (u n).map) Ω :=
    ((u n).smooth.of_le (by simp)).mono fun _ hz ↦ Ioo_subset_Icc_self (hΩstrip hz)
  apply (hlocal.congr fun n z hz ↦ ?_).congr_right
  · intro z hz
    have hround' : extChartAt Iₑ a ∘ w =ᶠ[𝓝 z] v :=
      Filter.eventually_of_mem (hΩ.mem_nhds hz) fun y hy ↦ hround hy
    have hd : fderiv ℝ (extChartAt Iₑ a ∘ w) z = fderiv ℝ v z := hround'.fderiv_eq
    have hh := continuationChartJetDensity_eq_intrinsic (D := D) a
      ((hw.contMDiffAt (hΩ.mem_nhds hz)).mdifferentiableAt one_ne_zero)
      ((extChartAt Iₑ a).map_target (hvchart hz))
    have hroundz : extChartAt Iₑ a (w z) = v z := hround hz
    simpa only [F, G, comp_apply, hroundz, hd] using hh
  · exact (continuationChartJetDensity_eq_intrinsic (D := D) a
      (((hu n).contMDiffAt (hΩ.mem_nhds hz)).mdifferentiableAt one_ne_zero)
      (hchart n hz)).trans ((u n).density_eq_intrinsic z).symm

/-- Original-energy convergence on every compact interior subset for the SAME
retained chart limit. The limit density uses the exact original smooth two-form and
continuation Hamiltonian on the literal map `(extChartAt _ a).symm ∘ v`. -/
theorem tendsto_setIntegral_continuationDensity_of_chartC1
    (hω : form.IsNondegenerate) (a : M)
    (u : ℕ → ContinuationStrip D lower upper input output)
    {Ω : Set R2} (hΩ : IsOpen Ω) (hΩstrip : Ω ⊆ openStrip)
    (hchart : ∀ n, MapsTo (stripMap (u n).map) Ω (extChartAt Iₑ a).source)
    {v : R2 → E} (hv : ContDiffOn ℝ 1 v Ω)
    (hvchart : MapsTo v Ω (extChartAt Iₑ a).target)
    (hval : TendstoLocallyUniformlyOn
      (fun n ↦ extChartAt Iₑ a ∘ stripMap (u n).map) v atTop Ω)
    (hder : TendstoLocallyUniformlyOn
      (fun n ↦ fderiv ℝ (extChartAt Iₑ a ∘ stripMap (u n).map))
      (fderiv ℝ v) atTop Ω)
    {K : Set R2} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    Tendsto (fun n ↦ ∫ z in K, continuationDensity D (u n).map z) atTop
      (𝓝 (∫ z in K, form.floerEnergyDensity (fun _ _ ↦ 0)
        (fun q x ↦ D.hamiltonian (q, x)) ((extChartAt Iₑ a).symm ∘ v) z)) := by
  let w := (extChartAt Iₑ a).symm ∘ v
  let e (n : ℕ) := continuationDensity D (u n).map
  let g := form.floerEnergyDensity (fun _ _ ↦ 0) (fun q x ↦ D.hamiltonian (q, x)) w
  have hc := tendstoLocallyUniformlyOn_continuationDensity_of_chartC1 hω a u hΩ hΩstrip
    hchart hv hvchart hval hder
  have hX0 : Continuous (fun p : R2 × M ↦
      (⟨p.2, form.hamiltonianVectorField (fun _ ↦ (0 : ℝ)) p.2⟩ : TangentBundle Iₑ M)) := by
    simpa only [SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply,
      Function.comp_def, Bundle.zeroSection]
      using ((Bundle.contMDiff_zeroSection ℝ (TangentSpace Iₑ) (IB := Iₑ) (n := 0)).continuous.comp
        (continuous_snd : Continuous (fun p : R2 × M ↦ p.2)))
  have hH : ContMDiff ((𝓘(ℝ, R2)).prod Iₑ) 𝓘(ℝ) (0 + 1)
      (uncurry fun (q : R2) (x : M) ↦ D.hamiltonian (q, x)) :=
    D.hamiltonian.contMDiff.of_le (by simp)
  have hXt : Continuous (fun p : R2 × M ↦
      (⟨p.2, form.hamiltonianVectorField (fun x ↦ D.hamiltonian (p.1, x)) p.2⟩ :
        TangentBundle Iₑ M)) :=
    (hω.contMDiff_hamiltonianVectorField_uncurry (n := 0) (by simp) hH).continuous
  have hg : ContinuousOn g Ω :=
    form.continuousOn_floerEnergyDensity hΩ
      ((contMDiffOn_extChartAt_symm (n := 1) a).comp hv.contMDiffOn hvchart)
      hX0.continuousOn hXt.continuousOn
  have he (n : ℕ) : ContinuousOn (e n) Ω := by
    have hu : ContMDiffOn 𝓘(ℝ, R2) Iₑ 1 (stripMap (u n).map) Ω :=
      ((u n).smooth.of_le (by simp)).mono fun _ hz ↦ Ioo_subset_Icc_self (hΩstrip hz)
    exact (form.continuousOn_floerEnergyDensity
      (Ks := fun _ _ ↦ 0) (Kt := fun q x ↦ D.hamiltonian (q, x)) hΩ hu hX0.continuousOn
      hXt.continuousOn).congr fun z _ ↦ (u n).density_eq_intrinsic z
  have : IsFiniteMeasure (volume.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  have hwhole := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
    (hc.mono hKΩ)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hg.mono hKΩ)
  refine tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall fun n ↦ ((he n).mono hKΩ).aestronglyMeasurable hK.measurableSet)
    ⟨C + 1, ?_⟩ ?_
  · filter_upwards [Metric.tendstoUniformlyOn_iff.1 hwhole 1 one_pos] with n hn
    refine ae_restrict_of_forall_mem hK.measurableSet fun z hz ↦ ?_
    have h := hn z hz
    rw [dist_comm, dist_eq_norm] at h
    linarith [norm_le_norm_add_norm_sub' (e n z) (g z), hC z hz]
  · exact ae_restrict_of_forall_mem hK.measurableSet fun z hz ↦ hc.tendsto_at (hKΩ hz)

end JainFirst.Floer
