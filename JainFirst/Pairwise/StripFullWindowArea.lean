module

public import JainFirst.StripCompactnessHamiltonianEnds
import all JainFirst.StripCompactnessHamiltonianEnds
import all JainFirst.StripCompactnessEnergy
import all JainFirst.StripEnergyClass
import all JainFirst.Floer.StripCore

/-!
# Hamiltonian area on full strip windows

The within-derivative of a smooth map on the closed strip is continuous as a
tangent-bundle map. Consequently its symplectic area density is continuous on
the closed strip and integrable on every finite closed window. Removing the
transverse cutoffs in the finite-rectangle identity therefore gives the exact
Hamiltonian area identity on `[a,b] × [0,1]`. Exhausting only the longitudinal
coordinate then recovers the native energy and its Hamiltonian end correction.
-/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Interval Manifold Topology

namespace JainFirst

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "P" => 𝓘(ℝ, ℝ × ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Smoothness up to the strip boundary makes the within-area density continuous
on the full closed strip; an extension across either boundary is unnecessary. -/
theorem continuousOn_stripSymplecticAreaDensity {form : SmoothTwoForm I M}
    {u : ℝ × ℝ → M} (hu : ContMDiffOn P I 1 u S) :
    ContinuousOn (stripSymplecticAreaDensity form u) S := by
  have hdiff : UniqueMDiffOn P S :=
    (uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one).uniqueMDiffOn
  have hv (e : ℝ × ℝ) : ContMDiffOn P I.tangent 0
      (fun z ↦ TotalSpace.mk' E (u z) (mfderivWithin P I u S z e)) S := by
    apply contMDiffOn_zero_iff.mpr
    have hc : Continuous (fun z : ℝ × ℝ ↦ (⟨z, e⟩ : TangentBundle P (ℝ × ℝ))) :=
      (tangentBundleModelSpaceHomeomorph P).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    exact (hu.continuousOn_tangentMapWithin le_rfl hdiff).comp hc.continuousOn (fun z hz ↦ hz)
  have h := ContMDiffOn.continuousAlternatingMap_bundle_apply
    (v := fun i ↦ ![fun z ↦ mfderivWithin P I u S z (1, 0),
      fun z ↦ mfderivWithin P I u S z (0, 1)] i)
    ((form.isSmoothForm.of_le (by simp)).contMDiff.comp_contMDiffOn
      (hu.of_le zero_le_one)) (fun i ↦ by fin_cases i <;> exact hv _)
  refine ((continuous_snd.comp (Trivial.homeomorphProd M ℝ).continuous).comp_continuousOn
    (contMDiffOn_zero_iff.mp h)).congr fun z _ ↦ ?_
  exact congrArg (form.val (u z)) (funext fun i ↦ by fin_cases i <;> rfl)

/-- Transverse exhaustion converges on any fixed finite closed window. -/
theorem tendsto_integral_fixed_window {f : ℝ × ℝ → ℝ} {a b : ℝ}
    (hf : IntegrableOn f (Icc a b ×ˢ T)) {c d : ℕ → ℝ}
    (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 1))
    (hcpos : ∀ n, 0 < c n) (hdlt : ∀ n, d n < 1) :
    Tendsto (fun n ↦ ∫ z in Icc (a, c n) (b, d n), f z) atTop
      (𝓝 (∫ z in Icc a b ×ˢ T, f z)) := by
  let U := Icc a b ×ˢ Ioo (0 : ℝ) 1
  have hsub (n : ℕ) : Icc (a, c n) (b, d n) ⊆ U := by
    intro z hz
    exact ⟨⟨hz.1.1, hz.2.1⟩, (hcpos n).trans_le hz.1.2, hz.2.2.trans_lt (hdlt n)⟩
  have hcov : AECover ((volume : Measure (ℝ × ℝ)).restrict U) atTop
      (fun n ↦ Icc (a, c n) (b, d n)) := by
    refine ⟨ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Ioo)
      (fun z hz ↦ ?_), fun _ ↦ measurableSet_Icc⟩
    filter_upwards [hc.eventually (gt_mem_nhds hz.2.1),
      hd.eventually (lt_mem_nhds hz.2.2)] with n hcn hdn
    exact ⟨⟨hz.1.1, hcn.le⟩, hz.1.2, hdn.le⟩
  have hvol : (volume : Measure (ℝ × ℝ)).restrict U = volume.restrict (Icc a b ×ˢ T) := by
    rw [Measure.volume_eq_prod]
    change (volume.prod volume).restrict (Icc a b ×ˢ Ioo (0 : ℝ) 1) = _
    rw [← Measure.prod_restrict, ← Measure.prod_restrict, restrict_Ioo_eq_restrict_Icc]
  have hlim := hcov.integral_tendsto_of_countably_generated
    (hf.mono_set (prod_mono le_rfl Ioo_subset_Icc_self))
  have hsub' (n : ℕ) : Icc (a, c n) (b, d n) ⊆ Icc a b ×ˢ T :=
    (hsub n).trans (prod_mono le_rfl Ioo_subset_Icc_self)
  simpa only [hvol, Measure.restrict_restrict_of_subset (hsub' _)] using hlim

namespace Floer

variable {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- The native symplectic area is integrable on every finite full-width window. -/
theorem Strip.integrableOn_symplecticArea_window (u : Strip D input output) (a b : ℝ) :
    IntegrableOn (stripSymplecticAreaDensity form (stripMap u.map)) (Icc a b ×ˢ T) :=
  ((continuousOn_stripSymplecticAreaDensity
    ((u.smooth.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).mono (fun _ hz ↦ hz.2))).mono
      (prod_mono (subset_univ _) Subset.rfl)).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)

private theorem Strip.integrableOn_density_closed (u : Strip D input output) :
    IntegrableOn (stripDensity D u.map) S := by
  change IntegrableOn (stripDensity D u.map) ((univ : Set ℝ) ×ˢ T)
  rw [IntegrableOn, ← restrict_openStrip_eq_closedStrip]
  exact u.finiteEnergy

variable [FiniteDimensional ℝ E]

/-- The finite-rectangle identity holds up to both Lagrangian boundary sides. -/
theorem Strip.integral_density_eq_area_add_hamiltonian_full_window
    (hω : form.IsNondegenerate) (u : Strip D input output) {a b : ℝ} (hab : a ≤ b) :
    (∫ z in Icc a b ×ˢ T, stripDensity D u.map z) =
      (∫ z in Icc a b ×ˢ T, stripSymplecticAreaDensity form (stripMap u.map) z) +
        ((∫ t in (0 : ℝ)..1, D.hamiltonian (t, stripMap u.map (b, t))) -
          ∫ t in (0 : ℝ)..1, D.hamiltonian (t, stripMap u.map (a, t))) := by
  let c : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 3)
  let d : ℕ → ℝ := fun n ↦ 1 - c n
  have hc : Tendsto c atTop (𝓝 0) := by
    convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 2) using 1
    ext n
    simp only [c, Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]
    congr 1
    ring
  have hd : Tendsto d atTop (𝓝 1) := by simpa only [sub_zero] using hc.const_sub 1
  have hcpos (n : ℕ) : 0 < c n := by dsimp [c]; positivity
  have hdlt (n : ℕ) : d n < 1 := by dsimp [d]; linarith [hcpos n]
  have hcd (n : ℕ) : c n ≤ d n := by
    have hsmall : c n ≤ 1 / 3 := by
      change 1 / ((n : ℝ) + 3) ≤ 1 / 3
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    dsimp [d]
    linarith
  have hE := tendsto_integral_fixed_window (a := a) (b := b)
    (u.integrableOn_density_closed.mono_set (prod_mono (subset_univ _) Subset.rfl))
      hc hd hcpos hdlt
  have hA := tendsto_integral_fixed_window (u.integrableOn_symplecticArea_window a b)
    hc hd hcpos hdlt
  have hH (s : ℝ) : Tendsto
      (fun n ↦ ∫ t in c n..d n, D.hamiltonian (t, stripMap u.map (s, t))) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, D.hamiltonian (t, stripMap u.map (s, t)))) := by
    have h := ((continuous_cut_hamiltonianIntegral u).tendsto (stripParameter s, (0, 1))).comp
      (tendsto_const_nhds.prodMk_nhds (hc.prodMk_nhds hd))
    simpa only [Function.comp_def, stripMap] using h
  apply tendsto_nhds_unique hE
  apply (hA.add ((hH b).sub (hH a))).congr
  intro n
  exact (u.integral_density_eq_area_add_hamiltonian_boundary hω hab (hcpos n) (hcd n) (hdlt n)).symm

omit [FiniteDimensional ℝ E] in
/-- Longitudinal exhaustion alone recovers the native finite energy. -/
theorem Strip.tendsto_integral_density_full_windows (u : Strip D input output)
    {a b : ℕ → ℝ} (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop) :
    Tendsto (fun n ↦ ∫ z in Icc (a n) (b n) ×ˢ T, stripDensity D u.map z)
      atTop (𝓝 u.energy) := by
  have hsub (n : ℕ) : Icc (a n) (b n) ×ˢ T ⊆ S := prod_mono (subset_univ _) Subset.rfl
  have hcov : AECover ((volume : Measure (ℝ × ℝ)).restrict S) atTop
      (fun n ↦ Icc (a n) (b n) ×ˢ T) := by
    refine ⟨ae_restrict_of_forall_mem (MeasurableSet.univ.prod measurableSet_Icc)
      (fun z hz ↦ ?_), fun _ ↦ measurableSet_Icc.prod measurableSet_Icc⟩
    filter_upwards [ha.eventually (eventually_le_atBot z.1),
      hb.eventually (eventually_ge_atTop z.1)] with n han hbn
    exact ⟨⟨han, hbn⟩, hz.2⟩
  have hlim := hcov.integral_tendsto_of_countably_generated u.integrableOn_density_closed
  rw [Strip.energy, restrict_openStrip_eq_closedStrip]
  change Tendsto _ atTop (𝓝 (∫ z in S, stripDensity D u.map z))
  simpa only [Measure.restrict_restrict_of_subset (hsub _)] using hlim

/-- Full-width strip windows have the Hamiltonian-corrected native energy as their limit. -/
theorem Strip.tendsto_integral_symplecticArea_full_windows
    (hω : form.IsNondegenerate) (u : Strip D input output)
    {a b : ℕ → ℝ} (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop) :
    Tendsto (fun n ↦ ∫ z in Icc (a n) (b n) ×ˢ T,
      stripSymplecticAreaDensity form (stripMap u.map) z) atTop
      (𝓝 (u.energy - (input.hamiltonianIntegral - output.hamiltonianIntegral))) := by
  have hE := u.tendsto_integral_density_full_windows ha hb
  have hH := (u.tendsto_hamiltonian_integral_atInput hb
    (tendsto_const_nhds (x := (0 : ℝ))) (tendsto_const_nhds (x := (1 : ℝ)))).sub
    (u.tendsto_hamiltonian_integral_atOutput ha
      (tendsto_const_nhds (x := (0 : ℝ))) (tendsto_const_nhds (x := (1 : ℝ))))
  apply (hE.sub hH).congr'
  filter_upwards [ha.eventually (eventually_le_atBot (0 : ℝ)),
    hb.eventually (eventually_ge_atTop (0 : ℝ))] with n han hbn
  exact sub_eq_of_eq_add
    (u.integral_density_eq_area_add_hamiltonian_full_window hω (han.trans hbn))

end Floer

end JainFirst
