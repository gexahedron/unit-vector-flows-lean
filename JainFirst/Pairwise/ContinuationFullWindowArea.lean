module

public import JainFirst.Pairwise.StripFullWindowArea
public import JainFirst.Floer.FixedHamiltonianContinuation
import all JainFirst.Floer.ContinuationEnds
import all JainFirst.Floer.ContinuationCore
import all JainFirst.StripEnergyClass
import all JainFirst.StripCompactnessEnergy

/-!
# Full-width area of fixed-Hamiltonian continuation strips

The almost-complex structure may vary over the whole domain. For a fixed
Hamiltonian, the actual area on finite full-width windows is energy minus the
Hamiltonian boundary difference. Longitudinal exhaustion recovers the exact
endpoint correction. No geometric area limit is assumed.
-/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Interval Manifold Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "P" => 𝓘(ℝ, ℝ × ℝ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
  {K : ℝ → M → ℝ}

/-- On the open strip, the within-area density used by the cap construction
is the literal symplectic area density of the continuation map. -/
theorem ContinuationStrip.areaDensity_eq_intrinsic
    (u : ContinuationStrip D lower upper input output)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    stripSymplecticAreaDensity form (stripMap u.map) z =
      continuationAreaDensity (form := form) u.map z := by
  have hS : S ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
      (fun _ h ↦ ⟨mem_univ _, Ioo_subset_Icc_self h⟩)
  have hm := mfderivWithin_of_mem_nhds (I := P) (I' := I)
    (f := stripMap u.map) hS
  rw [stripSymplecticAreaDensity, continuationAreaDensity, SmoothBundleForm.eval₂_apply]
  exact congrArg (fun A : (ℝ × ℝ) →L[ℝ] TangentSpace I (stripMap u.map z) ↦
    form.val (stripMap u.map z) ![A (1, 0), A (0, 1)]) hm

/-- The native symplectic area is integrable on every finite full-width window. -/
theorem ContinuationStrip.integrableOn_symplecticArea_window (u : ContinuationStrip D lower upper input output) (a b : ℝ) :
    IntegrableOn (stripSymplecticAreaDensity form (stripMap u.map)) (Icc a b ×ˢ T) :=
  ((continuousOn_stripSymplecticAreaDensity
    ((u.smooth.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).mono (fun _ hz ↦ hz.2))).mono
      (prod_mono (subset_univ _) Subset.rfl)).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)

private theorem ContinuationStrip.integrableOn_density_closed (u : ContinuationStrip D lower upper input output) :
    IntegrableOn (continuationDensity D u.map) S := by
  change IntegrableOn (continuationDensity D u.map) ((univ : Set ℝ) ×ˢ T)
  rw [IntegrableOn, ← restrict_openStrip_eq_closedStrip]
  exact u.finiteEnergy


variable [FiniteDimensional ℝ E]

/-- The actual interior-rectangle identity, expressed using the area density
that is also used for the smooth radial caps. -/
theorem ContinuationStrip.integral_density_eq_area_add_hamiltonian_boundary_fixed
    (hω : form.IsNondegenerate) (u : ContinuationStrip D lower upper input output)
    (hH : ∀ z x, D.hamiltonian (z, x) = K z.2 x)
    {a b c d : ℝ} (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d) (hd : d < 1) :
    (∫ z in Icc (a, c) (b, d), continuationDensity D u.map z) =
      (∫ z in Icc (a, c) (b, d), stripSymplecticAreaDensity form (stripMap u.map) z) +
        ((∫ t in c..d, K t (stripMap u.map (b, t))) -
          ∫ t in c..d, K t (stripMap u.map (a, t))) := by
  have harea : (∫ z in Icc (a, c) (b, d), continuationAreaDensity (form := form) u.map z) =
      ∫ z in Icc (a, c) (b, d), stripSymplecticAreaDensity form (stripMap u.map) z :=
    setIntegral_congr_fun measurableSet_Icc (fun z hz ↦
      (u.areaDensity_eq_intrinsic ⟨hc.trans_le hz.1.2, hz.2.2.trans_lt hd⟩).symm)
  simpa only [D.curvature_eq_zero_of_fixed_hamiltonian hH, integral_zero,
    sub_zero, hH, harea] using
    u.integral_density_eq_area_add_boundary_sub_curvature hω hab hc hcd hd

/-- The finite-rectangle identity holds up to both Lagrangian boundary sides. -/
theorem ContinuationStrip.integral_density_eq_area_add_hamiltonian_full_window
    (hω : form.IsNondegenerate) (u : ContinuationStrip D lower upper input output)
    (hH : ∀ z x, D.hamiltonian (z, x) = K z.2 x) {a b : ℝ} (hab : a ≤ b) :
    (∫ z in Icc a b ×ˢ T, continuationDensity D u.map z) =
      (∫ z in Icc a b ×ˢ T, stripSymplecticAreaDensity form (stripMap u.map) z) +
        ((∫ t in (0 : ℝ)..1, K t (stripMap u.map (b, t))) -
          ∫ t in (0 : ℝ)..1, K t (stripMap u.map (a, t))) := by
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
  have hcut (s : ℝ) : Tendsto
      (fun n ↦ ∫ t in c n..d n, K t (stripMap u.map (s, t))) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, K t (stripMap u.map (s, t)))) := by
    have h := ((continuous_cut_integral u (D.continuous_fixed_hamiltonian hH)).tendsto (stripParameter s, (0, 1))).comp
      (tendsto_const_nhds.prodMk_nhds (hc.prodMk_nhds hd))
    simpa only [Function.comp_def, stripMap] using h
  apply tendsto_nhds_unique hE
  apply (hA.add ((hcut b).sub (hcut a))).congr
  intro n
  exact (u.integral_density_eq_area_add_hamiltonian_boundary_fixed hω hH hab (hcpos n) (hcd n) (hdlt n)).symm

omit [FiniteDimensional ℝ E] in
/-- Longitudinal exhaustion alone recovers the native finite energy. -/
theorem ContinuationStrip.tendsto_integral_density_full_windows (u : ContinuationStrip D lower upper input output)
    {a b : ℕ → ℝ} (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop) :
    Tendsto (fun n ↦ ∫ z in Icc (a n) (b n) ×ˢ T, continuationDensity D u.map z)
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
  rw [ContinuationStrip.energy, restrict_openStrip_eq_closedStrip]
  change Tendsto _ atTop (𝓝 (∫ z in S, continuationDensity D u.map z))
  simpa only [Measure.restrict_restrict_of_subset (hsub _)] using hlim


/-- The fixed-Hamiltonian continuation map has an actual full-window area
limit with precisely the Hamiltonian endpoint correction. -/
theorem ContinuationStrip.tendsto_integral_symplecticArea_full_windows
    (hω : form.IsNondegenerate) (u : ContinuationStrip D lower upper input output)
    (hH : ∀ z x, D.hamiltonian (z, x) = K z.2 x)
    {a b : ℕ → ℝ} (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop) :
    Tendsto (fun n ↦ ∫ z in Icc (a n) (b n) ×ˢ T,
      stripSymplecticAreaDensity form (stripMap u.map) z) atTop
      (𝓝 (u.energy - (continuationEndIntegral K input - continuationEndIntegral K output))) := by
  have hE := u.tendsto_integral_density_full_windows ha hb
  have hends := D.cylindricalEnds_of_fixed_hamiltonian hH 0
  have hK := D.continuous_fixed_hamiltonian hH
  have hp := u.tendsto_hamiltonian_integral_atInput hends hK hb
    (tendsto_const_nhds (x := (0 : ℝ))) (tendsto_const_nhds (x := (1 : ℝ)))
  have hm := u.tendsto_hamiltonian_integral_atOutput hends hK ha
    (tendsto_const_nhds (x := (0 : ℝ))) (tendsto_const_nhds (x := (1 : ℝ)))
  simp only [hH] at hp hm
  apply (hE.sub (hp.sub hm)).congr'
  filter_upwards [ha.eventually (eventually_le_atBot (0 : ℝ)),
    hb.eventually (eventually_ge_atTop (0 : ℝ))] with n han hbn
  exact sub_eq_of_eq_add
    (u.integral_density_eq_area_add_hamiltonian_full_window hω hH (han.trans hbn))

end JainFirst.Floer
