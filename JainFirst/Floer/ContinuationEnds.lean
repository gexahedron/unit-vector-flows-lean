module

public import JainFirst.Floer.ContinuationCurvature
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain

/-!
# Continuation energy on the whole open strip

The compactified map supplies the actual limiting end integrals. Cylindricity
supplies the integrable curvature correction. Exhausting interior rectangles
therefore give the improper symplectic area and an energy bound whenever the
geometric area has a uniform bound. Identifying that area with a relative class,
including any moving-boundary flux, is deliberately not assumed as an identity.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Interval Manifold Topology

namespace JainFirst.Floer

/-- Exhausting interior rectangles recover any integrable function on the strip.
The four cutoff sequences need not be monotone. -/
theorem tendsto_integral_openStrip_rectangles {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f openStrip) {a b c d : ℕ → ℝ}
    (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop)
    (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 1))
    (hcpos : ∀ n, 0 < c n) (hdlt : ∀ n, d n < 1) :
    Tendsto (fun n ↦ ∫ z in Icc (a n, c n) (b n, d n), f z)
      atTop (𝓝 (∫ z in openStrip, f z)) := by
  have hsub (n : ℕ) : Icc (a n, c n) (b n, d n) ⊆ openStrip :=
    fun z hz ↦ ⟨(hcpos n).trans_le hz.1.2, hz.2.2.trans_lt (hdlt n)⟩
  have hcov : AECover ((volume : Measure (ℝ × ℝ)).restrict openStrip) atTop
      (fun n ↦ Icc (a n, c n) (b n, d n)) := by
    refine ⟨ae_restrict_of_forall_mem (isOpen_Ioo.preimage continuous_snd).measurableSet
      (fun z hz ↦ ?_), fun _ ↦ measurableSet_Icc⟩
    filter_upwards [ha.eventually (eventually_le_atBot z.1),
      hb.eventually (eventually_ge_atTop z.1), hc.eventually (gt_mem_nhds hz.1),
      hd.eventually (lt_mem_nhds hz.2)] with n han hbn hcn hdn
    exact ⟨⟨han, hcn.le⟩, ⟨hbn, hdn.le⟩⟩
  simpa only [Measure.restrict_restrict_of_subset (hsub _)] using
    hcov.integral_tendsto_of_countably_generated hf

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- The literal endpoint Hamiltonian integral for a continuous asymptotic map. -/
def continuationEndIntegral (K : ℝ → M → ℝ) (x : C(ChordInterval, M)) : ℝ :=
  ∫ t in (0 : ℝ)..1, K t (x (chordParameter t))

private theorem continuous_cut_integral
    (u : ContinuationStrip D lower upper input output)
    {K : ℝ → M → ℝ} (hK : Continuous (uncurry K)) :
    Continuous (fun p : ChordInterval × (ℝ × ℝ) ↦
      ∫ t in p.2.1..p.2.2, K t (u.map (p.1, chordParameter t))) := by
  let F (s : ChordInterval) (t : ℝ) := K t (u.map (s, chordParameter t))
  have hf : Continuous F.uncurry := hK.comp
    (continuous_snd.prodMk (u.map.continuous.comp
      (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))))
  have hprim := intervalIntegral.continuous_parametric_primitive_of_continuous
    (a₀ := 0) hf (μ := (volume : Measure ℝ))
  have hb : Continuous (fun p : ChordInterval × (ℝ × ℝ) ↦
      ∫ t in (0 : ℝ)..p.2.2, F p.1 t) := hprim.comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have ha : Continuous (fun p : ChordInterval × (ℝ × ℝ) ↦
      ∫ t in (0 : ℝ)..p.2.1, F p.1 t) := hprim.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  refine (hb.sub ha).congr fun p ↦ ?_
  have hc : Continuous (F p.1) := hf.comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_interval_sub_left
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)

/-- Cylindricity and the actual compactification give the incoming end integral. -/
theorem ContinuationStrip.tendsto_hamiltonian_integral_atInput
    (u : ContinuationStrip D lower upper input output) {R : ℝ}
    {Hminus Hplus : ℝ → M → ℝ} (hends : D.CylindricalEnds R Hminus Hplus)
    (hHplus : Continuous (uncurry Hplus)) {b c d : ℕ → ℝ}
    (hb : Tendsto b atTop atTop) (hc : Tendsto c atTop (𝓝 0))
    (hd : Tendsto d atTop (𝓝 1)) :
    Tendsto (fun n ↦ ∫ t in c n..d n,
      D.hamiltonian ((b n, t), stripMap u.map (b n, t)))
      atTop (𝓝 (continuationEndIntegral Hplus input)) := by
  have h := ((continuous_cut_integral u hHplus).tendsto (chordFinish, (0, 1))).comp
    ((stripParameter_tendsto_atTop.comp hb).prodMk_nhds (hc.prodMk_nhds hd))
  have hbase : Tendsto (fun n ↦ ∫ t in c n..d n,
      Hplus t (stripMap u.map (b n, t))) atTop
      (𝓝 (continuationEndIntegral Hplus input)) := by
    simpa only [Function.comp_def, stripMap, u.atInput, continuationEndIntegral] using h
  apply hbase.congr'
  filter_upwards [hb.eventually (eventually_gt_atTop R)] with n hn
  apply intervalIntegral.integral_congr
  intro t _
  exact (hends.2 _ hn _ _).symm

/-- Cylindricity and the actual compactification give the outgoing end integral. -/
theorem ContinuationStrip.tendsto_hamiltonian_integral_atOutput
    (u : ContinuationStrip D lower upper input output) {R : ℝ}
    {Hminus Hplus : ℝ → M → ℝ} (hends : D.CylindricalEnds R Hminus Hplus)
    (hHminus : Continuous (uncurry Hminus)) {a c d : ℕ → ℝ}
    (ha : Tendsto a atTop atBot) (hc : Tendsto c atTop (𝓝 0))
    (hd : Tendsto d atTop (𝓝 1)) :
    Tendsto (fun n ↦ ∫ t in c n..d n,
      D.hamiltonian ((a n, t), stripMap u.map (a n, t)))
      atTop (𝓝 (continuationEndIntegral Hminus output)) := by
  have h := ((continuous_cut_integral u hHminus).tendsto (chordStart, (0, 1))).comp
    ((stripParameter_tendsto_atBot.comp ha).prodMk_nhds (hc.prodMk_nhds hd))
  have hbase : Tendsto (fun n ↦ ∫ t in c n..d n,
      Hminus t (stripMap u.map (a n, t))) atTop
      (𝓝 (continuationEndIntegral Hminus output)) := by
    simpa only [Function.comp_def, stripMap, u.atOutput, continuationEndIntegral] using h
  apply hbase.congr'
  filter_upwards [ha.eventually (eventually_lt_atBot (-R))] with n hn
  apply intervalIntegral.integral_congr
  intro t _
  exact (hends.1 _ hn _ _).symm

variable [FiniteDimensional ℝ E]

/-- The improper symplectic area exists and has the correction derived from
the actual endpoint maps and the actual partial Hamiltonian derivative. -/
theorem ContinuationStrip.tendsto_area_rectangles (hω : form.IsNondegenerate)
    (u : ContinuationStrip D lower upper input output) {R : ℝ}
    {Hminus Hplus : ℝ → M → ℝ} (hends : D.CylindricalEnds R Hminus Hplus)
    (hHminus : Continuous (uncurry Hminus)) (hHplus : Continuous (uncurry Hplus))
    {a b c d : ℕ → ℝ} (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop)
    (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 1))
    (hab : ∀ n, a n ≤ b n) (hcpos : ∀ n, 0 < c n)
    (hcd : ∀ n, c n ≤ d n) (hdlt : ∀ n, d n < 1) :
    Tendsto (fun n ↦ ∫ z in Icc (a n, c n) (b n, d n),
      continuationAreaDensity (form := form) u.map z) atTop
      (𝓝 (u.energy - continuationEndIntegral Hplus input + continuationEndIntegral Hminus output +
        ∫ z in openStrip, D.curvature z (stripMap u.map z))) := by
  have hE := tendsto_integral_openStrip_rectangles u.finiteEnergy ha hb hc hd hcpos hdlt
  have hR := tendsto_integral_openStrip_rectangles (u.curvature_integrable hends)
    ha hb hc hd hcpos hdlt
  have hp := u.tendsto_hamiltonian_integral_atInput hends hHplus hb hc hd
  have hm := u.tendsto_hamiltonian_integral_atOutput hends hHminus ha hc hd
  have hlim := (hE.sub (hp.sub hm)).add hR
  have heq (n : ℕ) := u.integral_density_eq_area_add_boundary_sub_curvature hω
    (hab n) (hcpos n) (hcd n) (hdlt n)
  convert hlim using 1
  · funext n
    linarith [heq n]
  · congr 1
    dsimp [ContinuationStrip.energy]
    ring

/-- A separately established geometric area limit satisfies the native energy identity. -/
theorem ContinuationStrip.energy_eq_of_area_limit (hω : form.IsNondegenerate)
    (u : ContinuationStrip D lower upper input output) {R : ℝ}
    {Hminus Hplus : ℝ → M → ℝ} (hends : D.CylindricalEnds R Hminus Hplus)
    (hHminus : Continuous (uncurry Hminus)) (hHplus : Continuous (uncurry Hplus))
    {a b c d : ℕ → ℝ} (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop)
    (hc : Tendsto c atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 1))
    (hab : ∀ n, a n ≤ b n) (hcpos : ∀ n, 0 < c n)
    (hcd : ∀ n, c n ≤ d n) (hdlt : ∀ n, d n < 1)
    {A : ℝ} (hA : Tendsto (fun n ↦ ∫ z in Icc (a n, c n) (b n, d n),
      continuationAreaDensity (form := form) u.map z) atTop (𝓝 A)) :
    u.energy = A + continuationEndIntegral Hplus input - continuationEndIntegral Hminus output -
      ∫ z in openStrip, D.curvature z (stripMap u.map z) := by
  have h := tendsto_nhds_unique hA (u.tendsto_area_rectangles hω hends hHminus hHplus
    ha hb hc hd hab hcpos hcd hdlt)
  linarith

/-- A common compact confinement window supplies the only analytic continuation
allowance in an energy bound. Any cap or moving-boundary flux calculation is
used solely to provide the separate geometric area limit appearing here. -/
theorem ContinuationData.exists_energy_bound_of_area_limit (D : ContinuationData form)
    (hω : form.IsNondegenerate) {R : ℝ} {Hminus Hplus : ℝ → M → ℝ}
    (hends : D.CylindricalEnds R Hminus Hplus)
    (hHminus : Continuous (uncurry Hminus)) (hHplus : Continuous (uncurry Hplus))
    {C : Set M} (hC : IsCompact C) :
    ∃ B > (0 : ℝ), ∀ (u : ContinuationStrip D lower upper input output),
      (∀ z ∈ openStrip, stripMap u.map z ∈ C) →
      ∀ {a b c d : ℕ → ℝ},
      Tendsto a atTop atBot → Tendsto b atTop atTop →
      Tendsto c atTop (𝓝 0) → Tendsto d atTop (𝓝 1) →
      (∀ n, a n ≤ b n) → (∀ n, 0 < c n) →
      (∀ n, c n ≤ d n) → (∀ n, d n < 1) →
      ∀ {A : ℝ}, Tendsto (fun n ↦ ∫ z in Icc (a n, c n) (b n, d n),
        continuationAreaDensity (form := form) u.map z) atTop (𝓝 A) →
      0 ≤ u.energy ∧
        u.energy ≤ A + continuationEndIntegral Hplus input -
          continuationEndIntegral Hminus output + B := by
  obtain ⟨B, hB, hcost⟩ := D.exists_curvature_cost_bound hends hC
  refine ⟨B, hB, fun u hu a b c d ha hb hc hd hab hcpos hcd hdlt A hA ↦
    ⟨u.energy_nonneg, ?_⟩⟩
  rw [u.energy_eq_of_area_limit hω hends hHminus hHplus ha hb hc hd hab hcpos hcd hdlt hA]
  have hnorm := abs_integral_le_integral_abs (f := fun z ↦ D.curvature z (stripMap u.map z))
    (μ := (volume : Measure (ℝ × ℝ)).restrict openStrip)
  have hc := hcost (stripMap u.map) hu
  linarith [neg_le_abs (∫ z in openStrip, D.curvature z (stripMap u.map z))]

end JainFirst.Floer
