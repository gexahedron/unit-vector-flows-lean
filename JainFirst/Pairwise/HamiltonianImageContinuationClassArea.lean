module

public import JainFirst.Pairwise.ContinuationNativeClassArea
public import JainFirst.Pairwise.HamiltonianImageContinuationEndWindows
import all JainFirst.Floer.ContinuationEnds
import all JainFirst.Pairwise.ContinuationFullWindowArea
import all JainFirst.Pairwise.ContinuationChartCaps

/-!
# Literal labelled area with the independent continuation Hamiltonian

The actual full-width area of a genuinely length-dependent continuation
strip is recovered by the original energy and the original Hamiltonian
curvature, not by using a fixed-Hamiltonian comparison. When the ends are
constant and the actual centred endpoint charts are available, the radial
caps identify this area with evaluation on the native labelled class.
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Interval Manifold Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "T" => Icc (0 : ℝ) 1

section FullWindow

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- The exact energy-area-curvature identity holds across both boundary sides
of each finite full-width window of the actual continuation strip. -/
theorem ContinuationStrip.integral_density_eq_area_add_hamiltonian_sub_curvature_full_window
    (hω : form.IsNondegenerate) (u : ContinuationStrip D lower upper input output)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ z in Icc a b ×ˢ T, continuationDensity D u.map z) =
      (∫ z in Icc a b ×ˢ T, stripSymplecticAreaDensity form (stripMap u.map) z) +
        ((∫ t in (0 : ℝ)..1, D.hamiltonian ((b, t), stripMap u.map (b, t))) -
          ∫ t in (0 : ℝ)..1, D.hamiltonian ((a, t), stripMap u.map (a, t))) -
      ∫ z in Icc a b ×ˢ T, D.curvature z (stripMap u.map z) := by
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
  have hR := tendsto_integral_fixed_window (a := a) (b := b)
    (u.continuous_curvature.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
      hc hd hcpos hdlt
  have hcut (s : ℝ) : Tendsto
      (fun n ↦ ∫ t in c n..d n, D.hamiltonian ((s, t), stripMap u.map (s, t))) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, D.hamiltonian ((s, t), stripMap u.map (s, t)))) := by
    have hK : Continuous (uncurry fun t x ↦ D.hamiltonian ((s, t), x)) :=
      D.hamiltonian.contMDiff.continuous.comp
        ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
    have h := ((continuous_cut_integral u hK).tendsto (stripParameter s, (0, 1))).comp
      (tendsto_const_nhds.prodMk_nhds (hc.prodMk_nhds hd))
    simpa only [Function.comp_def, stripMap] using h
  apply tendsto_nhds_unique hE
  apply ((hA.add ((hcut b).sub (hcut a))).sub hR).congr
  intro n
  have harea : (∫ z in Icc (a, c n) (b, d n), continuationAreaDensity (form := form) u.map z) =
      ∫ z in Icc (a, c n) (b, d n), stripSymplecticAreaDensity form (stripMap u.map) z :=
    setIntegral_congr_fun measurableSet_Icc (fun z hz ↦
      (u.areaDensity_eq_intrinsic ⟨(hcpos n).trans_le hz.1.2, hz.2.2.trans_lt (hdlt n)⟩).symm)
  simpa only [← harea] using
    (u.integral_density_eq_area_add_boundary_sub_curvature hω hab (hcpos n) (hcd n) (hdlt n)).symm

private theorem tendsto_integral_closedStrip_lengths {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f openStrip) {a b : ℕ → ℝ}
    (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop) :
    Tendsto (fun n ↦ ∫ z in Icc (a n) (b n) ×ˢ T, f z) atTop (𝓝 (∫ z in openStrip, f z)) := by
  have hf' : IntegrableOn f ((univ : Set ℝ) ×ˢ T) := by
    change Integrable f ((volume : Measure (ℝ × ℝ)).restrict ((univ : Set ℝ) ×ˢ T))
    rw [← restrict_openStrip_eq_closedStrip]
    exact hf
  have hsub (n : ℕ) : Icc (a n) (b n) ×ˢ T ⊆ (univ : Set ℝ) ×ˢ T := prod_mono (subset_univ _) Subset.rfl
  have hcov : AECover ((volume : Measure (ℝ × ℝ)).restrict ((univ : Set ℝ) ×ˢ T)) atTop
      (fun n ↦ Icc (a n) (b n) ×ˢ T) := by
    refine ⟨ae_restrict_of_forall_mem (MeasurableSet.univ.prod measurableSet_Icc)
      (fun z hz ↦ ?_), fun _ ↦ measurableSet_Icc.prod measurableSet_Icc⟩
    filter_upwards [ha.eventually (eventually_le_atBot z.1),
      hb.eventually (eventually_ge_atTop z.1)] with n han hbn
    exact ⟨⟨han, hbn⟩, hz.2⟩
  rw [restrict_openStrip_eq_closedStrip]
  simpa only [Measure.restrict_restrict_of_subset (hsub _)] using
    hcov.integral_tendsto_of_countably_generated hf'

/-- The actual full-width area limit of a cylindrical continuation strip
includes its precise, possibly nonzero, curvature correction. -/
theorem ContinuationStrip.tendsto_integral_symplecticArea_full_windows_with_curvature
    (hω : form.IsNondegenerate) (u : ContinuationStrip D lower upper input output)
    {R : ℝ} {Hm Hp : ℝ → M → ℝ} (hends : D.CylindricalEnds R Hm Hp)
    (hHm : Continuous (uncurry Hm)) (hHp : Continuous (uncurry Hp))
    {a b : ℕ → ℝ} (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop) :
    Tendsto (fun n ↦ ∫ z in Icc (a n) (b n) ×ˢ T,
      stripSymplecticAreaDensity form (stripMap u.map) z) atTop
      (𝓝 (u.energy - (continuationEndIntegral Hp input - continuationEndIntegral Hm output) +
        ∫ z in openStrip, D.curvature z (stripMap u.map z))) := by
  have hE := u.tendsto_integral_density_full_windows ha hb
  have hR := tendsto_integral_closedStrip_lengths (u.curvature_integrable hends) ha hb
  have hp := u.tendsto_hamiltonian_integral_atInput hends hHp hb
    (tendsto_const_nhds (x := (0 : ℝ))) (tendsto_const_nhds (x := (1 : ℝ)))
  have hm := u.tendsto_hamiltonian_integral_atOutput hends hHm ha
    (tendsto_const_nhds (x := (0 : ℝ))) (tendsto_const_nhds (x := (1 : ℝ)))
  apply ((hE.sub (hp.sub hm)).add hR).congr'
  filter_upwards [ha.eventually (eventually_le_atBot (0 : ℝ)),
    hb.eventually (eventually_ge_atTop (0 : ℝ))] with n han hbn
  linarith [u.integral_density_eq_area_add_hamiltonian_sub_curvature_full_window hω (han.trans hbn)]

end FullWindow

section ClassArea

variable {E H M V F H' : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  {form : SmoothTwoForm I M} {D : ContinuationData form} {L₀ L₁ : Set M}
  [∀ j, ChartedSpace H' (nativeTwoLabels L₀ L₁ j)]
  [∀ j, IsManifold I' ∞ (nativeTwoLabels L₀ L₁ j)]
  [∀ j, SigmaCompactSpace (nativeTwoLabels L₀ L₁ j)]
  {input output : C(ChordInterval, M)}

/-- For constant ends with actual centred symplectic label charts, the
native integral class of a length-dependent continuation strip computes
the full area with its literal endpoint and curvature corrections. The
capped representatives are constructed, not assumed. -/
theorem ContinuationStrip.areaEvaluation_nativeClass_eq_energy_sub_hamiltonian_add_curvature
    (u : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (hω : form.IsNondegenerate) {R : ℝ} {Hm Hp : ℝ → M → ℝ}
    (hends : D.CylindricalEnds R Hm Hp) (hHm : Continuous (uncurry Hm)) (hHp : Continuous (uncurry Hp))
    (DMinus DPlus : StripData form)
    (hdataMinus : ∀ᶠ s in atBot, D.AgreesOnSlice DMinus s)
    (hdataPlus : ∀ᶠ s in atTop, D.AgreesOnSlice DPlus s)
    (hclosed : mextDeriv form.val = 0)
    (hL : ∀ j, IsSmoothEmbedding I' I ∞ (Subtype.val : nativeTwoLabels L₀ L₁ j → M))
    (hVan : ∀ j, mpullback I' I (Subtype.val : nativeTwoLabels L₀ L₁ j → M) form.val = 0)
    {σMinus σPlus : SymplecticForm V}
    (ψMinus ψPlus : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {xMinus xPlus : M}
    (hxMinus : xMinus ∈ ψMinus.source) (hxPlus : xPlus ∈ ψPlus.source)
    (hcentreMinus : ψMinus xMinus = 0) (hcentrePlus : ψPlus xPlus = 0)
    (hendMinus : ∀ t, output t = xMinus) (hendPlus : ∀ t, input t = xPlus)
    {QMinus₀ QMinus₁ QPlus₀ QPlus₁ : Submodule ℝ V}
    (hMinus₀ : ψMinus.toOpenPartialHomeomorph.IsImage L₀ QMinus₀)
    (hMinus₁ : ψMinus.toOpenPartialHomeomorph.IsImage L₁ QMinus₁)
    (hPlus₀ : ψPlus.toOpenPartialHomeomorph.IsImage L₀ QPlus₀)
    (hPlus₁ : ψPlus.toOpenPartialHomeomorph.IsImage L₁ QPlus₁)
    (hformMinus : ∀ y ∈ ψMinus.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σMinus (mfderiv I 𝓘(ℝ, V) ψMinus y v) (mfderiv I 𝓘(ℝ, V) ψMinus y w))
    (hformPlus : ∀ y ∈ ψPlus.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σPlus (mfderiv I 𝓘(ℝ, V) ψPlus y v) (mfderiv I 𝓘(ℝ, V) ψPlus y w)) :
    PolygonClass.areaEvaluation (nativeTwoLabels L₀ L₁) form hclosed
      (fun j ↦ (hL j).contMDiff) hVan (nativeClassUnrelabel L₀ L₁ u.polygonClass) =
        u.energy - (continuationEndIntegral Hp input - continuationEndIntegral Hm output) +
          ∫ z in openStrip, D.curvature z (stripMap u.map z) := by
  obtain ⟨a, b, W, ha, hb, _, _, hclass, hcap⟩ :=
    u.exists_capped_representatives hω DMinus DPlus hdataMinus hdataPlus hL ψMinus ψPlus hxMinus hxPlus
      hcentreMinus hcentrePlus hendMinus hendPlus hMinus₀ hMinus₁ hPlus₀ hPlus₁ hformMinus hformPlus
  let A := PolygonClass.areaEvaluation (nativeTwoLabels L₀ L₁) form hclosed
    (fun j ↦ (hL j).contMDiff) hVan (nativeClassUnrelabel L₀ L₁ u.polygonClass)
  have harea (n : ℕ) : A = ∫ z in unitSquare, planeAreaDensity form.val (W n).map z := by
    dsimp only [A]
    rw [← hclass n]
    exact areaEvaluation_polygonClass_eq_setIntegral form hclosed
      (fun j ↦ (hL j).contMDiff) hVan (W n).toLabelledSquare
      (W n).isOpen_domain (W n).unitSquare_subset (W n).contMDiffOn_map (W n).apply_eq
      (W n).isOpen_bottomDomain (W n).Icc_subset_bottomDomain
      (W n).contMDiffOn_bottomCurve (W n).bottomCurve_eq
      (W n).isOpen_topDomain (W n).Icc_subset_topDomain
      (W n).contMDiffOn_topCurve (W n).topCurve_eq
  have hlim := hcap.add
    (u.tendsto_integral_symplecticArea_full_windows_with_curvature hω hends hHm hHp ha hb)
  simp only [zero_add] at hlim
  have hconstant : Tendsto (fun _ : ℕ ↦ A) atTop
      (𝓝 (u.energy - (continuationEndIntegral Hp input - continuationEndIntegral Hm output) +
        ∫ z in openStrip, D.curvature z (stripMap u.map z))) := by
    apply hlim.congr
    intro n
    rw [sub_add_cancel, harea n]
  exact tendsto_nhds_unique tendsto_const_nhds hconstant

/-- For the actual independent-data interpolation, the deviation between
geometric energy and labelled class area plus the two end actions is
bounded by the genuine end Hamiltonian gap. The only capping assumptions
are the actual constant chords and their centred symplectic label charts. -/
theorem cylindricalContinuationBetween_energy_sub_classArea_sub_actions_abs_le
    (P Q : StripData form)
    (u : ContinuationStrip (cylindricalContinuationBetween P Q)
      (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (hω : form.IsNondegenerate) (hclosed : mextDeriv form.val = 0)
    (hL : ∀ j, IsSmoothEmbedding I' I ∞ (Subtype.val : nativeTwoLabels L₀ L₁ j → M))
    (hVan : ∀ j, mpullback I' I (Subtype.val : nativeTwoLabels L₀ L₁ j → M) form.val = 0)
    {σMinus σPlus : SymplecticForm V}
    (ψMinus ψPlus : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {xMinus xPlus : M}
    (hxMinus : xMinus ∈ ψMinus.source) (hxPlus : xPlus ∈ ψPlus.source)
    (hcentreMinus : ψMinus xMinus = 0) (hcentrePlus : ψPlus xPlus = 0)
    (hendMinus : ∀ t, output t = xMinus) (hendPlus : ∀ t, input t = xPlus)
    {QMinus₀ QMinus₁ QPlus₀ QPlus₁ : Submodule ℝ V}
    (hMinus₀ : ψMinus.toOpenPartialHomeomorph.IsImage L₀ QMinus₀)
    (hMinus₁ : ψMinus.toOpenPartialHomeomorph.IsImage L₁ QMinus₁)
    (hPlus₀ : ψPlus.toOpenPartialHomeomorph.IsImage L₀ QPlus₀)
    (hPlus₁ : ψPlus.toOpenPartialHomeomorph.IsImage L₁ QPlus₁)
    (hformMinus : ∀ y ∈ ψMinus.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σMinus (mfderiv I 𝓘(ℝ, V) ψMinus y v) (mfderiv I 𝓘(ℝ, V) ψMinus y w))
    (hformPlus : ∀ y ∈ ψPlus.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σPlus (mfderiv I 𝓘(ℝ, V) ψPlus y v) (mfderiv I 𝓘(ℝ, V) ψPlus y w))
    {Δ : ℝ} (hΔ : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
      |Q.hamiltonian (t, x) - P.hamiltonian (t, x)| ≤ Δ) :
    let A := PolygonClass.areaEvaluation (nativeTwoLabels L₀ L₁) form hclosed
      (fun j ↦ (hL j).contMDiff) hVan (nativeClassUnrelabel L₀ L₁ u.polygonClass)
    |u.energy - A - (continuationEndIntegral (fun t x ↦ Q.hamiltonian (t, x)) input -
      continuationEndIntegral (fun t x ↦ P.hamiltonian (t, x)) output)| ≤ Δ := by
  let D := cylindricalContinuationBetween P Q
  let Hm (t : ℝ) (x : M) := P.hamiltonian (t, x)
  let Hp (t : ℝ) (x : M) := Q.hamiltonian (t, x)
  have hPm : Continuous (uncurry Hm) := P.hamiltonian.contMDiff.continuous
  have hQp : Continuous (uncurry Hp) := Q.hamiltonian.contMDiff.continuous
  have hm : ∀ᶠ s in atBot, D.AgreesOnSlice P s := by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
    let h := cylindricalContinuationBetween_exact_negative P Q
    exact ⟨h.hamiltonian s hs, h.complexStructure s hs⟩
  have hp : ∀ᶠ s in atTop, D.AgreesOnSlice Q s := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    let h := cylindricalContinuationBetween_exact_positive P Q
    exact ⟨h.hamiltonian s hs, h.complexStructure s hs⟩
  let A := PolygonClass.areaEvaluation (nativeTwoLabels L₀ L₁) form hclosed
    (fun j ↦ (hL j).contMDiff) hVan (nativeClassUnrelabel L₀ L₁ u.polygonClass)
  have harea : A = u.energy - (continuationEndIntegral Hp input - continuationEndIntegral Hm output) +
      ∫ z in openStrip, D.curvature z (stripMap u.map z) :=
    u.areaEvaluation_nativeClass_eq_energy_sub_hamiltonian_add_curvature hω
      (cylindricalContinuationBetween_ends P Q) hPm hQp P Q hm hp hclosed hL hVan
      ψMinus ψPlus hxMinus hxPlus hcentreMinus hcentrePlus hendMinus hendPlus
      hMinus₀ hMinus₁ hPlus₀ hPlus₁ hformMinus hformPlus
  have heq : u.energy - A - (continuationEndIntegral Hp input - continuationEndIntegral Hm output) =
      -(∫ z in openStrip, D.curvature z (stripMap u.map z)) := by linarith
  change |u.energy - A - (continuationEndIntegral Hp input - continuationEndIntegral Hm output)| ≤ Δ
  rw [heq, abs_neg]
  exact (abs_integral_le_integral_abs (μ := (volume : Measure (ℝ × ℝ)).restrict openStrip)
    (f := fun z ↦ D.curvature z (stripMap u.map z))).trans
      (cylindricalContinuationBetween_curvatureCost_le P Q u hΔ)

end ClassArea

end JainFirst.Floer
