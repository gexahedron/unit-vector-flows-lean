module

public import JainFirst.Floer.ContinuationEnergy
import TauCeti.Analysis.Calculus.FDeriv.Prod
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain

/-!
# Cylindrical continuation data have a finite, uniform curvature allowance

The allowance is obtained from the actual partial derivative of the Hamiltonian.
It requires no continuation-count, compactification, or energy-identity certificate.
For uniformity the target images must lie in one specified compact set.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Interval Manifold Topology

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}

/-- Literal equality with length-independent Hamiltonians on both ends. -/
def ContinuationData.CylindricalEnds (D : ContinuationData form)
    (R : ℝ) (Hminus Hplus : ℝ → M → ℝ) : Prop :=
  (∀ s < -R, ∀ t x, D.hamiltonian ((s, t), x) = Hminus t x) ∧
    (∀ s, R < s → ∀ t x, D.hamiltonian ((s, t), x) = Hplus t x)

/-- A cylindrical end has zero actual length curvature. -/
theorem ContinuationData.CylindricalEnds.curvature_eq_zero {R : ℝ}
    {Hminus Hplus : ℝ → M → ℝ} (hends : D.CylindricalEnds R Hminus Hplus)
    {z : ℝ × ℝ} (hz : z.1 ∉ Icc (-R) R) (x : M) : D.curvature z x = 0 := by
  by_cases hs : -R ≤ z.1
  · have hs' : R < z.1 := lt_of_not_ge (fun h ↦ hz ⟨hs, h⟩)
    have heq : (fun w : ℝ × ℝ ↦ D.hamiltonian (w, x)) =ᶠ[𝓝 z]
        (fun w ↦ Hplus w.2 x) :=
      eventually_of_mem ((isOpen_Ioi.preimage continuous_fst).mem_nhds hs')
        (fun w hw ↦ hends.2 w.1 hw w.2 x)
    rw [ContinuationData.curvature, heq.fderiv_eq]
    exact fderiv_comp_snd_apply_mk_zero (fun t ↦ Hplus t x) z 1
  · have hs' : z.1 < -R := lt_of_not_ge hs
    have heq : (fun w : ℝ × ℝ ↦ D.hamiltonian (w, x)) =ᶠ[𝓝 z]
        (fun w ↦ Hminus w.2 x) :=
      eventually_of_mem ((isOpen_Iio.preimage continuous_fst).mem_nhds hs')
        (fun w hw ↦ hends.1 w.1 hw w.2 x)
    rw [ContinuationData.curvature, heq.fderiv_eq]
    exact fderiv_comp_snd_apply_mk_zero (fun t ↦ Hminus t x) z 1

private theorem outside_curvature_window {R : ℝ} {Hminus Hplus : ℝ → M → ℝ}
    (hends : D.CylindricalEnds R Hminus Hplus) {z : ℝ × ℝ}
    (hz : z ∈ openStrip \ (Icc (-R) R ×ˢ Ioo (0 : ℝ) 1)) (x : M) :
    D.curvature z x = 0 :=
  hends.curvature_eq_zero (fun hs ↦ hz.2 ⟨hs, hz.1⟩) x

variable {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- Cylindrical continuation data make the actual curvature integrable along
every native continuation strip. Target compactness is unnecessary here. -/
theorem ContinuationStrip.curvature_integrable
    (u : ContinuationStrip D lower upper input output) {R : ℝ}
    {Hminus Hplus : ℝ → M → ℝ} (hends : D.CylindricalEnds R Hminus Hplus) :
    IntegrableOn (fun z ↦ D.curvature z (stripMap u.map z)) openStrip := by
  have hband : IntegrableOn (fun z ↦ D.curvature z (stripMap u.map z))
      (Icc (-R) R ×ˢ Ioo (0 : ℝ) 1) :=
    (u.continuous_curvature.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono subset_rfl Ioo_subset_Icc_self)
  have hout : IntegrableOn (fun z ↦ D.curvature z (stripMap u.map z))
      (openStrip \ (Icc (-R) R ×ˢ Ioo (0 : ℝ) 1)) :=
    integrableOn_zero.congr_fun
      (fun z hz ↦ (outside_curvature_window hends hz (stripMap u.map z)).symm)
      ((isOpen_Ioo.preimage continuous_snd).measurableSet.diff
        (measurableSet_Icc.prod measurableSet_Ioo))
  exact (hband.union hout).mono_set (by
    intro z hz
    by_cases h : z ∈ Icc (-R) R ×ˢ Ioo (0 : ℝ) 1
    · exact Or.inl h
    · exact Or.inr ⟨hz, h⟩)

/-- The explicit curvature allowance is the pointwise bound times the area of
the finite support window. No supremum over strip solutions is required. -/
theorem ContinuationData.curvature_cost_le_of_bound (D : ContinuationData form)
    {R A : ℝ} {Hminus Hplus : ℝ → M → ℝ} (hends : D.CylindricalEnds R Hminus Hplus)
    {C : Set M}
    (hbound : ∀ z ∈ Icc (-R) R ×ˢ Icc (0 : ℝ) 1, ∀ x ∈ C, |D.curvature z x| ≤ A)
    (v : ℝ × ℝ → M) (hv : ∀ z ∈ openStrip, v z ∈ C) :
    (∫ z in openStrip, |D.curvature z (v z)|) ≤
      A * volume.real (Icc (-R) R ×ˢ Ioo (0 : ℝ) 1) := by
  let S : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Ioo (0 : ℝ) 1
  have hS : S ⊆ openStrip := fun _ hz ↦ hz.2
  have hfinite : volume S < ⊤ :=
    (measure_mono (prod_mono subset_rfl Ioo_subset_Icc_self)).trans_lt
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hsupport : (∫ z in openStrip, |D.curvature z (v z)|) =
      ∫ z in S, |D.curvature z (v z)| :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (isOpen_Ioo.preimage continuous_snd).measurableSet hS
      (fun z hz ↦ by rw [outside_curvature_window hends hz (v z), abs_zero])
  rw [hsupport]
  have hb := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure (ℝ × ℝ)))
    (f := fun z ↦ |D.curvature z (v z)|) hfinite (C := A) (fun z hz ↦ by
      simpa only [Real.norm_eq_abs, abs_abs] using
        hbound z ⟨hz.1, Ioo_subset_Icc_self hz.2⟩ (v z) (hv z (hS hz)))
  have hn : 0 ≤ ∫ z in S, |D.curvature z (v z)| := integral_nonneg fun _ ↦ abs_nonneg _
  simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using hb

/-- A single compact target window bounds the curvature cost of every map in
that window. The constant depends only on the actual continuation Hamiltonian,
the cylindrical cutoff, and the window; it is independent of the strip. -/
theorem ContinuationData.exists_curvature_cost_bound (D : ContinuationData form)
    {R : ℝ} {Hminus Hplus : ℝ → M → ℝ} (hends : D.CylindricalEnds R Hminus Hplus)
    {C : Set M} (hC : IsCompact C) :
    ∃ B > (0 : ℝ), ∀ v : ℝ × ℝ → M, (∀ z ∈ openStrip, v z ∈ C) →
      (∫ z in openStrip, |D.curvature z (v z)|) ≤ B := by
  have hcompact : IsCompact ((Icc (-R) R ×ˢ Icc (0 : ℝ) 1) ×ˢ C) :=
    (isCompact_Icc.prod isCompact_Icc).prod hC
  obtain ⟨A, hA⟩ := hcompact.exists_bound_of_continuousOn D.continuous_curvature.continuousOn
  let Aplus := max A 0 + 1
  have hAplus : 0 < Aplus := by dsimp [Aplus]; positivity
  have hbound : ∀ z ∈ Icc (-R) R ×ˢ Icc (0 : ℝ) 1,
      ∀ x ∈ C, |D.curvature z x| ≤ Aplus := by
    intro z hz x hx
    have h := hA (z, x) ⟨hz, hx⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans ((le_max_left A 0).trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨Aplus * (volume.real (Icc (-R) R ×ˢ Ioo (0 : ℝ) 1) + 1), by positivity,
    fun v hv ↦ (D.curvature_cost_le_of_bound hends hbound v hv).trans ?_⟩
  nlinarith

end JainFirst.Floer
