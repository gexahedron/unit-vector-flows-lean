module

public import JainFirst.Floer.ContinuationCore
public import JainFirst.Floer.StripParameterTopology
public import TauCeti.Geometry.Symplectic.Floer.Manifold
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Actual continuation energy and the Hamiltonian curvature correction

All densities in this file are evaluated on the native compactified map.
The partial length derivative is derived from the given smooth Hamiltonian;
it is not supplied as an abstract energy or compactness certificate.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Interval Manifold Topology

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- The literal partial length derivative of the continuation Hamiltonian. -/
def ContinuationData.curvature (D : ContinuationData form) (z : ℝ × ℝ) (x : M) : ℝ :=
  fderiv ℝ (fun w ↦ D.hamiltonian (w, x)) z (1, 0)

/-- Actual symplectic area density on the open strip. -/
def continuationAreaDensity (u : C(ChordInterval × ChordInterval, M))
    (z : ℝ × ℝ) : ℝ :=
  form.eval₂ (stripMap u z)
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u) z (1, 0))
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u) z (0, 1))

/-- Smoothness of the Hamiltonian makes its partial length derivative jointly continuous. -/
theorem ContinuationData.continuous_curvature (D : ContinuationData form) :
    Continuous (fun p : (ℝ × ℝ) × M ↦ D.curvature p.1 p.2) := by
  have hK : ContMDiff (I.prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ) (0 + 1)
      (uncurry fun (x : M) (z : ℝ × ℝ) ↦ D.hamiltonian (z, x)) :=
    (D.hamiltonian.contMDiff.comp (contMDiff_snd.prodMk contMDiff_fst)).of_le (by simp)
  have hd : ContMDiff (I.prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ →L[ℝ] ℝ) 0
      (fun p : M × (ℝ × ℝ) ↦ fderiv ℝ (fun z ↦ D.hamiltonian (z, p.1)) p.2) :=
    fun _ ↦ hK.contMDiffAt.fderiv_right le_rfl
  exact ((hd.comp (contMDiff_snd.prodMk contMDiff_fst)).clm_apply
    (contMDiff_const (c := ((1 : ℝ), (0 : ℝ))))).continuous

/-- The native curvature agrees with the curvature of `K(s,t,x) dt`. -/
theorem ContinuationData.curvature_eq_intrinsic (D : ContinuationData form)
    (z : ℝ × ℝ) (x : M) :
    D.curvature z x = form.hamiltonianCurvature (fun _ _ ↦ 0)
      (fun w y ↦ D.hamiltonian (w, y)) z x := by
  rw [SmoothTwoForm.hamiltonianCurvature_zero_left]
  rfl

variable {D : ContinuationData form} {lower upper : ChordInterval → Set M}
  {input output : C(ChordInterval, M)}

/-- The integral of the literal continuation energy density. -/
def ContinuationStrip.energy (u : ContinuationStrip D lower upper input output) : ℝ :=
  ∫ z in openStrip, continuationDensity D u.map z

theorem ContinuationStrip.continuous_stripMap
    (u : ContinuationStrip D lower upper input output) : Continuous (stripMap u.map) :=
  u.map.continuous.comp ((continuous_stripParameter.comp continuous_fst).prodMk
    (continuous_projIcc.comp continuous_snd))

/-- The native equation identifies the perturbed time derivative with `J ∂s u`. -/
theorem ContinuationStrip.timeDerivative_eq_complexStructure
    (u : ContinuationStrip D lower upper input output)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    continuationTimeDerivative D u.map z =
      D.complexStructure.tangentEndomorphism (z, stripMap u.map z)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (1, 0)) := by
  have h := eq_neg_of_add_eq_zero_left (u.equation z hz)
  rw [h, map_neg, ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply,
    neg_neg]

theorem ContinuationStrip.density_nonneg (u : ContinuationStrip D lower upper input output)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) : 0 ≤ continuationDensity D u.map z := by
  rw [continuationDensity, u.timeDerivative_eq_complexStructure hz]
  by_cases h : mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) z (1, 0) = 0
  · simp [h]
  · exact (D.tame _ _ _ h).le

theorem ContinuationStrip.energy_nonneg (u : ContinuationStrip D lower upper input output) :
    0 ≤ u.energy :=
  integral_nonneg_of_ae
    (ae_restrict_of_forall_mem (isOpen_Ioo.preimage continuous_snd).measurableSet
      fun _ hz ↦ u.density_nonneg hz)

/-- In the unperturbed comparison used by the planar graph argument, the actual
energy density is exactly the actual symplectic area density. -/
theorem ContinuationStrip.density_eq_area_of_zero_hamiltonian
    (u : ContinuationStrip D lower upper input output)
    (hD : ∀ z x, D.hamiltonian (z, x) = 0) (z : ℝ × ℝ) :
    continuationDensity D u.map z = continuationAreaDensity (form := form) u.map z := by
  rw [continuationDensity, continuationTimeDerivative,
    show (fun x ↦ D.hamiltonian (z, x)) = (fun _ ↦ 0) from funext (hD z),
    SmoothTwoForm.hamiltonianVectorField_const]
  simp only [Pi.zero_apply, sub_zero, continuationAreaDensity]

/-- The native unperturbed continuation area is integrable. -/
theorem ContinuationStrip.area_integrable_of_zero_hamiltonian
    (u : ContinuationStrip D lower upper input output)
    (hD : ∀ z x, D.hamiltonian (z, x) = 0) :
    IntegrableOn (continuationAreaDensity (form := form) u.map) openStrip :=
  u.finiteEnergy.congr_fun (fun z _ ↦ u.density_eq_area_of_zero_hamiltonian hD z)
    (isOpen_Ioo.preimage continuous_snd).measurableSet

/-- Moving graph boundary conditions require no Hamiltonian term when the
intersection complexes use the unperturbed equation. -/
theorem ContinuationStrip.energy_eq_area_of_zero_hamiltonian
    (u : ContinuationStrip D lower upper input output)
    (hD : ∀ z x, D.hamiltonian (z, x) = 0) :
    u.energy = ∫ z in openStrip, continuationAreaDensity (form := form) u.map z := by
  simp only [ContinuationStrip.energy, u.density_eq_area_of_zero_hamiltonian hD]

/-- The literal continuation density is the already formalized intrinsic Floer density. -/
theorem ContinuationStrip.density_eq_intrinsic (u : ContinuationStrip D lower upper input output)
    (z : ℝ × ℝ) :
    continuationDensity D u.map z = form.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w x ↦ D.hamiltonian (w, x)) (stripMap u.map) z := by
  rw [SmoothTwoForm.floerEnergyDensity_def,
    SmoothTwoForm.perturbedMFDeriv_apply_stdComplexLineReal,
    SmoothTwoForm.perturbedMFDeriv_apply_stdComplexLineImag]
  simp only [SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero,
    stdComplexLineReal_eq, stdComplexLineImag_eq,
    continuationDensity, continuationTimeDerivative]

/-- Curvature along the actual compactified map is continuous, hence integrable
on every compact rectangle. -/
theorem ContinuationStrip.continuous_curvature (u : ContinuationStrip D lower upper input output) :
    Continuous (fun z ↦ D.curvature z (stripMap u.map z)) :=
  D.continuous_curvature.comp (continuous_id.prodMk u.continuous_stripMap)

variable [FiniteDimensional ℝ E]

set_option backward.isDefEq.respectTransparency false in
/-- The continuation term is the total derivative minus the partial length derivative. -/
theorem ContinuationStrip.density_eq_area_add_derivative_sub_curvature
    (hω : form.IsNondegenerate) (u : ContinuationStrip D lower upper input output)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    continuationDensity D u.map z = continuationAreaDensity (form := form) u.map z +
      fderiv ℝ (fun w ↦ D.hamiltonian (w, stripMap u.map w)) z (1, 0) -
      D.curvature z (stripMap u.map z) := by
  have hsm := u.smooth.mono (show openStrip ⊆ closedStrip from
    fun _ h ↦ Ioo_subset_Icc_self h)
  have hu := (hsm.contMDiffAt ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)).mdifferentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hKt := (D.hamiltonian.contMDiff.mdifferentiable
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)).mdifferentiableAt (x := (z, stripMap u.map z))
  have h := hω.floerEnergyDensity_eq (Ks := fun _ _ ↦ 0)
    (Kt := fun w x ↦ D.hamiltonian (w, x)) hu mdifferentiableAt_const hKt
  rw [← u.density_eq_intrinsic, ← D.curvature_eq_intrinsic] at h
  have hzero : fderiv ℝ (fun _ : ℝ × ℝ ↦ (0 : ℝ)) z = 0 :=
    fderiv_const_apply (𝕜 := ℝ) (x := z) (0 : ℝ)
  rw [hzero, zero_apply, sub_zero] at h
  simpa only [stdComplexLineReal_eq, stdComplexLineImag_eq, continuationAreaDensity] using h

set_option backward.isDefEq.respectTransparency false in
/-- Finite interior rectangles satisfy the actual continuation energy identity. -/
theorem ContinuationStrip.integral_density_eq_area_add_boundary_sub_curvature
    (hω : form.IsNondegenerate) (u : ContinuationStrip D lower upper input output)
    {a b c d : ℝ} (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d) (hd : d < 1) :
    (∫ z in Icc (a, c) (b, d), continuationDensity D u.map z) =
      (∫ z in Icc (a, c) (b, d), continuationAreaDensity (form := form) u.map z) +
        ((∫ t in c..d, D.hamiltonian ((b, t), stripMap u.map (b, t))) -
          ∫ t in c..d, D.hamiltonian ((a, t), stripMap u.map (a, t))) -
        ∫ z in Icc (a, c) (b, d), D.curvature z (stripMap u.map z) := by
  have hsub : Icc (a, c) (b, d) ⊆ openStrip :=
    fun z hz ↦ ⟨hc.trans_le hz.1.2, hz.2.2.trans_lt hd⟩
  have hsm := (u.smooth.mono (show openStrip ⊆ closedStrip from
    fun _ h ↦ Ioo_subset_Icc_self h)).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)
  have hE : IntegrableOn (form.floerEnergyDensity (fun _ _ ↦ 0)
      (fun w x ↦ D.hamiltonian (w, x)) (stripMap u.map)) (Icc (a, c) (b, d)) :=
    (u.finiteEnergy.mono_set hsub).congr_fun
      (fun z _ ↦ u.density_eq_intrinsic z) measurableSet_Icc
  have hR : IntegrableOn (fun z ↦ form.hamiltonianCurvature (fun _ _ ↦ 0)
      (fun w x ↦ D.hamiltonian (w, x)) z (stripMap u.map z)) (Icc (a, c) (b, d)) := by
    simpa only [← D.curvature_eq_intrinsic] using
      u.continuous_curvature.continuousOn.integrableOn_compact isCompact_Icc
  have h := hω.integral_floerEnergyDensity
    (Ks := fun _ _ ↦ 0) (Kt := fun w x ↦ D.hamiltonian (w, x))
    (isOpen_Ioo.preimage continuous_snd) hsm contMDiffOn_const
    ((D.hamiltonian.contMDiff.of_le (by simp)).contMDiffOn)
    (show (a, c) ≤ (b, d) from ⟨hab, hcd⟩) hsub hE hR
  simpa only [← u.density_eq_intrinsic, ← D.curvature_eq_intrinsic,
    intervalIntegral.integral_zero, zero_add, sub_zero, stdComplexLineReal_eq,
    stdComplexLineImag_eq, continuationAreaDensity] using h

end JainFirst.Floer
