module

public import JainFirst.StripBubbleAccounting
public import JainFirst.StripCompactnessRescaling
public import JainFirst.StripCompactnessHamiltonianArea
public import TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold
public import TauCeti.Geometry.Symplectic.Floer.Rescaling.Manifold
import all JainFirst.Floer.Strip
import all JainFirst.StripCompactnessRescaling
import all Mathlib.Analysis.Complex.Basic
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Native strip equations and source rescaling

The native strip equation is the intrinsic perturbed complex-linearity equation.
Consequently the existing manifold chart and rescaling results apply to actual
strips, including time-dependent structures and nonzero Hamiltonians. The complex
source map and its two boundary traces are also recorded explicitly.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}
  {D : StripData form} {L₀ L₁ : Set M} {input output : HamiltonianChord D L₀ L₁}

/-- The intrinsic source-dependent structure of the native strip data. -/
def StripData.domainStructure (D : StripData form) (z : ℝ × ℝ) (x : M) :
    AlmostComplexStructure (TangentSpace I x) :=
  (D.complexStructure.freeze z.2).almostComplexStructureAt x

/-- A native strip satisfies the intrinsic perturbed complex-linearity equation. -/
theorem Strip.intrinsic_equation (u : Strip D input output) {z : ℝ × ℝ}
    (hz : z ∈ openStrip) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (D.domainStructure z (stripMap u.map z))
      (form.perturbedMFDeriv (fun _ _ ↦ 0)
        (fun w x ↦ D.hamiltonian (w.2, x)) (stripMap u.map) z).toLinearMap := by
  rw [isComplexLinearMap_stdComplexLine_iff]
  simpa only [ContinuousLinearMap.coe_coe,
    SmoothTwoForm.perturbedMFDeriv_apply_stdComplexLineReal,
    SmoothTwoForm.perturbedMFDeriv_apply_stdComplexLineImag,
    SmoothTwoForm.perturbedMFDeriv_apply,
    Pi.zero_apply, zero_smul, one_smul,
    SmoothTwoForm.hamiltonianVectorField_const, sub_zero, stdComplexLineReal_eq,
    stdComplexLineImag_eq, StripData.domainStructure,
    ContMDiffAlmostComplexStructure.almostComplexStructureAt_apply,
    ContMDiffAlmostComplexStructureFamily.freeze_apply, stripTimeDerivative] using
    u.timeDerivative_eq_complexStructure hz

/-- The actual strip map in complex source coordinates. -/
@[expose]
def Strip.complexMap (u : Strip D input output) : ℂ → M :=
  stripMap u.map ∘ Complex.equivRealProdCLM

/-- Native strip maps are smooth up to both complex boundary lines. -/
theorem Strip.complexMap_smooth (u : Strip D input output) :
    ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u.complexMap StripCompactness.complexStrip := by
  exact u.smooth.comp Complex.equivRealProdCLM.contDiff.contMDiff.contMDiffOn
    (fun z hz ↦ by exact hz)

/-- The lower real-source trace lies on the actual lower brane. -/
theorem Strip.complexMap_lower (u : Strip D input output) (s : ℝ) :
    u.complexMap (s : ℂ) ∈ L₀ := by
  simpa [Strip.complexMap, stripMap, chordParameter] using u.atLower (stripParameter s)

/-- The upper real-source trace lies on the actual upper brane. -/
theorem Strip.complexMap_upper (u : Strip D input output) (s : ℝ) :
    u.complexMap ((s : ℂ) + Complex.I) ∈ L₁ := by
  simpa [Strip.complexMap, stripMap, chordParameter] using u.atUpper (stripParameter s)

/-- A native complex strip map is smooth on every open subdomain of its interior. -/
theorem Strip.complexMap_smoothOn (u : Strip D input output) {Ω : Set ℂ}
    (hΩ : Ω ⊆ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1}) :
    ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u.complexMap Ω :=
  u.complexMap_smooth.mono fun _ hz ↦ Ioo_subset_Icc_self (hΩ hz)

private theorem complexMap_mfderiv (u : Strip D input output) {z : ℂ}
    (hz : z.im ∈ Ioo (0 : ℝ) 1) (w : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) I u.complexMap z w =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap u.map) (Complex.equivRealProdCLM z)
        (Complex.equivRealProdCLM w) := by
  have hd := ((u.smooth.mono (show openStrip ⊆ closedStrip from
    fun _ h ↦ Ioo_subset_Icc_self h)).contMDiffAt
      ((isOpen_Ioo.preimage continuous_snd).mem_nhds
        (show Complex.equivRealProdCLM z ∈ openStrip from hz))).mdifferentiableAt (by simp)
  have he : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) Complex.equivRealProdCLM z :=
    (Complex.equivRealProdCLM.contDiff.contMDiff :
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ Complex.equivRealProdCLM).mdifferentiableAt (by simp)
  rw [Strip.complexMap, mfderiv_comp z hd he, mfderiv_eq_fderiv,
    Complex.equivRealProdCLM.fderiv]
  rfl

/-- With zero Hamiltonian, the actual complex strip map satisfies the frozen-time
Cauchy–Riemann equation at every interior source point. -/
theorem Strip.complexMap_equation (u : Strip D input output)
    (hH : ∀ t x, D.hamiltonian (t, x) = 0) {z : ℂ}
    (hz : z.im ∈ Ioo (0 : ℝ) 1) :
    mfderiv 𝓘(ℝ, ℂ) I u.complexMap z Complex.I =
      D.complexStructure.freezeSmooth z.im (u.complexMap z)
        (mfderiv 𝓘(ℝ, ℂ) I u.complexMap z (1 : ℂ)) := by
  have ht := u.timeDerivative_eq_complexStructure (z := Complex.equivRealProdCLM z) hz
  have hzero : (fun x ↦ D.hamiltonian ((Complex.equivRealProdCLM z).2, x)) =
      fun _ ↦ 0 := funext (hH _)
  rw [stripTimeDerivative, hzero, SmoothTwoForm.hamiltonianVectorField_const,
    Pi.zero_apply, sub_zero] at ht
  rw [complexMap_mfderiv u hz Complex.I, complexMap_mfderiv u hz 1]
  change _ = (D.complexStructure.freezeSmooth z.im).toEndomorphism _ _
  rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
    ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
  exact ht

/-- For zero Hamiltonian, actual area and native complex energy density agree on
the open strip. No constancy assumption on the time-dependent structure is used. -/
theorem Strip.complexMap_areaDensity (u : Strip D input output)
    (hH : ∀ t x, D.hamiltonian (t, x) = 0) {z : ℂ}
    (hz : z.im ∈ Ioo (0 : ℝ) 1) :
    boundaryAreaDensity form u.complexMap univ z = u.complexDensity z := by
  rw [boundaryAreaDensity, mfderivWithin_univ,
    complexMap_mfderiv u hz 1, complexMap_mfderiv u hz Complex.I]
  rw [Strip.complexDensity, indicator_of_mem (show
    z ∈ Complex.equivRealProdCLM ⁻¹' openStrip from hz)]
  have hzero : (fun x ↦ D.hamiltonian ((Complex.equivRealProdCLM z).2, x)) =
      fun _ ↦ 0 := funext (hH _)
  rw [stripDensity, stripTimeDerivative, hzero,
    SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero]
  rfl

variable [FiniteDimensional ℝ E]

/-- Reading a native strip in a target chart gives the coordinate equation and
smoothness there. The only image requirement is membership in that chart. -/
theorem Strip.coordinate_equation (u : Strip D input output) (p : M)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUS : U ⊆ openStrip)
    (hchart : MapsTo (stripMap u.map) U (extChartAt I p).source) :
    ContDiffOn ℝ 3 (extChartAt I p ∘ stripMap u.map) U ∧ ∀ z ∈ U,
      fderiv ℝ (extChartAt I p ∘ stripMap u.map) z stdComplexLineImag -
        form.hamiltonianOneFormInChartAt p (fun _ _ ↦ 0)
          (fun w x ↦ D.hamiltonian (w.2, x))
          (z, (extChartAt I p ∘ stripMap u.map) z) stdComplexLineImag =
      TauCeti.Floer.almostComplexInChartAt I p D.domainStructure
        (z, (extChartAt I p ∘ stripMap u.map) z)
        (fderiv ℝ (extChartAt I p ∘ stripMap u.map) z stdComplexLineReal -
          form.hamiltonianOneFormInChartAt p (fun _ _ ↦ 0)
            (fun w x ↦ D.hamiltonian (w.2, x))
            (z, (extChartAt I p ∘ stripMap u.map) z) stdComplexLineReal) := by
  exact form.contDiffOn_extChartAt_comp_and_fderiv_stdComplexLineImag_sub hU
    ((u.smooth.mono (hUS.trans fun _ hz ↦ Ioo_subset_Icc_self hz)).of_le (by norm_num))
    hchart (fun z hz ↦ u.intrinsic_equation (hUS hz))

omit [FiniteDimensional ℝ E] in
/-- The perturbed native strip equation transports exactly through affine source
rescaling. The centre may approach either boundary; membership is pointwise. -/
theorem Strip.rescaled_intrinsic_equation (u : Strip D input output)
    {c w : ℝ × ℝ} {ε : ℝ} (hε : ε ≠ 0) (hw : c + ε • w ∈ openStrip) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (D.domainStructure (c + ε • w) (stripMap u.map (c + ε • w)))
      (form.perturbedMFDeriv (fun _ _ ↦ 0)
        (fun q x ↦ ε * D.hamiltonian ((c + ε • q).2, x))
        (fun q ↦ stripMap u.map (c + ε • q)) w).toLinearMap := by
  simpa only [mul_zero] using
    (form.isComplexLinearMap_perturbedMFDeriv_rescale_iff
      (Ks := fun _ _ ↦ 0) (Kt := fun z x ↦ D.hamiltonian (z.2, x)) hε).2
      (u.intrinsic_equation hw)

omit [FiniteDimensional ℝ E] in
/-- The rescaled native geometric density has the exact quadratic scaling law,
including the scaled Hamiltonian perturbation. -/
theorem Strip.rescaled_density (u : Strip D input output) (c w : ℝ × ℝ) (ε : ℝ) :
    form.floerEnergyDensity (fun _ _ ↦ 0)
      (fun q x ↦ ε * D.hamiltonian ((c + ε • q).2, x))
      (fun q ↦ stripMap u.map (c + ε • q)) w =
        ε ^ 2 * stripDensity D u.map (c + ε • w) := by
  simpa only [mul_zero, ← u.density_eq_intrinsic_floerEnergyDensity] using
    form.floerEnergyDensity_rescale (Ks := fun _ _ ↦ 0)
      (Kt := fun z x ↦ D.hamiltonian (z.2, x)) (u := stripMap u.map) (c := c) (ε := ε)
      (w := w)

omit [FiniteDimensional ℝ E] in
/-- The energy on a measurable rescaled window equals the energy on its actual
source footprint. This uses native density and does not assume energy convergence. -/
theorem Strip.rescaled_energy (u : Strip D input output) {c : ℝ × ℝ} {ε : ℝ}
    (hε : ε ≠ 0) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    (∫⁻ w in S, ENNReal.ofReal (form.floerEnergyDensity (fun _ _ ↦ 0)
      (fun q x ↦ ε * D.hamiltonian ((c + ε • q).2, x))
      (fun q ↦ stripMap u.map (c + ε • q)) w)) =
    ∫⁻ z in (fun w ↦ c + ε • w) '' S, ENNReal.ofReal (stripDensity D u.map z) := by
  simpa only [mul_zero, ← u.density_eq_intrinsic_floerEnergyDensity] using
    form.lintegral_floerEnergyDensity_rescale (Ks := fun _ _ ↦ 0)
      (Kt := fun z x ↦ D.hamiltonian (z.2, x)) (u := stripMap u.map) (c := c) hε hS

end JainFirst.Floer
