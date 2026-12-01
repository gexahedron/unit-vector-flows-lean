module

public import JainFirst.Floer.Polygon
public import TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold
import TauCeti.Geometry.Symplectic.JHolomorphic.Line

/-!
# Small energy, clause N1: normalization of the native energy density

The native polygon equation of `JainFirst.Floer.PolygonData` is written on the disc coordinate
`z ∈ ℂ` with a Hamiltonian one-form `Kr ds + Ki dt` and a domain-dependent structure `J z`:
the perturbed derivative `D_v = du(v) - (re v) X_{Kr z} - (im v) X_{Ki z}` satisfies
`D_I = J z (D_1)`, and the energy density is `ω(D_1, D_I)`
(`Floer.PolygonData.derivative`, `Floer.PolygonData.energyDensity`).

For raw data (not necessarily bundled as `PolygonData`, as needed for reparametrized and
rescaled data in the compactness argument) these are `perturbedDerivative` and
`perturbedDensity`; on polygon data they agree by definition
(`polygonData_derivative_eq`, `polygonData_energyDensity_eq`).

Read in the real coordinates `Complex.equivRealProdCLM`, they are TauCeti's intrinsic perturbed
derivative `SmoothTwoForm.perturbedMFDeriv` and Floer energy density
`SmoothTwoForm.floerEnergyDensity` of McDuff–Salamon §8.1
(`perturbedMFDeriv_toReal`, `perturbedDensity_eq_floerEnergyDensity`), and the native equation
is the complex linearity of the perturbed derivative (`perturbedDerivative_I_eq_iff`).
-/

@[expose] public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (form : SmoothTwoForm I M)

/-- The native perturbed derivative `du(v) - (re v) X_{Kr z} - (im v) X_{Ki z}` for raw data. -/
def perturbedDerivative (Kr Ki : ℂ → M → ℝ) (u : ℂ → M) (z v : ℂ) : TangentSpace I (u z) :=
  mfderiv 𝓘(ℝ, ℂ) I u z v -
    v.re • form.hamiltonianVectorField (Kr z) (u z) -
    v.im • form.hamiltonianVectorField (Ki z) (u z)

/-- The native energy density `ω(D_1, D_I)` for raw data. -/
def perturbedDensity (Kr Ki : ℂ → M → ℝ) (u : ℂ → M) (z : ℂ) : ℝ :=
  form.eval₂ (u z) (perturbedDerivative form Kr Ki u z 1)
    (perturbedDerivative form Kr Ki u z Complex.I)

/-- The native perturbed equation `D_I = J z (D_1)` at `z`. -/
def SolvesAt (Kr Ki : ℂ → M → ℝ) (J : ℂ → SmoothAlmostComplexStructure I M) (u : ℂ → M)
    (z : ℂ) : Prop :=
  perturbedDerivative form Kr Ki u z Complex.I =
    J z (u z) (perturbedDerivative form Kr Ki u z 1)

variable {form}

theorem polygonData_derivative_eq {n : ℕ} {d : Floer.PolygonDomain n}
    (P : Floer.PolygonData d form) (u : ℂ → M) (z v : ℂ) :
    P.derivative u z v = perturbedDerivative form P.hamiltonianReal P.hamiltonianImag u z v :=
  rfl

theorem polygonData_energyDensity_eq {n : ℕ} {d : Floer.PolygonDomain n}
    (P : Floer.PolygonData d form) (u : ℂ → M) (z : ℂ) :
    P.energyDensity u z = perturbedDensity form P.hamiltonianReal P.hamiltonianImag u z :=
  rfl

/-- The native polygon equation is `SolvesAt` for the data of the polygon. -/
theorem polygon_solvesAt {n : ℕ} {d : Floer.PolygonDomain n} {P : Floer.PolygonData d form}
    {L : Fin (n + 1) → Set M} {chord : Fin (n + 1) → C(Floer.ChordInterval, M)}
    (u : Floer.Polygon P L chord) {z : ℂ} (hz : z ∈ Floer.openDisc) :
    SolvesAt form P.hamiltonianReal P.hamiltonianImag P.complexStructure u.toFun z :=
  u.equation z hz

/-! ### Real coordinates -/

/-- A function of the disc coordinate read in the real coordinates `equivRealProdCLM`. -/
def toReal {α : Type*} (f : ℂ → α) : ℝ × ℝ → α := fun z ↦ f (equivRealProdCLM.symm z)

/-- The domain-dependent structure read in real coordinates, as TauCeti's unbundled family. -/
def toRealStructure (J : ℂ → SmoothAlmostComplexStructure I M) :
    ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x) :=
  fun z x ↦ (J (equivRealProdCLM.symm z)).almostComplexStructureAt x

@[simp] theorem toReal_apply {α : Type*} (f : ℂ → α) (z : ℂ) :
    toReal f (equivRealProdCLM z) = f z := by
  simp only [toReal]
  rw [ContinuousLinearEquiv.symm_apply_apply]

omit [IsManifold I ∞ M] in
theorem mfderiv_toReal_apply {u : ℂ → M} {z : ℝ × ℝ}
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) I u (equivRealProdCLM.symm z)) (w : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (toReal u) z w =
      mfderiv 𝓘(ℝ, ℂ) I u (equivRealProdCLM.symm z) (equivRealProdCLM.symm w) := by
  have hs : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (equivRealProdCLM.symm : ℝ × ℝ → ℂ) z :=
    mdifferentiableAt_iff_differentiableAt.2 equivRealProdCLM.symm.differentiableAt
  have hcomp : toReal u = u ∘ (equivRealProdCLM.symm : ℝ × ℝ → ℂ) := rfl
  rw [hcomp, mfderiv_comp z hu hs, mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
  rfl

variable (Kr Ki : ℂ → M → ℝ)

/-- The native perturbed derivative in real coordinates is TauCeti's `perturbedMFDeriv`. -/
theorem perturbedMFDeriv_toReal {u : ℂ → M} {z : ℝ × ℝ}
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) I u (equivRealProdCLM.symm z)) (w : ℝ × ℝ) :
    form.perturbedMFDeriv (toReal Kr) (toReal Ki) (toReal u) z w =
      perturbedDerivative form Kr Ki u (equivRealProdCLM.symm z) (equivRealProdCLM.symm w) := by
  rw [SmoothTwoForm.perturbedMFDeriv_apply, mfderiv_toReal_apply hu]
  rfl

theorem perturbedMFDeriv_toReal_real {u : ℂ → M} {z : ℝ × ℝ}
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) I u (equivRealProdCLM.symm z)) :
    form.perturbedMFDeriv (toReal Kr) (toReal Ki) (toReal u) z stdComplexLineReal =
      perturbedDerivative form Kr Ki u (equivRealProdCLM.symm z) 1 := by
  rw [perturbedMFDeriv_toReal Kr Ki hu, equivRealProdCLM_symm_stdComplexLineReal]

theorem perturbedMFDeriv_toReal_imag {u : ℂ → M} {z : ℝ × ℝ}
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) I u (equivRealProdCLM.symm z)) :
    form.perturbedMFDeriv (toReal Kr) (toReal Ki) (toReal u) z stdComplexLineImag =
      perturbedDerivative form Kr Ki u (equivRealProdCLM.symm z) Complex.I := by
  rw [perturbedMFDeriv_toReal Kr Ki hu, equivRealProdCLM_symm_stdComplexLineImag]

/-- **Energy normalization.** The native energy density is TauCeti's Floer energy density of the
map and data read in real coordinates. -/
theorem floerEnergyDensity_toReal {u : ℂ → M} {z : ℝ × ℝ}
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) I u (equivRealProdCLM.symm z)) :
    form.floerEnergyDensity (toReal Kr) (toReal Ki) (toReal u) z =
      perturbedDensity form Kr Ki u (equivRealProdCLM.symm z) := by
  rw [SmoothTwoForm.floerEnergyDensity_def, perturbedMFDeriv_toReal_real Kr Ki hu,
    perturbedMFDeriv_toReal_imag Kr Ki hu]
  rfl

/-- **The native equation is TauCeti's Floer equation** in real coordinates. -/
theorem isComplexLinearMap_toReal_iff (J : ℂ → SmoothAlmostComplexStructure I M) {u : ℂ → M}
    {z : ℝ × ℝ} (hu : MDifferentiableAt 𝓘(ℝ, ℂ) I u (equivRealProdCLM.symm z)) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (toRealStructure J z (toReal u z))
        (form.perturbedMFDeriv (toReal Kr) (toReal Ki) (toReal u) z).toLinearMap ↔
      SolvesAt form Kr Ki J u (equivRealProdCLM.symm z) := by
  rw [isComplexLinearMap_stdComplexLine_iff]
  unfold toRealStructure
  rw [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
  simp only [ContinuousLinearMap.coe_coe]
  rw [perturbedMFDeriv_toReal_real Kr Ki hu, perturbedMFDeriv_toReal_imag Kr Ki hu]
  rfl

theorem perturbedDensity_eq_floerEnergyDensity {u : ℂ → M} {z : ℂ}
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) I u z) :
    perturbedDensity form Kr Ki u z =
      form.floerEnergyDensity (toReal Kr) (toReal Ki) (toReal u) (equivRealProdCLM z) := by
  rw [floerEnergyDensity_toReal Kr Ki (by rwa [ContinuousLinearEquiv.symm_apply_apply]),
    ContinuousLinearEquiv.symm_apply_apply]

end JainFirst.Unconditional.Extraction.SmallEnergy
