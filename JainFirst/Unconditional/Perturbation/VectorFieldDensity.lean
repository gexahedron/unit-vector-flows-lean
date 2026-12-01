module

public import JainFirst.Unconditional.Perturbation.RelativeDensity
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Differential
public import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold
import all JainFirst.Floer.V5.Native.DenseCompactHamiltonianSeeds

/-!
# Density of Hamiltonian vector-field variations (node `hamiltonian-relative-extension`, HRE-3)

Source: Seidel, *Fukaya categories and Picard–Lefschetz theory*, §9k and Remark 9.9. The
universal linearized operator (9.26) contains the term `(δY)^{0,1}`, where `δY` is the Hamiltonian
vector field of the deformation `δK`; the regularity argument needs that, on a nonempty open set of
each fibre, these vector-field variations can be prescribed essentially arbitrarily. This is a
statement about the derivative of the deformation in the target, not only about its values.

For the selected family the deformations of arity `n` are the increments of `ℓ¹` parameters
supported on the arity-`n` coordinates; they keep the faces (`agreeBelow_add_of_arityOnly`,
`selectedGeometry_relativeExtension`). The (C¹) density of the seed fields
(`Polygon.selectedSeedField_dense`) is transported through the parameter action:

* `hamiltonianVectorField_blockSeedHamiltonian`: at every source point `z`, direction `v` and
  target point `x`, the Hamiltonian vector field of the own-arity action of a compactified seed is
  a continuous linear function of the seed in the (C¹) seed topology (`continuous_ownArityVectorField`);
* `selectedGeometry_relativeDensity_vectorFields`: for every smooth covector field `K` supported in
  the free region, the whole family of its Hamiltonian vector fields
  `(z, v, x) ↦ X_{K(z,·)(v)}(x)` over the surface lies in the closure, for convergence at every
  point simultaneously, of the vector-field variations of arity-`n` supported increments.
-/

public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology TauCeti.ComplexManifold TauCeti.ManifoldWeakWhitney

namespace JainFirst.Unconditional.Perturbation

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
open JainFirst.NativeInterface.V2.MarkedAffineSplice

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "F" => (ℂ →L[ℝ] ℝ)

section Transport

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

local notation "Iₛ" => (ModelWithCorners.prod 𝓘(ℝ,ℂ) I)

/-- The inclusion of the target fibre over a source point of the compactified plane. -/
def fibreInclusion (ζ : ℂ) : C^1⟮I, M; Iₛ, OnePoint ℂ × M⟯ :=
  ⟨fun y ↦ ((ζ : OnePoint ℂ), y), contMDiff_const.prodMk contMDiff_id⟩

/-- Evaluation of a real covector of `ℂ` at a vector. -/
def covectorEval (w : ℂ) : C^1⟮𝓘(ℝ,F), F; 𝓘(ℝ,ℝ), ℝ⟯ :=
  ⟨fun α ↦ α w, (ContinuousLinearMap.apply ℝ ℝ w).contDiff.contMDiff⟩

/-- The own-arity coefficient of a domain of arity `n ≥ 1`: free weight, selector and core bump. -/
@[expose] def ownArityCoefficient {n : ℕ} (d : PolygonDomain n) (h₁ : 1 ≤ n) (z : ℂ) : ℝ :=
  blockFreeWeight (finiteCoordinate d) (outputHalfPlaneCoordinate d z) *
    blockSeedSelector n (finiteCoordinate d) (ConsecutiveMarkBlock.entire h₁) *
    blockCoreBump (blockCoreDomainCoordinate d (ConsecutiveMarkBlock.entire h₁) z)

omit [FiniteDimensional ℝ E] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The own-arity seed action, applied to a source vector. -/
theorem blockSeedHamiltonian_apply_eq {n : ℕ} (d : PolygonDomain n) (h₁ : 1 ≤ n)
    (η : ℂ → M → F) (z : ℂ) (x : M) (v : ℂ) :
    blockSeedHamiltonian n η d z x v =
      ownArityCoefficient d h₁ z *
        η (blockCoreDomainCoordinate d (ConsecutiveMarkBlock.entire h₁) z) x
          (fderiv ℝ (blockCoreDomainCoordinate d (ConsecutiveMarkBlock.entire h₁)) z v) := by
  rw [blockSeedHamiltonian_at_seed_arity η d h₁]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, ownArityCoefficient]

/-- The reading of a (C¹) seed at a target point through the own-arity action: the Hamiltonian
vector field of `y ↦ c · f(ζ, y)(w)` at `x`. -/
@[expose] def ownArityVectorField (σ : SmoothTwoForm I M) {n : ℕ} (d : PolygonDomain n)
    (h₁ : 1 ≤ n) (z v : ℂ) (x : M) (f : C^1⟮Iₛ, OnePoint ℂ × M; 𝓘(ℝ,F), F⟯) : TangentSpace I x :=
  ownArityCoefficient d h₁ z • (σ.flat x).inverse
    (ContMDiffMap.mvfderivCLM (I := I) (n := 1) le_rfl x
      ((covectorEval (fderiv ℝ (blockCoreDomainCoordinate d (ConsecutiveMarkBlock.entire h₁)) z v)).comp
        (f.comp (fibreInclusion (I := I) (blockCoreDomainCoordinate d (ConsecutiveMarkBlock.entire h₁) z)))))

/-- **The vector-field reading is continuous in the (C¹) seed topology.** -/
theorem continuous_ownArityVectorField (σ : SmoothTwoForm I M) {n : ℕ} (d : PolygonDomain n)
    (h₁ : 1 ≤ n) (z v : ℂ) (x : M) :
    Continuous (ownArityVectorField σ d h₁ z v x) := by
  have : LocallyCompactSpace (ModelProd ℂ H) := ModelWithCorners.locallyCompactSpace Iₛ
  have h1 : Continuous (fun f : C^1⟮Iₛ, OnePoint ℂ × M; 𝓘(ℝ,F), F⟯ ↦
      f.comp (fibreInclusion (I := I) (blockCoreDomainCoordinate d (ConsecutiveMarkBlock.entire h₁) z))) :=
    ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp (continuous_id.prodMk continuous_const)
  have h2 : Continuous (fun h : C^1⟮I, M; 𝓘(ℝ,F), F⟯ ↦
      (covectorEval (fderiv ℝ (blockCoreDomainCoordinate d (ConsecutiveMarkBlock.entire h₁)) z v)).comp h) :=
    ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp (continuous_const.prodMk continuous_id)
  exact continuous_const.smul ((σ.flat x).inverse.continuous.comp
    ((ContMDiffMap.mvfderivCLM (I := I) (n := 1) le_rfl x).continuous.comp (h2.comp h1)))

omit [FiniteDimensional ℝ E] in
/-- **Transport through the own-arity action.** The Hamiltonian vector field, in the target, of the
own-arity action of a smooth compactified seed is its continuous vector-field reading. -/
theorem hamiltonianVectorField_blockSeedHamiltonian (σ : SmoothTwoForm I M) {n : ℕ}
    (d : PolygonDomain n) (h₁ : 1 ≤ n) (f : C^∞⟮Iₛ, OnePoint ℂ × M; 𝓘(ℝ,F), F⟯) (z v : ℂ) (x : M) :
    σ.hamiltonianVectorField
        (fun y ↦ blockSeedHamiltonian n (fun ζ y ↦ f ((ζ : OnePoint ℂ), y)) d z y v) x =
      ownArityVectorField σ d h₁ z v x (V5.Native.hamiltonianSeedToC1 f) := by
  have hfun : (fun y ↦ blockSeedHamiltonian n (fun ζ y ↦ f ((ζ : OnePoint ℂ), y)) d z y v) =
      ownArityCoefficient d h₁ z •
        ⇑((covectorEval (fderiv ℝ (blockCoreDomainCoordinate d (ConsecutiveMarkBlock.entire h₁)) z v)).comp
          ((V5.Native.hamiltonianSeedToC1 f).comp
            (fibreInclusion (I := I) (blockCoreDomainCoordinate d (ConsecutiveMarkBlock.entire h₁) z)))) := by
    funext y
    rw [Pi.smul_apply, blockSeedHamiltonian_apply_eq d h₁, smul_eq_mul]
    rfl
  rw [hfun, SmoothTwoForm.hamiltonianVectorField_const_smul, SmoothTwoForm.hamiltonianVectorField_def,
    ownArityVectorField, ContMDiffMap.mvfderivCLM_apply]

end Transport

section Selected

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Mₛ" => (Dart E → UnitSphere)
local notation "σₛ" => sphereProductForm (Dart E)

/-- **HRE-3(b), density of Hamiltonian vector-field variations (Seidel §9k, Remark 9.9).** On a
domain `d` of arity `n ≥ 2`, let `K` be a smooth covector field supported in the free region
`blockSeedFreeRegion d hn`. The family of its Hamiltonian vector fields in the target,
`(z, v, x) ↦ X_{K(z,·)(v)}(x)` for `z` in the surface, lies in the closure, for convergence at every
point simultaneously, of the vector-field variations `(z, v, x) ↦ X_{(K⋆(a+b) - K⋆ a)(z,·)(v)}(x)` of
the increments `b` supported on the arity-`n` coordinates (which keep the faces). -/
theorem selectedGeometry_relativeDensity_vectorFields (a : Λ) {n : ℕ} (hn : 2 ≤ n)
    (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n) (K : ℂ → Mₛ → F)
    (hK : ∀ v, ContMDiff (𝓘(ℝ,ℂ).prod (sphereProductModel (Dart E))) 𝓘(ℝ) ∞
      (fun p : ℂ × Mₛ ↦ K p.1 p.2 v))
    (hSupport : ∀ z ∉ blockSeedFreeRegion d hn, ∀ x, K z x = 0) :
    (fun p : {p : ℂ × ℂ × Mₛ // p.1 ∈ d.surface} ↦
        SmoothTwoForm.hamiltonianVectorField σₛ (fun y ↦ K p.1.1 y p.1.2.1) p.1.2.2) ∈
      closure {Y : (p : {p : ℂ × ℂ × Mₛ // p.1 ∈ d.surface}) →
          TangentSpace (sphereProductModel (Dart E)) p.1.2.2 |
        ∃ b : Λ, ArityOnly n b ∧ Y = fun p ↦ SmoothTwoForm.hamiltonianVectorField σₛ
          (fun y ↦ ((Polygon.selectedGeometry G φ (a + b)).polygonData n X d).hamiltonianForm
              p.1.1 y p.1.2.1 -
            ((Polygon.selectedGeometry G φ a).polygonData n X d).hamiltonianForm p.1.1 y p.1.2.1)
          p.1.2.2} := by
  have h₁ : 1 ≤ n := by omega
  obtain ⟨g, hg⟩ := exists_blockSeedHamiltonian_eq_compactified_covector d hn K hK hSupport
  let Φ (f : C^1⟮(𝓘(ℝ,ℂ)).prod (sphereProductModel (Dart E)), OnePoint ℂ × Mₛ; 𝓘(ℝ,F), F⟯)
      (p : {p : ℂ × ℂ × Mₛ // p.1 ∈ d.surface}) :
      TangentSpace (sphereProductModel (Dart E)) p.1.2.2 :=
    ownArityVectorField σₛ d h₁ p.1.1 p.1.2.1 p.1.2.2 f
  have hΦ : Continuous Φ := continuous_pi fun p ↦
    continuous_ownArityVectorField σₛ d h₁ p.1.1 p.1.2.1 p.1.2.2
  have hK' : (fun p : {p : ℂ × ℂ × Mₛ // p.1 ∈ d.surface} ↦
      SmoothTwoForm.hamiltonianVectorField σₛ (fun y ↦ K p.1.1 y p.1.2.1) p.1.2.2) =
      Φ (V5.Native.hamiltonianSeedToC1 g) := by
    funext p
    have hfun : (fun y ↦ K p.1.1 y p.1.2.1) =
        fun y ↦ blockSeedHamiltonian n (fun ζ y ↦ g ((ζ : OnePoint ℂ), y)) d p.1.1 y p.1.2.1 := by
      funext y
      rw [hg p.1.1 p.2 y]
    rw [hfun, hamiltonianVectorField_blockSeedHamiltonian σₛ d h₁ g]
  rw [hK']
  refine map_mem_closure hΦ (Polygon.selectedSeedField_dense E g) ?_
  rintro _ ⟨j, rfl⟩
  refine ⟨selectedDirection E n j, selectedDirection_arityOnly E n j, ?_⟩
  funext p
  have hfun : (fun y ↦ ((Polygon.selectedGeometry G φ (a + selectedDirection E n j)).polygonData n X
        d).hamiltonianForm p.1.1 y p.1.2.1 -
      ((Polygon.selectedGeometry G φ a).polygonData n X d).hamiltonianForm p.1.1 y p.1.2.1) =
      fun y ↦ blockSeedHamiltonian n (fun ζ y ↦ Polygon.selectedSeedField E j ((ζ : OnePoint ℂ), y))
        d p.1.1 y p.1.2.1 := by
    funext y
    rw [selectedGeometry_form_add_arityOnly G φ a hn (selectedDirection_arityOnly E n j) X d p.1.1 y,
      selectedSeed_selectedDirection, add_apply, add_sub_cancel_left]
  change Φ (V5.Native.hamiltonianSeedToC1 (Polygon.selectedSeedField E j)) p = _
  rw [hfun, hamiltonianVectorField_blockSeedHamiltonian σₛ d h₁]

end Selected

end JainFirst.Unconditional.Perturbation
