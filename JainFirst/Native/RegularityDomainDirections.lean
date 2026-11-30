module

public import JainFirst.Floer.V5.Native.RegularityHamiltonian
import all JainFirst.Floer.V5.Native.RegularityHamiltonian

/-!
# Interior Hamiltonian directions relative to the boundary of domain moduli

The parameter of a family of domains can be a finite-dimensional manifold with corners.
A Hamiltonian variation is localized jointly in that parameter, the source coordinate
and the target. It is identically zero as a target function outside the two chosen free
regions. Consequently the entire prescribed datum on a domain-moduli boundary face, and
on boundary collars or strip-like ends of the source, is preserved.

This proves local smooth relative directions; it does not construct the compactified
domain spaces, a Seidel-consistent base family or its common separable Banach completion.
Those are the existing simultaneous-data obligation. There is no Morse or pearl input.
Only local nondegeneracy is used, so the statements apply to general compact monotone
targets and in particular to the intended compact symplectic products of two-spheres.
-/

public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Native.Regularity

open JainFirst.Floer
open JainFirst.Floer.V5.Native

set_option backward.isDefEq.respectTransparency false

variable {B H M : Type} {A G R : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace H] {I : ModelWithCorners ℝ B H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace G] {J : ModelWithCorners ℝ A G}
  [TopologicalSpace R] [ChartedSpace G R] [IsManifold J ∞ R] [T2Space R]
  {σ : SmoothTwoForm I M}

/-- Local Hamiltonian directions extend smoothly over domain parameters and vanish
identically on every frozen parameter fibre or source fibre. The support can avoid
the domain-moduli boundary, the source boundary and all strip-like ends simultaneously. -/
theorem exists_domain_supported_hamiltonian
    (hσ : σ.IsNondegenerate) (r : R) (z : ℂ) (p : M) (v : TangentSpace I p)
    {domainFree : Set R} (hD : IsOpen domainFree) (hr : r ∈ domainFree)
    {sourceFree : Set ℂ} (hS : IsOpen sourceFree) (hz : z ∈ sourceFree) :
    ∃ K : R × ℂ → M → ℝ,
      ContMDiff ((J.prod 𝓘(ℝ, ℂ)).prod I) 𝓘(ℝ) ∞ (uncurry K) ∧
      HasCompactSupport (uncurry K) ∧
      tsupport (uncurry K) ⊆ (domainFree ×ˢ sourceFree) ×ˢ univ ∧
      K (r, z) p = 0 ∧ σ.hamiltonianVectorField (K (r, z)) p = v ∧
      (∀ s ∉ domainFree, ∀ w, K (s, w) = fun _ ↦ 0) ∧
      ∀ w ∉ sourceFree, ∀ s, K (s, w) = fun _ ↦ 0 := by
  obtain ⟨K, hK, hc, hs, hzero, hv⟩ :=
    SmoothTwoForm.exists_contMDiff_hamiltonianVectorField_eq
      (J := J.prod 𝓘(ℝ, ℂ)) (r, z) p (hσ.isInvertible_flat _) v
      (((hD.prod hS).prod isOpen_univ).mem_nhds ⟨⟨hr, hz⟩, mem_univ _⟩)
  refine ⟨K, hK, hc, hs, hzero, hv, ?_, ?_⟩
  · intro s hsd w
    funext q
    apply image_eq_zero_of_notMem_tsupport (f := uncurry K) (x := ((s, w), q))
    intro h
    exact hsd (hs h).1.1
  · intro w hws s
    funext q
    apply image_eq_zero_of_notMem_tsupport (f := uncurry K) (x := ((s, w), q))
    intro h
    exact hws (hs h).1.2

omit [FiniteDimensional ℝ B] [IsManifold I ∞ M] [FiniteDimensional ℝ A]
  [IsManifold J ∞ R] [T2Space R] in
/-- Joint smoothness over domain moduli gives exactly the smooth source/target
Hamiltonian required by the actual polygon variation on each domain. -/
theorem domain_hamiltonian_slice_smooth (K : R × ℂ → M → ℝ)
    (hK : ContMDiff ((J.prod 𝓘(ℝ, ℂ)).prod I) 𝓘(ℝ) ∞ (uncurry K)) (r : R) :
    ContMDiff (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (uncurry fun z p ↦ K (r, z) p) :=
  hK.comp ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)

omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ A] [IsManifold J ∞ R] [T2Space R] in
/-- A relative domain direction preserves the prescribed coefficients and J on every
frozen domain-moduli fibre. Thus any matching equalities there remain equalities after
the variation. Smoothness is proved by the preceding slice theorem. -/
theorem domain_variation_frozen {n : ℕ} (d : R → PolygonDomain n)
    (Q : ∀ r, PolygonData (d r) σ) (K : R × ℂ → M → ℝ)
    (hK : ContMDiff ((J.prod 𝓘(ℝ, ℂ)).prod I) 𝓘(ℝ) ∞ (uncurry K))
    {domainFree : Set R}
    (hfrozen : ∀ r ∉ domainFree, ∀ z, K (r, z) = fun _ ↦ 0)
    (a : ℝ) {r : R} (hr : r ∉ domainFree) (z : ℂ) :
    let hslice := domain_hamiltonian_slice_smooth K hK r
    (imaginaryVariation (Q r) (fun w p ↦ K (r, w) p) hslice a).hamiltonianReal z =
        (Q r).hamiltonianReal z ∧
      (imaginaryVariation (Q r) (fun w p ↦ K (r, w) p) hslice a).hamiltonianImag z =
        (Q r).hamiltonianImag z ∧
      (imaginaryVariation (Q r) (fun w p ↦ K (r, w) p) hslice a).complexStructure z =
        (Q r).complexStructure z := by
  refine ⟨rfl, ?_, rfl⟩
  funext p
  simp only [imaginaryVariation, Pi.add_apply, Pi.smul_apply,
    hfrozen r hr z, smul_zero, add_zero]

end JainFirst.Native.Regularity
