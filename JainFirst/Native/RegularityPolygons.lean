module

public import JainFirst.Native.RegularityAllIndices
public import JainFirst.Floer.V5.Native.RegularityUniversal

/-!
# Simultaneous polygon regularity in all indices from interior K variations

The exact conditional theorem is `polygons_allIndices`: a countable family of completed
polygon equations is simultaneously regular on a dense comeagre set and every
negative-index fibre is empty. No index cutoff, simplicity or nonconstancy assumption
is used. The domains, target trivializations, exponents and smoothness orders may vary.

The proof reuses the interior Hamiltonian detection, adjoint regularity and unique
continuation theorem `surjective_polygonUniversal_of_interiorHamiltonians`. Only the
displayed realization of interior tests and Hamiltonian directions is required, rather
than an assumed universal-surjectivity theorem. The Hamiltonian directions can be
supported in any nonempty free open region, away from the boundary and strip-like ends.

This is model independent: no Morse or pearl data occur. Local coordinate arguments
are free of compactness and monotonicity assumptions and hence apply to the intended
compact symplectic sphere products and to general compact monotone targets. Constructing
the coherent perturbation space and the nonlinear weighted polygon atlas remains open.
The Fredholm/index input is explicitly `hFred` and `hindex`; the available capping bridge
is exactly `JainFirst.PolygonFredholm.CappingData.isFredholm_index`. This file does not
assert that the missing geometric hypotheses of that bridge have been constructed.

In particular, density must be established inside the Seidel-consistent parameter space:
`happrox` must hold for that same `P`. An unconstrained Hamiltonian direction does not
by itself establish that hypothesis.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal

namespace JainFirst.Native.Regularity

variable {ι : Type*} [Countable ι] {E B : ι → Type*} {P : Type*}
  [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
  [∀ j, CompleteSpace (E j)] [∀ j, SecondCountableTopology (E j)]
  [∀ j, NormedAddCommGroup (B j)] [∀ j, NormedSpace ℝ (B j)]
  [∀ j, FiniteDimensional ℝ (B j)]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [SecondCountableTopology P]
  {Ω : ι → Opens ℂ} {p q : ι → ℝ≥0∞}
  [∀ j, Fact (1 ≤ p j)] [∀ j, Fact (1 ≤ q j)]
  [∀ j, (q j).HolderConjugate (p j)]

/-- Interior Hamiltonian variations regularize every member of a countable family of
completed polygon chart equations in every integer dimension, with negative fibres
empty. This is conditional on the explicitly displayed chart, Fredholm, index, interior
test and coherent-parameter realization inputs. The full universal derivative is proved
onto, including at constant maps; it is not a premise. -/
theorem polygons_allIndices
    (f : ∀ j, E j × P → Lp (B j) (p j) ((volume : Measure ℂ).restrict (Ω j)))
    (Q : ∀ j, Set (E j × P)) (dimension : ι → ℤ) (order : ι → ℕ∞ω)
    (J T : ∀ j, E j × P → ℂ → B j →L[ℝ] B j)
    (u : ∀ j, E j × P → ℂ → B j) (σ : ∀ j, SymplecticForm (B j))
    (free : ι → Set ℂ)
    (hΩ : ∀ j, IsPreconnected (Ω j : Set ℂ))
    (hp : ∀ j, 1 < p j) (hpt : ∀ j, p j ≠ (∞ : ℝ≥0∞))
    (hq : ∀ j, 1 < q j) (hqt : ∀ j, q j ≠ (∞ : ℝ≥0∞))
    (hfree : ∀ j, IsOpen (free j)) (hne : ∀ j, (free j).Nonempty)
    (hsub : ∀ j, free j ⊆ Ω j)
    (hcont : ∀ j z, z ∈ Q j → f j z = 0 → ContDiffAt ℝ (order j) (f j) z)
    (hFred : ∀ j z, z ∈ Q j → f j z = 0 →
      ((fderiv ℝ (f j) z).comp (ContinuousLinearMap.inl ℝ (E j) P)).IsFredholm)
    (hindex : ∀ j z, z ∈ Q j → f j z = 0 →
      ((fderiv ℝ (f j) z).comp (ContinuousLinearMap.inl ℝ (E j) P)).index = dimension j)
    (horder : ∀ j, ((dimension j).toNat + 1 : ℕ) ≤ order j)
    (hJ : ∀ j z, z ∈ Q j → f j z = 0 → ContDiffOn ℝ 3 (J j z) (Ω j))
    (hT : ∀ j z, z ∈ Q j → f j z = 0 → ContDiffOn ℝ 2 (T j z) (Ω j))
    (hJ2 : ∀ j z, z ∈ Q j → f j z = 0 → ∀ w ∈ Ω j, J j z w * J j z w = -1)
    (hu : ∀ j z, z ∈ Q j → f j z = 0 → ContinuousOn (u j z) (Ω j))
    (htest : ∀ j z, z ∈ Q j → f j z = 0 → ∀ ψ : 𝓓(Ω j, B j), ∃ x : E j,
      (fderiv ℝ (f j) z) (x, 0) =ᵐ[volume.restrict (Ω j)] fun w ↦
        fderiv ℝ (ψ : ℂ → B j) w 1 + J j z w (fderiv ℝ (ψ : ℂ → B j) w I) +
          T j z w (ψ w))
    (happrox : ∀ j z, z ∈ Q j → f j z = 0 → ∀ δK : ℂ → B j → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) (uncurry δK) → HasCompactSupport (uncurry δK) →
      tsupport (uncurry δK) ⊆ free j ×ˢ univ →
      ∃ y : Lp (B j) (p j) ((volume : Measure ℂ).restrict (Ω j)),
        y =ᵐ[volume.restrict (Ω j)] (fun w ↦ -(σ j).hamiltonianVectorField
          (δK w) (u j z w)) ∧
        y ∈ closure
          (range ((fderiv ℝ (f j) z).comp (ContinuousLinearMap.inr ℝ (E j) P)))) :
    (∀ᶠ a in residual P, (∀ j, IsRegularParameterOn (f j) (Q j) 0 a) ∧
      ∀ j, dimension j < 0 →
        IsEmpty {x : E j // (x, a) ∈ Q j ∧ f j (x, a) = 0}) ∧
    Dense {a : P | (∀ j, IsRegularParameterOn (f j) (Q j) 0 a) ∧
      ∀ j, dimension j < 0 →
        IsEmpty {x : E j // (x, a) ∈ Q j ∧ f j (x, a) = 0}} := by
  apply allIndices_of_universal f Q (fun _ ↦ 0) dimension order hcont hFred hindex _ horder
  intro j z hz hc
  have hs := JainFirst.Floer.V5.Native.surjective_polygonUniversal_of_interiorHamiltonians
    ((fderiv ℝ (f j) z).comp (ContinuousLinearMap.inl ℝ (E j) P))
    ((fderiv ℝ (f j) z).comp (ContinuousLinearMap.inr ℝ (E j) P))
    (hFred j z hz hc) (hΩ j) (hJ j z hz hc) (hT j z hz hc)
    (hJ2 j z hz hc) (hp j) (hpt j) (hq j) (hqt j) (htest j z hz hc)
    (σ j) (hu j z hz hc) (hfree j) (hne j) (hsub j)
    (fun w hw ↦ ((hfree j).prod isOpen_univ).mem_nhds ⟨hw, mem_univ _⟩)
    (prod_mono (hsub j) Subset.rfl) (happrox j z hz hc)
  rwa [ContinuousLinearMap.coprod_comp_inl_inr] at hs

end JainFirst.Native.Regularity
