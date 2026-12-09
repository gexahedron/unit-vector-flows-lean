module

public import JainFirst.StripUniversalRegularity

/-!
# Simultaneous regularity in every integer index

The analytic target is a comeagre set of interior perturbations regular for every member of
a countable family of strip and polygon problems, with every negative-dimensional fibre
empty. The perturbation family must already satisfy the boundary, end and domain-moduli
compatibilities. Sard--Smale does not construct that family.

This file proves the countable Banach-chart part of that target. State and equation spaces
can depend on the problem. The integer `dimension j` has no lower or upper bound. The
smoothness order can depend on `j`, so this result does not impose a common finite
smoothness bound on an unbounded collection of indices. The Fredholm hypothesis is the
state derivative hypothesis, including domain parameters and any chosen orbit slice.

All geometric applications must supply the displayed nonlinear equations, their Fredholm
and index identifications, and universal surjectivity (or the displayed annihilator test).
No assertion about existence of a geometric atlas or a coherent parameter space is made.
These are the existing native analytic-realization and simultaneous-data obligations.
-/

public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff

namespace JainFirst.Native.Regularity

section Negative

variable {E P F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A regular parameter has no solution with negative state index. This concerns the
actual state derivative; subtracting an orbit dimension requires an actual slice first. -/
theorem negative_fibre_empty {f : E × P → F} {U : Set (E × P)} {c : F} {a : P}
    (ha : IsRegularParameterOn f U c a) {d : ℤ} (hd : d < 0)
    (hindex : ∀ x, (x, a) ∈ U → f (x, a) = c →
      ((fderiv ℝ f (x, a)).comp (ContinuousLinearMap.inl ℝ E P)).index = d) :
    IsEmpty {x : E // (x, a) ∈ U ∧ f (x, a) = c} := by
  refine ⟨fun x ↦ ?_⟩
  have hs := isRegularParameterOn_iff.1 ha x.1 x.2.1 x.2.2
  have hi := hindex x.1 x.2.1 x.2.2
  rw [ContinuousLinearMap.index_of_surjective _ hs] at hi
  exact (not_lt_of_ge (hi ▸ Int.natCast_nonneg _)) hd

end Negative

section Countable

variable {ι : Type*} [Countable ι] {E F : ι → Type*} {P : Type*}
  [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
  [∀ j, CompleteSpace (E j)] [∀ j, SecondCountableTopology (E j)]
  [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]
  [∀ j, CompleteSpace (F j)]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [SecondCountableTopology P]

/-- The exact all-index Banach-chart statement: regularity for a countable family and
emptiness of every negative-index fibre hold on one dense comeagre set. All displayed
smoothness, state Fredholm, index and universal-derivative hypotheses are required.
There is no restriction to virtual dimensions `-1`, `0` or `1`. -/
theorem allIndices_of_universal
    (f : ∀ j, E j × P → F j) (U : ∀ j, Set (E j × P)) (c : ∀ j, F j)
    (dimension : ι → ℤ) (order : ι → ℕ∞ω)
    (hcont : ∀ j z, z ∈ U j → f j z = c j → ContDiffAt ℝ (order j) (f j) z)
    (hFred : ∀ j z, z ∈ U j → f j z = c j →
      ((fderiv ℝ (f j) z).comp (ContinuousLinearMap.inl ℝ (E j) P)).IsFredholm)
    (hindex : ∀ j z, z ∈ U j → f j z = c j →
      ((fderiv ℝ (f j) z).comp (ContinuousLinearMap.inl ℝ (E j) P)).index = dimension j)
    (htotal : ∀ j z, z ∈ U j → f j z = c j → Surjective (fderiv ℝ (f j) z))
    (horder : ∀ j, ((dimension j).toNat + 1 : ℕ) ≤ order j) :
    (∀ᶠ a in residual P,
      (∀ j, IsRegularParameterOn (f j) (U j) (c j) a) ∧
      ∀ j, dimension j < 0 →
        IsEmpty {x : E j // (x, a) ∈ U j ∧ f j (x, a) = c j}) ∧
    Dense {a : P | (∀ j, IsRegularParameterOn (f j) (U j) (c j) a) ∧
      ∀ j, dimension j < 0 →
        IsEmpty {x : E j // (x, a) ∈ U j ∧ f j (x, a) = c j}} := by
  have hregular := JainFirst.dense_residual_forall fun j ↦
    JainFirst.residual_isRegularParameterOn_of_fredholm (hcont j) (hFred j)
      (htotal j) (fun z hz hc ↦ by rw [hindex j z hz hc]; exact horder j)
  have hall : ∀ᶠ a in residual P,
      (∀ j, IsRegularParameterOn (f j) (U j) (c j) a) ∧
      ∀ j, dimension j < 0 →
        IsEmpty {x : E j // (x, a) ∈ U j ∧ f j (x, a) = c j} := by
    filter_upwards [hregular.1] with a ha
    exact ⟨ha, fun j hj ↦ negative_fibre_empty (ha j) hj
      (fun x hx hc ↦ hindex j (x, a) hx hc)⟩
  exact ⟨hall, dense_of_mem_residual hall⟩

/-- Universal surjectivity in the all-index theorem follows from the continuous
annihilator criterion. Only the state operator is Fredholm; the full universal operator
need not be Fredholm when the parameter space is infinite-dimensional. -/
theorem allIndices_of_annihilators
    (f : ∀ j, E j × P → F j) (U : ∀ j, Set (E j × P)) (c : ∀ j, F j)
    (dimension : ι → ℤ) (order : ι → ℕ∞ω)
    (hcont : ∀ j z, z ∈ U j → f j z = c j → ContDiffAt ℝ (order j) (f j) z)
    (hFred : ∀ j z, z ∈ U j → f j z = c j →
      ((fderiv ℝ (f j) z).comp (ContinuousLinearMap.inl ℝ (E j) P)).IsFredholm)
    (hindex : ∀ j z, z ∈ U j → f j z = c j →
      ((fderiv ℝ (f j) z).comp (ContinuousLinearMap.inl ℝ (E j) P)).index = dimension j)
    (hann : ∀ j z, z ∈ U j → f j z = c j → ∀ ℓ : F j →L[ℝ] ℝ,
      (∀ x, ℓ ((fderiv ℝ (f j) z) (x, 0)) = 0) →
      (∀ a, ℓ ((fderiv ℝ (f j) z) (0, a)) = 0) → ℓ = 0)
    (horder : ∀ j, ((dimension j).toNat + 1 : ℕ) ≤ order j) :
    (∀ᶠ a in residual P,
      (∀ j, IsRegularParameterOn (f j) (U j) (c j) a) ∧
      ∀ j, dimension j < 0 →
        IsEmpty {x : E j // (x, a) ∈ U j ∧ f j (x, a) = c j}) ∧
    Dense {a : P | (∀ j, IsRegularParameterOn (f j) (U j) (c j) a) ∧
      ∀ j, dimension j < 0 →
        IsEmpty {x : E j // (x, a) ∈ U j ∧ f j (x, a) = c j}} := by
  apply allIndices_of_universal f U c dimension order hcont hFred hindex _ horder
  intro j z hz hc
  have hs := JainFirst.UREG.surjective_coprod_of_annihilator
    (B := (fderiv ℝ (f j) z).comp (ContinuousLinearMap.inr ℝ (E j) P))
    (hFred j z hz hc) (hann j z hz hc)
  rwa [ContinuousLinearMap.coprod_comp_inl_inr] at hs

end Countable

section Coverage

variable {ι : Type*} {E F : ι → Type*} {P : Type*}
  [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
  [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Surjectivity transfers from covering chart equations to the operator of each actual
solution. The displayed comparison includes both the source lift and target equivalence;
one cannot replace chart coverage by a statement only about selected rigid solutions. -/
theorem surjective_of_chart_coverage
    (f : ∀ j, E j × P → F j) (U : ∀ j, Set (E j × P)) (c : ∀ j, F j) (a : P)
    (ha : ∀ j, IsRegularParameterOn (f j) (U j) (c j) a)
    {Solution : Type*} {S T : Solution → Type*}
    [∀ u, NormedAddCommGroup (S u)] [∀ u, NormedSpace ℝ (S u)]
    [∀ u, NormedAddCommGroup (T u)] [∀ u, NormedSpace ℝ (T u)]
    (D : ∀ u, S u →L[ℝ] T u)
    (hcover : ∀ u, ∃ (j : ι) (x : E j), (x, a) ∈ U j ∧ f j (x, a) = c j ∧
      ∃ (lift : E j →L[ℝ] S u) (target : T u ≃L[ℝ] F j),
        (fderiv ℝ (f j) (x, a)).comp (ContinuousLinearMap.inl ℝ (E j) P) =
          target.toContinuousLinearMap.comp ((D u).comp lift)) :
    ∀ u, Surjective (D u) := by
  intro u y
  obtain ⟨j, x, hx, hc, lift, target, hD⟩ := hcover u
  obtain ⟨v, hv⟩ := isRegularParameterOn_iff.1 (ha j) x hx hc (target y)
  rw [hD] at hv
  exact ⟨lift v, target.injective hv⟩

end Coverage

/-- Covering all actual solutions by empty chart fibres proves actual emptiness, with
no choice of an index cutoff or of preferred representatives. -/
theorem empty_of_chart_coverage {ι : Type*} {E F : ι → Type*} {P : Type*}
    (f : ∀ j, E j × P → F j) (U : ∀ j, Set (E j × P)) (c : ∀ j, F j) (a : P)
    (dimension : ι → ℤ)
    (hempty : ∀ j, dimension j < 0 →
      IsEmpty {x : E j // (x, a) ∈ U j ∧ f j (x, a) = c j})
    {Solution : Type*}
    (hcover : ∀ _u : Solution, ∃ (j : ι) (x : E j), dimension j < 0 ∧
      (x, a) ∈ U j ∧ f j (x, a) = c j) : IsEmpty Solution := by
  refine ⟨fun u ↦ ?_⟩
  obtain ⟨j, x, hj, hx, hc⟩ := hcover u
  exact (hempty j hj).false ⟨x, hx, hc⟩

end JainFirst.Native.Regularity
