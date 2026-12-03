module

public import JainFirst.Native.BlockC2RelativeLinearity

/-!
# Finite sums of actual relative integration pairings

Finite additivity is derived from relativeArea_add on the same integral relative class.
Closedness and boundary vanishing are derived summand by summand.
-/

@[expose] public noncomputable section

open CategoryTheory Classical TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {E H F K L M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [TopologicalSpace L] [ChartedSpace H L] [T2Space L] [SigmaCompactSpace L]
  [TopologicalSpace M] [ChartedSpace K M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold I ∞ L] [IsManifold J ∞ M]

omit [FiniteDimensional ℝ F] [T2Space M] [SigmaCompactSpace M] in
/-- Closedness of a finite sum of the actual smooth summands. -/
theorem relativeArea_finset_sum_closed {A : Type*} (s : Finset A)
    (φ : A → SmoothForm J M ℝ 2) (hφ : ∀ a, mextDeriv (φ a).val = 0) :
    mextDeriv (∑ a ∈ s, φ a).val = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using
        (SmoothForm.isClosed_def (0 : SmoothForm J M ℝ 2)).mp SmoothForm.isClosed_zero
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (SmoothForm.isClosed_def _).mp
        (((SmoothForm.isClosed_def _).mpr (hφ a)).add
          ((SmoothForm.isClosed_def _).mpr ih))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [T2Space L] [SigmaCompactSpace L] [T2Space M] [SigmaCompactSpace M]
  [IsManifold I ∞ L] in
/-- Boundary vanishing of a finite sum of the actual smooth summands. -/
theorem relativeArea_finset_sum_vanish {A : Type*} (i : L → M) (s : Finset A)
    (φ : A → SmoothForm J M ℝ 2)
    (hvan : ∀ a, mpullback I J i (φ a).val = 0) :
    mpullback I J i (∑ a ∈ s, φ a).val = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      change mpullback I J i (0 : RoughForm J M ℝ 2) = 0
      exact mpullback_zero i
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, SmoothForm.add_toRoughForm, mpullback_add,
        hvan a, ih, add_zero]

/-- Zero-form integration follows from actual two-form additivity. -/
theorem relativeArea_zero_form {i : L → M} (hi : ContMDiff I J ∞ i)
    (he : Topology.IsEmbedding i)
    (B : ↥((TopPair.of (TopCat.ofHom ⟨i, hi.continuous⟩) he).singularHomology Zₘ 2)) :
    relativeArea hi he (0 : SmoothForm J M ℝ 2)
        (by change mextDeriv (0 : RoughForm J M ℝ 2) = 0; exact mextDeriv_zero)
        (by change mpullback I J i (0 : RoughForm J M ℝ 2) = 0; exact mpullback_zero i) B = 0 := by
  have hc : mextDeriv (0 : SmoothForm J M ℝ 2).val = 0 := by
    change mextDeriv (0 : RoughForm J M ℝ 2) = 0
    exact mextDeriv_zero
  have hv : mpullback I J i (0 : SmoothForm J M ℝ 2).val = 0 := by
    change mpullback I J i (0 : RoughForm J M ℝ 2) = 0
    exact mpullback_zero i
  have h : relativeArea hi he (0 : SmoothForm J M ℝ 2) hc hv B =
      relativeArea hi he (0 : SmoothForm J M ℝ 2) hc hv B +
        relativeArea hi he (0 : SmoothForm J M ℝ 2) hc hv B := by
    simpa only [zero_add] using
      relativeArea_add hi he (0 : SmoothForm J M ℝ 2) 0 hc hc hv hv B
  linarith

/-- Integration of a finite sum on the same actual integral relative class
is the sum of the actual integration pairings on that class. -/
theorem relativeArea_finset_sum {i : L → M} (hi : ContMDiff I J ∞ i)
    (he : Topology.IsEmbedding i) {A : Type*} (s : Finset A)
    (φ : A → SmoothForm J M ℝ 2) (hφ : ∀ a, mextDeriv (φ a).val = 0)
    (hvan : ∀ a, mpullback I J i (φ a).val = 0)
    (B : ↥((TopPair.of (TopCat.ofHom ⟨i, hi.continuous⟩) he).singularHomology Zₘ 2)) :
    relativeArea hi he (∑ a ∈ s, φ a)
        (relativeArea_finset_sum_closed s φ hφ)
        (relativeArea_finset_sum_vanish i s φ hvan) B =
      ∑ a ∈ s, relativeArea hi he (φ a) (hφ a) (hvan a) B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using relativeArea_zero_form hi he B
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [relativeArea_add hi he (φ a) (∑ b ∈ s, φ b) (hφ a)
        (relativeArea_finset_sum_closed s φ hφ) (hvan a)
        (relativeArea_finset_sum_vanish i s φ hvan), ih]

/-- Full finite-type version, for example one summand per graph edge. -/
theorem relativeArea_fintype_sum {i : L → M} (hi : ContMDiff I J ∞ i)
    (he : Topology.IsEmbedding i) {A : Type*} [Fintype A]
    (φ : A → SmoothForm J M ℝ 2) (hφ : ∀ a, mextDeriv (φ a).val = 0)
    (hvan : ∀ a, mpullback I J i (φ a).val = 0)
    (B : ↥((TopPair.of (TopCat.ofHom ⟨i, hi.continuous⟩) he).singularHomology Zₘ 2)) :
    relativeArea hi he (∑ a : A, φ a)
        (relativeArea_finset_sum_closed Finset.univ φ hφ)
        (relativeArea_finset_sum_vanish i Finset.univ φ hvan) B =
      ∑ a : A, relativeArea hi he (φ a) (hφ a) (hvan a) B :=
  relativeArea_finset_sum hi he Finset.univ φ hφ hvan B

end JainFirst.Native.Slice.Block
