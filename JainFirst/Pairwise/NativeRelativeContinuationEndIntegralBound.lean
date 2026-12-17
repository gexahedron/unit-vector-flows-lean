module

public import JainFirst.Floer.ContinuationEnds
public import JainFirst.Floer.SphereProduct
import Mathlib.Tactic.Linarith

/-!
# Uniform bounds for the original continuation end integrals

The endpoint Hamiltonians and their order remain unchanged. Compactness of
the target gives one bound before either full chord path is chosen. These
estimates concern only the endpoint correction; they assume no continuation
energy bound, area formula, class identification, or regularity.
-/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff Interval Manifold

namespace JainFirst.Pairwise.NativeRelativeContinuationCurvature

open JainFirst.Floer

set_option autoImplicit false

/-- One compact-target bound applies to the actual Hamiltonian integral
along every continuous full endpoint path. -/
theorem exists_uniform_endIntegral_bound {M : Type} [TopologicalSpace M]
    [CompactSpace M] (K : ℝ → M → ℝ) (hK : Continuous (uncurry K)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : C(ChordInterval, M),
      |continuationEndIntegral K x| ≤ B := by
  have hcompact : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn hK.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x ↦ ?_⟩
  have hbound : ∀ t ∈ Ι (0 : ℝ) 1, ‖K t (x (chordParameter t))‖ ≤ max B 0 := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    exact (hB (t, x (chordParameter t)) ⟨⟨ht.1.le, ht.2⟩, mem_univ _⟩).trans
      (le_max_left _ _)
  simpa only [continuationEndIntegral, Real.norm_eq_abs, sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbound

/-- The native positive-end integral minus the native negative-end integral
has one bound for all full paths, in the order used by the energy identity. -/
theorem exists_uniform_ordered_endIntegral_bound {M : Type} [TopologicalSpace M]
    [CompactSpace M] (Kminus Kplus : ℝ → M → ℝ)
    (hminus : Continuous (uncurry Kminus)) (hplus : Continuous (uncurry Kplus)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ input output : C(ChordInterval, M),
      continuationEndIntegral Kplus input - continuationEndIntegral Kminus output ≤ B := by
  obtain ⟨Bm, hBm, hm⟩ := exists_uniform_endIntegral_bound Kminus hminus
  obtain ⟨Bp, hBp, hp⟩ := exists_uniform_endIntegral_bound Kplus hplus
  refine ⟨Bp + Bm, add_nonneg hBp hBm, fun input output ↦ ?_⟩
  linarith [le_abs_self (continuationEndIntegral Kplus input),
    neg_le_abs (continuationEndIntegral Kminus output), hp input, hm output]

/-- The compact sphere-product endpoint datum supplies the full ordered
endpoint allowance, uniformly over all original full chord paths. -/
theorem sphereProduct_exists_uniform_ordered_endIntegral_bound
    {D : Type} [Fintype D] (A : StripData (sphereProductForm D)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ input output : C(ChordInterval, D → UnitSphere),
      continuationEndIntegral (fun t x ↦ A.hamiltonian (t, x)) input -
        continuationEndIntegral (fun t x ↦ A.hamiltonian (t, x)) output ≤ B := by
  let : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.1 (isCompact_sphere (0 : Vec3) 1)
  exact exists_uniform_ordered_endIntegral_bound
    (fun t x ↦ A.hamiltonian (t, x)) (fun t x ↦ A.hamiltonian (t, x))
    A.hamiltonian.contMDiff.continuous A.hamiltonian.contMDiff.continuous

end JainFirst.Pairwise.NativeRelativeContinuationCurvature
