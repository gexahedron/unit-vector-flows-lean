module

public import JainFirst.Floer.V5.Cards.Morse3Models
public import TauCeti.Geometry.Manifold.Morse.Boundary.Basic
import all JainFirst.Floer.V5.Cards.Morse3Models

/-!
# Exact transport of actual Morse slices and counted boundaries

These are generic smooth-geometry consequences of actual flow conjugacy. The
whole trajectory slice, including its middle-level normalization, is preserved.
The zero-boundary transport uses its actual finite trajectory counts. This module
contains no circle-specific atlas or Floer datum. The proofs were developed in
`CliffordMorseProducts` and factored here for reuse by the actual trine models.
-/

public noncomputable section

open Function Set TauCeti
open JainFirst.Floer.V5.Morse3
open scoped ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

section Pullback

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ F] [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsManifold 𝓘(ℝ, F) ∞ N] [CompactSpace M] [T2Space M] [CompactSpace N] [T2Space N]
  {f : N → ℝ} {Y : (y : N) → TangentSpace 𝓘(ℝ, F) y}
  (hY : IsAdaptedPseudoGradient f Y) (e : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ N)

private theorem pullback_slice_mem (p q x : M) :
    e x ∈ hY.morseTrajectorySlice (e p) (e q) ↔
      x ∈ (adapted_mpullback_models hY e).morseTrajectorySlice p q := by
  let hX := adapted_mpullback_models hY e
  have he := e.mfderiv_apply_mpullback (by simp) Y
  have hu : e x ∈ hY.flow.unstableSet (e p) ↔ x ∈ hX.flow.unstableSet p := by
    change x ∈ e ⁻¹' hY.flow.unstableSet (e p) ↔ _
    rw [preimage_unstable_models hX hY e he]
  have hs : e x ∈ hY.flow.stableSet (e q) ↔ x ∈ hX.flow.stableSet q := by
    change x ∈ e ⁻¹' hY.flow.stableSet (e q) ↔ _
    rw [preimage_stable_models hX hY e he]
  simp only [IsAdaptedPseudoGradient.mem_morseTrajectorySlice, Function.comp_apply, hu, hs]

/-- AD04/AD08, adaptation. A smooth change of models identifies the entire actual
Morse trajectory slices, preserving the actual middle-level normalization. -/
def morseSlicePullbackEquiv (p q : M) :
    (adapted_mpullback_models hY e).morseTrajectorySlice p q ≃
      hY.morseTrajectorySlice (e p) (e q) where
  toFun x := ⟨e x.val, (pullback_slice_mem hY e p q x.val).mpr x.property⟩
  invFun y := ⟨e.symm y.val, (pullback_slice_mem hY e p q (e.symm y.val)).mp
    (by simpa only [e.apply_symm_apply] using y.property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)

/-- AD04/AD08, adaptation. Zero actual Morse boundary transports through an actual
diffeomorphism. This uses the whole finite trajectory slice, not homology dimensions. -/
theorem morseBoundary_pullback_zero (hf : IsMorse 𝓘(ℝ, F) f) (hs : hY.IsMorseSmale)
    (hzero : hs.morseBoundary hf = 0) :
    (morseSmale_mpullback_models hY e hs).morseBoundary (isMorse_comp_models hf e) = 0 := by
  let hX := adapted_mpullback_models hY e
  let hsX := morseSmale_mpullback_models hY e hs
  let hfX := isMorse_comp_models hf e
  have hcoeff (p q : criticalPoints 𝓘(ℝ, E) (f ∘ e)) : hsX.morseBoundaryCoeff hfX p q = 0 := by
    by_cases hind : manifoldMorseIndex 𝓘(ℝ, E) (f ∘ e) p =
        manifoldMorseIndex 𝓘(ℝ, E) (f ∘ e) q + 1
    · let p' : criticalPoints 𝓘(ℝ, F) f :=
        ⟨e p, ((e.isLocalDiffeomorph p.val).mem_criticalPoints_comp_iff (by simp)).mp p.property⟩
      let q' : criticalPoints 𝓘(ℝ, F) f :=
        ⟨e q, ((e.isLocalDiffeomorph q.val).mem_criticalPoints_comp_iff (by simp)).mp q.property⟩
      have hp := index_comp_models e (hf.contMDiff.of_le (by simp) _)
        (mem_criticalPoints_iff_mfderiv_eq_zero.mp p'.property)
      have hq := index_comp_models e (hf.contMDiff.of_le (by simp) _)
        (mem_criticalPoints_iff_mfderiv_eq_zero.mp q'.property)
      have hind' : manifoldMorseIndex 𝓘(ℝ, F) f p' =
          manifoldMorseIndex 𝓘(ℝ, F) f q' + 1 := by
        rw [hp, hq] at hind
        exact hind
      have hc := Nat.card_congr (morseSlicePullbackEquiv hY e p.val q.val)
      simp only [Nat.card_coe_set_eq] at hc
      have hz : hs.morseBoundaryCoeff hf p' q' = 0 := by
        have h := congrArg (fun L ↦ L (Finsupp.single p' 1) q') hzero
        simpa only [IsAdaptedPseudoGradient.IsMorseSmale.morseBoundary_single_apply,
          one_mul, LinearMap.zero_apply, Finsupp.zero_apply] using h
      rw [hsX.morseBoundaryCoeff_eq_ncard hfX hind, hc]
      rwa [hs.morseBoundaryCoeff_eq_ncard hf hind'] at hz
    · exact hsX.morseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one hfX hind
  ext p q
  simp [hcoeff]

end Pullback

end JainFirst.PaperFaithful.Pearl2
