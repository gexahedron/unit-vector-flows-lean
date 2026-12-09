module

public import JainFirst.Native.BlockF2PairedBoundaryFrame
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth inverse frames for moving totally real boundary vectors

In a fixed paired basis, prescribing the real frame and its images under the
complex structure gives a local smooth equivalence onto the moving plane.
-/

public noncomputable section

open Filter Function Module Set
open scoped ContDiff Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- Smooth real frame vectors agreeing with a fixed real half of a paired basis
admit a smooth local complex-linear change of frame and its smooth inverse. -/
theorem exists_local_stripPairedBoundaryFrame {ι V X : Type} [Fintype ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : Basis (Sum ι ι) ℝ V) (J : V →L[ℝ] V) (hSq : ∀ v, J (J v) = -v)
    (hPair : ∀ i, J (b (Sum.inl i)) = b (Sum.inr i))
    {U : Set X} (hU : IsOpen U) {z₀ : X} (hz₀ : z₀ ∈ U) (u : X → ι → V)
    (hu : ∀ i, ContDiffOn ℝ ∞ (fun z ↦ u z i) U)
    (hu₀ : ∀ i, u z₀ i = b (Sum.inl i)) :
    ∃ O ⊆ U, IsOpen O ∧ z₀ ∈ O ∧
      let A := fun z ↦ stripPairedBoundaryFrame b J (u z)
      let B := fun z ↦ (A z).inverse
      ContDiffOn ℝ ∞ A O ∧ ContDiffOn ℝ ∞ B O ∧
        ∀ z ∈ O, LeftInverse (B z) (A z) ∧ RightInverse (B z) (A z) ∧
          J.comp (A z) = (A z).comp J ∧
          (Submodule.span ℝ (range fun i ↦ b (Sum.inl i))).map (A z).toLinearMap =
            Submodule.span ℝ (range (u z)) := by
  let A := fun z ↦ stripPairedBoundaryFrame b J (u z)
  have hA : ContDiffOn ℝ ∞ A U := contDiffOn_stripPairedBoundaryFrame b J u hu
  have hA0 : A z₀ = ContinuousLinearMap.id ℝ V := by
    change stripPairedBoundaryFrame b J (u z₀) = _
    rw [funext hu₀, stripPairedBoundaryFrame_self b J hPair]
  have hAd := hA.continuousOn.continuousAt (hU.mem_nhds hz₀)
  have hId : ContinuousAt (fun _ : X ↦ ContinuousLinearMap.id ℝ V) z₀ := continuousAt_const
  have hnorm : ContinuousAt (fun z ↦ ‖A z - ContinuousLinearMap.id ℝ V‖) z₀ :=
    (hAd.sub hId).norm
  have ht : Tendsto (fun z ↦ ‖A z - ContinuousLinearMap.id ℝ V‖) (𝓝 z₀) (𝓝 0) := by
    simpa only [hA0, sub_self, norm_zero] using hnorm.tendsto
  have hI : ∀ᶠ z in 𝓝 z₀, (A z).IsInvertible := by
    filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with z hz
    exact ContinuousLinearMap.isInvertible_of_mul_norm_sub_lt
      (L := ContinuousLinearMap.id ℝ V) (C := 1) Function.surjective_id (fun v ↦ by simp)
      (by simpa only [one_mul] using hz)
  obtain ⟨T, hT, hTo, hzT⟩ := mem_nhds_iff.mp hI
  let O := U ∩ T
  have hI' (z : X) (hz : z ∈ O) : (A z).IsInvertible := hT hz.2
  have hAO := hA.mono (show O ⊆ U from inter_subset_left)
  refine ⟨O, inter_subset_left, hU.inter hTo, ⟨hz₀, hzT⟩, hAO, hAO.clm_inverse hI', ?_⟩
  intro z hz
  have hInv : LeftInverse ((A z).inverse) (A z) ∧ RightInverse ((A z).inverse) (A z) := by
    obtain ⟨e, he⟩ := hI' z hz
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact ⟨e.symm_apply_apply, e.apply_symm_apply⟩
  exact ⟨hInv.1, hInv.2, stripPairedBoundaryFrame_intertwines b J hSq hPair (u z),
    stripPairedBoundaryFrame_map_span b J (u z)⟩

end JainFirst.Native.Slice.Block
