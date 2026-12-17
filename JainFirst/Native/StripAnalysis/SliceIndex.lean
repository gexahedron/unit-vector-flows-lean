module

public import JainFirst.NativeInterface.V2.Analysis
public import TauCeti.Analysis.Fredholm.Restriction
import all JainFirst.NativeInterface.V2.Analysis
import all TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# The exact index of a normalized translation slice

For any native fibre, restricting the original completed Fredholm
operator to the kernel of its normalized slice drops its index by one.
Surjectivity of the original operator passes to that same restriction.
-/

public noncomputable section

open Function Module Set TauCeti

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {W F : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An actual normalized kernel vector supplies the Fredholm index of
the restriction, with the literal same operator and slice. -/
theorem stripIndexRealization_of_normalized_kernel (D : W →L[ℝ] F)
    (slice : W →L[ℝ] ℝ) (orbit : W) (hNorm : slice orbit = 1) (hKernel : D orbit = 0)
    (hFred : D.IsFredholm) :
    StripIndexRealization (B := slice.ker) (F := F) D slice orbit
      (ContinuousLinearEquiv.refl ℝ slice.ker) (D.comp slice.ker.subtypeL) (D.index - 1) ∧
      (Surjective D → Surjective (D.comp slice.ker.subtypeL)) := by
  have hSlice : Surjective slice := by
    intro r
    exact ⟨r • orbit, by rw [map_smul, hNorm, smul_eq_mul, mul_one]⟩
  let e := slice.toLinearMap.quotKerEquivOfSurjective hSlice
  have : FiniteDimensional ℝ (W ⧸ slice.ker) := e.symm.finiteDimensional
  have hOne : finrank ℝ (W ⧸ slice.ker) = 1 := by simpa using e.finrank_eq
  have hInc := slice.ker.isFredholm_subtypeL slice.isClosed_ker
  have hRestr := hFred.comp hInc
  have hSub : ContinuousLinearMap.index (𝕜 := ℝ) (E := slice.ker) (F := W) slice.ker.subtypeL = -1 := by
    rw [ContinuousLinearMap.index_of_injective (𝕜 := ℝ) (E := slice.ker) (F := W)
      slice.ker.subtypeL Subtype.val_injective, Submodule.toLinearMap_subtypeL,
      Submodule.range_subtype, hOne, Nat.cast_one]
  have hIndex := hFred.index_comp hInc
  change (D.comp slice.ker.subtypeL).index = D.index + slice.ker.subtypeL.index at hIndex
  rw [hSub, ← sub_eq_add_neg] at hIndex
  refine ⟨⟨hNorm, hKernel, ?_, hFred, hRestr, hIndex, hIndex.symm⟩, ?_⟩
  · ext v
    rfl
  · intro hOnto y
    obtain ⟨w, hw⟩ := hOnto y
    refine ⟨⟨w - slice w • orbit, ?_⟩, ?_⟩
    · change slice (w - slice w • orbit) = 0
      simp [hNorm]
    · change D (w - slice w • orbit) = y
      simp [hKernel, hw]

end JainFirst.Native.StripAnalysis

