module

public import JainFirst.Native.StripAnalysis.SliceIndex
import all JainFirst.NativeInterface.V2.Analysis
import all TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# Full and sliced kernel dimensions at index two

The elementary Fredholm calculation is made on abstract normed spaces.
Its applications keep the literal native derivative and physical slice.
-/

public noncomputable section

open Function Module TauCeti

namespace JainFirst.Pairwise.TrineAmbient

open NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- An onto Fredholm operator of index two has a two-dimensional kernel;
restriction along a normalized kernel vector is onto Fredholm of index
one with one-dimensional kernel. -/
theorem trineGluing_full_and_sliced_dimensions_of_index_two
    {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : W →L[ℝ] Y) (slice : W →L[ℝ] ℝ) (orbit : W)
    (hFred : L.IsFredholm) (hSurj : Surjective L) (hIndex : L.index = 2)
    (hNorm : slice orbit = 1) (hKernel : L orbit = 0) :
    finrank ℝ L.ker = 2 ∧
      (L.comp slice.ker.subtypeL).IsFredholm ∧
      Surjective (L.comp slice.ker.subtypeL) ∧
      (L.comp slice.ker.subtypeL).index = 1 ∧
      finrank ℝ (L.comp slice.ker.subtypeL).ker = 1 := by
  obtain ⟨hSlice, hOnto⟩ := Native.StripAnalysis.stripIndexRealization_of_normalized_kernel
    L slice orbit hNorm hKernel hFred
  obtain ⟨_, _, _, _, hSFred, hSIndex, _⟩ := hSlice
  have hSOne : (L.comp slice.ker.subtypeL).index = 1 := by
    rw [hSIndex, hIndex]
    norm_num
  have hSSurj := hOnto hSurj
  exact ⟨(ContinuousLinearMap.finrank_ker_eq_iff_index_eq L hSurj).2 hIndex,
    hSFred, hSSurj, hSOne,
    (ContinuousLinearMap.finrank_ker_eq_iff_index_eq _ hSSurj).2 hSOne⟩

end JainFirst.Pairwise.TrineAmbient
