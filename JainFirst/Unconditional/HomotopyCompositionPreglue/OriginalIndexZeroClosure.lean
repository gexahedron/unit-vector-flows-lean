module

public import JainFirst.Unconditional.HomotopyCompositionPreglue.Application
public import JainFirst.Unconditional.HomotopyCompositionPreglue.IndexZeroClosure

/-!
# The original-index wrapper for the same native limit

Uncompiled source proposal. OriginalRegularIndexAt refers to the identical
regularity witness displayed by hRegular; its existing retained-witness adapter
is used without selecting or comparing a second derivative. Keep this wrapper
ABOVE old Application/SelectedLimits in the import graph.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.HomotopyCompositionPreglue

open JainFirst.Floer JainFirst.Analysis JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeSelectedContinuationRegularity

set_option autoImplicit false

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O K : Set M}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)} {c : HilbertParameters}

/-- Existing all-native regularity and its original same-witness index
attachment force the same full-map native limit of index-zero strips to have
that original index zero. No class conservation, limit-closure, manifold,
replacement-chart or Fredholmness premise is added. -/
theorem native_index_zero_of_fullMap_tendsto_original
    (index : ContinuationStrip (family.data c) lower upper input output → ℤ)
    (hRegular : ∀ u : ContinuationStrip (family.data c) lower upper input output,
      NativeRegularAt (Z := Z) family δ lower upper lowerBrane upperBrane
        input output (c, u.map))
    (hIndex : ∀ u, OriginalRegularIndexAt (hRegular u) (index u))
    (w : ℕ → ContinuationStrip (family.data c) lower upper input output)
    (hw : ∀ n, index (w n) = 0)
    (v : ContinuationStrip (family.data c) lower upper input output)
    (hConverges : Tendsto (fun n ↦ (w n).map) atTop (𝓝 v.map)) :
    index v = 0 := by
  apply native_index_zero_of_fullMap_tendsto_retained (Z := Z) (δ := δ)
    (lowerBrane := lowerBrane) (upperBrane := upperBrane) index
      (fun u ↦ retainedNativeIndexAt_of_original_index (hRegular u) (hIndex u)) w hw v
  exact hConverges

end JainFirst.Unconditional.HomotopyCompositionPreglue
