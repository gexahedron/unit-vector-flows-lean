module

public import JainFirst.Unconditional.ContinuationLocalFullness.Curve
public import JainFirst.Unconditional.ContinuationLocalFullness.NativeTopology

/-!
# Local fullness on the actual native-strip index-one carrier

The physical-map carrier used in the analytic chart construction is exactly
homeomorphic to the actual native continuation-strip type with its original
induced topology. This file transports the local-fullness conclusion to
those same strips and the exact retained index-one predicate.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationLocalFullness

open Floer Analysis NativeInterface.V2 Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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
  {input output : C(ChordInterval, M)} {a : HilbertParameters}

/-- The literal supplied strips, in their original native topology and
retained index-one subspace, form an open embedded ray. -/
theorem nativeStripRay_isOpenEmbedding
    {N : ℝ} (u : Ioi N → ContinuationStrip (family.data a) lower upper input output)
    (hContinuous : Continuous fun r ↦ (u r).map)
    (hInjective : Injective fun r ↦ (u r).map)
    (hIndex : ∀ r, HasRetainedIndexOneMap (Z := Z) family δ lower upper lowerBrane
      upperBrane input output a (nativeMap (u r))) :
    let _ := nativeStripTopology (family.data a) lower upper input output
    IsOpenEmbedding (fun r ↦ (⟨u r, hIndex r⟩ :
      {v : ContinuationStrip (family.data a) lower upper input output //
        HasRetainedIndexOneMap (Z := Z) family δ lower upper lowerBrane upperBrane
          input output a (nativeMap v)})) := by
  let _ := nativeStripTopology (family.data a) lower upper input output
  let P := HasRetainedIndexOneMap (Z := Z) family δ lower upper lowerBrane upperBrane
    input output a
  let e := nativeStripSubfibreHomeomorph family a lower upper input output P
  have he (r : Ioi N) : e.symm (indexOneRay u hIndex r) = ⟨u r, hIndex r⟩ :=
    e.symm_apply_apply ⟨u r, hIndex r⟩
  have h := e.symm.isOpenEmbedding.comp
    (indexOneRay_isOpenEmbedding u hContinuous hInjective hIndex)
  simpa only [Function.comp_def, he] using h

/-- Every original open neck interval fills a neighbourhood of its
literal recovery in the actual native-strip index-one fibre. -/
theorem nativeStripRay_openInterval
    {N : ℝ} (u : Ioi N → ContinuationStrip (family.data a) lower upper input output)
    (hContinuous : Continuous fun r ↦ (u r).map)
    (hInjective : Injective fun r ↦ (u r).map)
    (hIndex : ∀ r, HasRetainedIndexOneMap (Z := Z) family δ lower upper lowerBrane
      upperBrane input output a (nativeMap (u r)))
    (r : Ioi N) {J : Set ℝ} (hJ : IsOpen J) (hr : r.val ∈ J) :
    let _ := nativeStripTopology (family.data a) lower upper input output
    let f := fun s ↦ (⟨u s, hIndex s⟩ :
      {v : ContinuationStrip (family.data a) lower upper input output //
        HasRetainedIndexOneMap (Z := Z) family δ lower upper lowerBrane upperBrane
          input output a (nativeMap v)})
    f '' {s : Ioi N | s.val ∈ J} ∈ 𝓝 (f r) := by
  let _ := nativeStripTopology (family.data a) lower upper input output
  exact (nativeStripRay_isOpenEmbedding u hContinuous hInjective hIndex).isOpenMap.image_mem_nhds
    ((hJ.preimage continuous_subtype_val).mem_nhds hr)

end JainFirst.Unconditional.ContinuationLocalFullness
