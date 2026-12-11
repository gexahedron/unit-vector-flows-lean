module

public import JainFirst.Unconditional.ContinuationLocalFullness.RealCoordinate
public import JainFirst.Analysis.NativeCurveLocalFullness

/-!
# Local fullness of the original continuation recovery curve

The native index-one carrier retains a single original chart, its represented
state, and the index and surjectivity of that same state derivative. The full
native solution space has a real coordinate there by `RealCoordinate`.
Continuity and injectivity of the literal physical recovery maps therefore
make their ray an open embedding. Restriction to the index-one carrier does
not assume local constancy of an independently chosen index.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationLocalFullness

open Floer Analysis NativeInterface.V2 Unconditional.ContinuationData
  Pairwise.NativeSelectedContinuationRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Λ" => HilbertParameters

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
  {input output : C(ChordInterval, M)} {a : Λ}

/-- The literal native map of the supplied solution. No recovery, parameter,
boundary track or full endpoint path is selected again. -/
def nativeMap (u : ContinuationStrip (family.data a) lower upper input output) :
    NativeFibre family a lower upper input output := ⟨u.map, u, rfl⟩

/-- Index one in the original retained regularity witness. This is the
physical-map version of the existing `HasRetainedIndexOneWitness`: every
represented-state clause, including comparison with the same centre
derivative, is retained. This physical-map presentation repeats the exact
defining conjunction of
`ContinuationClassLocalConstancy.Consumer.HasRetainedIndexOneWitness`, with
`u.map` replaced by `m.val`. The independent original-contract review records
this expanded-definition comparison. -/
def HasRetainedIndexOneMap
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (δ : ℝ)
    (lower upper : ChordInterval → Set M)
    (lowerBrane upperBrane : ChordInterval → BraneData I M)
    (input output : C(ChordInterval, M)) (a : Λ)
    (m : NativeFibre family a lower upper input output) : Prop :=
  ∃ C : RetainedNativeChart (Z := Z) family δ lower upper lowerBrane upperBrane input output,
    ∃ x : StripW1p δ C.planes 4,
      (x, a) ∈ C.stateDomain ∧ x ∈ C.tube.core ∧ C.tube.map x = m.val ∧
      C.sectionMap (x, a) = 0 ∧
      (fderiv ℝ (fun y ↦ C.sectionMap (y, a)) x).IsFredholm ∧
      (fderiv ℝ (fun y ↦ C.sectionMap (y, a)) x).index = C.stateLinearization.index ∧
      Surjective (fderiv ℝ (fun y ↦ C.sectionMap (y, a)) x) ∧
      (fderiv ℝ (fun y ↦ C.sectionMap (y, a)) x).index = 1

/-- The native index-one fibre has its original compactified-map subspace
topology, and uses the actual retained state derivative. -/
abbrev IndexOneFibre
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (δ : ℝ)
    (lower upper : ChordInterval → Set M)
    (lowerBrane upperBrane : ChordInterval → BraneData I M)
    (input output : C(ChordInterval, M)) (a : Λ) :=
  {m : NativeFibre family a lower upper input output //
    HasRetainedIndexOneMap (Z := Z) family δ lower upper lowerBrane upperBrane input output a m}

/-- The exact retained witness gives a real coordinate in the full native
fibre before any index restriction. No chart-index transfer is needed. -/
theorem exists_realCoordinate_of_retainedIndexOne
    (m : NativeFibre family a lower upper input output)
    (h : HasRetainedIndexOneMap (Z := Z) family δ lower upper lowerBrane upperBrane
      input output a m) :
    ∃ e : OpenPartialHomeomorph (NativeFibre family a lower upper input output) ℝ,
      m ∈ e.source ∧ e m = 0 := by
  obtain ⟨C, x, hxD, hxCore, hMap, hZero, hFred, _, hOnto, hIndex⟩ := h
  exact exists_native_realCoordinate C a x hxD (C.tube.core_subset_region hxCore)
    hZero hFred hIndex hOnto m hMap

/-- Any supplied continuous injective native continuation ray whose actual
retained derivatives have index one is open in the full native solution
space. In particular this applies to the already chosen coherent recovery. -/
theorem nativeRay_isOpenEmbedding
    {N : ℝ} (u : Ioi N → ContinuationStrip (family.data a) lower upper input output)
    (hContinuous : Continuous fun r ↦ (u r).map)
    (hInjective : Injective fun r ↦ (u r).map)
    (hIndex : ∀ r, HasRetainedIndexOneMap (Z := Z) family δ lower upper lowerBrane
      upperBrane input output a (nativeMap (u r))) :
    IsOpenEmbedding (fun r ↦ nativeMap (u r)) := by
  apply NativeCurveLocalFullness.isOpenEmbedding_of_realCoordinates isOpen_Ioi
    (hContinuous.subtype_mk _) ?_ ?_
  · intro r s hrs
    exact hInjective (congrArg Subtype.val hrs)
  · intro r
    obtain ⟨e, he, _⟩ := exists_realCoordinate_of_retainedIndexOne (nativeMap (u r)) (hIndex r)
    exact ⟨e, he⟩

/-- The identical physical maps, with their supplied original index-one
witnesses. The witnesses do not change the underlying native maps. -/
def indexOneRay
    {N : ℝ} (u : Ioi N → ContinuationStrip (family.data a) lower upper input output)
    (hIndex : ∀ r, HasRetainedIndexOneMap (Z := Z) family δ lower upper lowerBrane
      upperBrane input output a (nativeMap (u r))) :
    Ioi N → IndexOneFibre (Z := Z) family δ lower upper lowerBrane upperBrane input output a :=
  fun r ↦ ⟨nativeMap (u r), hIndex r⟩

/-- Local openness in the original index-one subspace follows from openness
in the full native fibre and membership of the same ray in that subspace. -/
theorem indexOneRay_isOpenEmbedding
    {N : ℝ} (u : Ioi N → ContinuationStrip (family.data a) lower upper input output)
    (hContinuous : Continuous fun r ↦ (u r).map)
    (hInjective : Injective fun r ↦ (u r).map)
    (hIndex : ∀ r, HasRetainedIndexOneMap (Z := Z) family δ lower upper lowerBrane
      upperBrane input output a (nativeMap (u r))) :
    IsOpenEmbedding (indexOneRay u hIndex) := by
  have h := nativeRay_isOpenEmbedding u hContinuous hInjective hIndex
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap (h.continuous.subtype_mk hIndex)
  · intro r s hrs
    exact h.injective (congrArg Subtype.val hrs)
  · exact h.isOpenMap.subtype_mk hIndex

/-- Every neighbourhood in the neck ray has neighbourhood image in the
same native index-one fibre. This strengthens the requested open-interval
conclusion, with no assertion at the finite endpoint of the ray. -/
theorem indexOneRay_localFullness
    {N : ℝ} (u : Ioi N → ContinuationStrip (family.data a) lower upper input output)
    (hContinuous : Continuous fun r ↦ (u r).map)
    (hInjective : Injective fun r ↦ (u r).map)
    (hIndex : ∀ r, HasRetainedIndexOneMap (Z := Z) family δ lower upper lowerBrane
      upperBrane input output a (nativeMap (u r)))
    (r : Ioi N) {J : Set (Ioi N)} (hJ : J ∈ 𝓝 r) :
    indexOneRay u hIndex '' J ∈ 𝓝 (indexOneRay u hIndex r) :=
  (indexOneRay_isOpenEmbedding u hContinuous hInjective hIndex).isOpenMap.image_mem_nhds hJ

/-- The literal open-interval form of the blueprint statement. The same
neck value, recovery map and index witness appear on both sides. -/
theorem indexOneRay_openInterval
    {N : ℝ} (u : Ioi N → ContinuationStrip (family.data a) lower upper input output)
    (hContinuous : Continuous fun r ↦ (u r).map)
    (hInjective : Injective fun r ↦ (u r).map)
    (hIndex : ∀ r, HasRetainedIndexOneMap (Z := Z) family δ lower upper lowerBrane
      upperBrane input output a (nativeMap (u r)))
    (r : Ioi N) {J : Set ℝ} (hJ : IsOpen J) (hr : r.val ∈ J) :
    indexOneRay u hIndex '' {s : Ioi N | s.val ∈ J} ∈
      𝓝 (indexOneRay u hIndex r) :=
  indexOneRay_localFullness u hContinuous hInjective hIndex r
    ((hJ.preimage continuous_subtype_val).mem_nhds hr)

end JainFirst.Unconditional.ContinuationLocalFullness
