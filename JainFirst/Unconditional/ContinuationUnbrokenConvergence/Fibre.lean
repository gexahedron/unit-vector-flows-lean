module

public import JainFirst.Unconditional.ContinuationUnbrokenConvergence.NativeIndex
public import Mathlib.Topology.Order

/-!
# Convergence in a retained regular-witness index fibre

The carrier is the original native continuation-strip carrier at its fixed
parameter, full input/output paths and boundary tracks. Membership in its
index-`k` subtype is witnessed by an actual `RetainedNativeState` whose
literal state derivative has Fredholm index `k`. It is not defined by an
independently assigned integer-valued function.

This is the retained regular-witness fibre. Identifying its index predicate
with a caller's pre-existing native index function requires the explicit
same-operator readback recorded below; no chart-independent index
classification is asserted here.

The topology is induced by the same compactified native map. The final
fixed-pair and moving-pair consumers combine whole-square convergence with
the exact relative-index consumers of `NativeIndex`. They preserve the
given sequence and the given limit. A class-conservation refinement in the
moving branch is used only to establish the limit's index.

The original geometric Maslov character and its relative-index law remain
explicit predecessor inputs. This file neither proves that predecessor nor
substitutes a coefficient-only moving class for the actual collared class.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationUnbrokenConvergence

open Floer Floer.V4 Analysis NativeInterface.V2
open JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationRegularity

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "CI" => ChordInterval

section NativeFibre

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O K : Set M}

/-- The retained regular-witness index fibre: its points are original native
strips, and membership requires an actual regular retained chart/state
whose derivative has the specified index. -/
def RetainedIndexFibre
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (δ : ℝ)
    (lowerBrane upperBrane : CI → BraneData I M)
    (a : HilbertParameters) (lower upper : CI → Set M)
    (input output : C(CI, M)) (k : ℤ) :=
  {u : ContinuationStrip (family.data a) lower upper input output //
    ∃ w : RetainedNativeState (Z := Z) family δ lowerBrane upperBrane u,
      w.stateOperator.index = k}

/-- The original compact-open topology, restricted by the literal native
map. No chart is chosen to define this topology. -/
@[instance_reducible]
def retainedIndexFibreTopology
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (δ : ℝ)
    (lowerBrane upperBrane : CI → BraneData I M)
    (a : HilbertParameters) (lower upper : CI → Set M)
    (input output : C(CI, M)) (k : ℤ) :
    TopologicalSpace
      (RetainedIndexFibre (Z := Z) family δ lowerBrane upperBrane a
        lower upper input output k) :=
  TopologicalSpace.induced
    (fun q : RetainedIndexFibre (Z := Z) family δ lowerBrane upperBrane a
      lower upper input output k ↦ q.val.map) inferInstance

variable {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K}
  {δ : ℝ} {a : HilbertParameters} {lower upper : CI → Set M}
  {lowerBrane upperBrane : CI → BraneData I M}
  {input output : C(CI, M)} {k : ℤ}

/-- Native regularity already contains exactly the retained state data.
This equivalence only repackages the original witness. -/
theorem nonempty_retainedNativeState_iff_nativeRegularAt
    (u : ContinuationStrip (family.data a) lower upper input output) :
    Nonempty (RetainedNativeState (Z := Z) family δ lowerBrane upperBrane u) ↔
      NativeRegularAt (Z := Z) family δ lower upper lowerBrane upperBrane
        input output (a, u.map) := by
  constructor
  · rintro ⟨w⟩
    exact w.nativeRegularAt
  · rintro ⟨C, x, hDomain, hCore, hMap, hZero, hFredholm, hIndex, hSurjective⟩
    exact ⟨⟨C, x, hDomain, hCore, hMap, hZero, hFredholm, hIndex, hSurjective⟩⟩

/-- Identification with a caller's pre-existing native index requires
readback to the literal state derivative for every retained witness of this
same strip. Native regularity supplies such a witness. This theorem records
that exact obligation; it does not prove the readback or change the weight,
chart, state, parameter, full endpoints or boundary tracks. -/
theorem retainedIndex_iff_index_of_nativeRegularAt_and_readback
    (index : ContinuationStrip (family.data a) lower upper input output → ℤ)
    (u : ContinuationStrip (family.data a) lower upper input output)
    (hRegular : NativeRegularAt (Z := Z) family δ lower upper lowerBrane upperBrane
      input output (a, u.map))
    (hRead : ∀ w : RetainedNativeState (Z := Z) family δ lowerBrane upperBrane u,
      w.stateOperator.index = index u) :
    (∃ w : RetainedNativeState (Z := Z) family δ lowerBrane upperBrane u,
      w.stateOperator.index = k) ↔ index u = k := by
  constructor
  · rintro ⟨w, hw⟩
    exact (hRead w).symm.trans hw
  · intro hk
    obtain ⟨w⟩ := (nonempty_retainedNativeState_iff_nativeRegularAt u).2 hRegular
    exact ⟨w, (hRead w).trans hk⟩

/-- View the given native strip in its retained regular-witness index fibre
using the supplied original retained state and its actual derivative index. -/
def retainedIndexPoint
    (u : ContinuationStrip (family.data a) lower upper input output)
    (w : RetainedNativeState (Z := Z) family δ lowerBrane upperBrane u)
    (hIndex : w.stateOperator.index = k) :
    RetainedIndexFibre (Z := Z) family δ lowerBrane upperBrane a
      lower upper input output k :=
  ⟨u, w, hIndex⟩

@[simp] theorem retainedIndexPoint_val
    (u : ContinuationStrip (family.data a) lower upper input output)
    (w : RetainedNativeState (Z := Z) family δ lowerBrane upperBrane u)
    (hIndex : w.stateOperator.index = k) :
    (retainedIndexPoint u w hIndex).val = u := rfl

/-- Convergence in the retained regular-witness index fibre is exactly
convergence of the same compactified maps. Index membership does not alter
the topology. -/
theorem tendsto_retainedIndexFibre_iff_maps
    (u : ℕ → RetainedIndexFibre (Z := Z) family δ lowerBrane upperBrane a
      lower upper input output k)
    (v : RetainedIndexFibre (Z := Z) family δ lowerBrane upperBrane a
      lower upper input output k) :
    letI := retainedIndexFibreTopology (Z := Z) family δ lowerBrane upperBrane a
      lower upper input output k
    Tendsto u atTop (𝓝 v) ↔ Tendsto (fun n ↦ (u n).val.map) atTop (𝓝 v.val.map) := by
  change Tendsto u atTop
      (@nhds _ (TopologicalSpace.induced
        (fun q : RetainedIndexFibre (Z := Z) family δ lowerBrane upperBrane a
          lower upper input output k ↦ q.val.map) inferInstance) v) ↔ _
  rw [nhds_induced, tendsto_comap_iff] <;> rfl

/-- Whole-square convergence lifts to the same retained regular-witness
index fibre once the supplied original source and limit derivatives have
index `k`. -/
theorem tendsto_retainedIndexFibre_of_maps
    (u : ℕ → ContinuationStrip (family.data a) lower upper input output)
    (v : ContinuationStrip (family.data a) lower upper input output)
    (wu : ∀ n, RetainedNativeState (Z := Z) family δ lowerBrane upperBrane (u n))
    (wv : RetainedNativeState (Z := Z) family δ lowerBrane upperBrane v)
    (hIndex : ∀ n, (wu n).stateOperator.index = k)
    (hvIndex : wv.stateOperator.index = k)
    (hConverges : Tendsto (fun n ↦ (u n).map) atTop (𝓝 v.map)) :
    letI := retainedIndexFibreTopology (Z := Z) family δ lowerBrane upperBrane a
      lower upper input output k
    Tendsto (fun n ↦ retainedIndexPoint (u n) (wu n) (hIndex n)) atTop
      (𝓝 (retainedIndexPoint v wv hvIndex)) := by
  exact (tendsto_retainedIndexFibre_iff_maps
    (fun n ↦ retainedIndexPoint (u n) (wu n) (hIndex n))
    (retainedIndexPoint v wv hvIndex)).2 hConverges

end NativeFibre

section FixedPairFibre

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O K : Set M}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K}
  {δ : ℝ} {a : HilbertParameters} {low high : Set M}
  {lowerBrane upperBrane : CI → BraneData I M}
  {input output : C(CI, M)}

/-- The fixed-pair limit lies in the same retained regular-witness index
fibre and the original sequence converges to it there. The index is proved
using the literal closed class difference and original relative-index law. -/
theorem fixedPair_retainedIndexFibre_converges_of_original_relative_law
    (u : ℕ → ContinuationStrip (family.data a) (fun _ ↦ low) (fun _ ↦ high)
      input output)
    (v : ContinuationStrip (family.data a) (fun _ ↦ low) (fun _ ↦ high) input output)
    (wu : ∀ n, RetainedNativeState (Z := Z) family δ lowerBrane upperBrane (u n))
    (wv : RetainedNativeState (Z := Z) family δ lowerBrane upperBrane v)
    (maslov : (PolygonClass.boundary (X := TopCat.of M) (stripLabels low high)).ker →+ ℤ)
    (hRelativeIndex : ∀ n,
      (wu n).stateOperator.index - wv.stateOperator.index =
        maslov (fixedPairClosedDifference (u n) v))
    {k : ℤ} (hIndex : ∀ n, (wu n).stateOperator.index = k)
    (hConverges : Tendsto (fun n ↦ (u n).map) atTop (𝓝 v.map)) :
    ∃ hvIndex : wv.stateOperator.index = k,
      letI := retainedIndexFibreTopology (Z := Z) family δ lowerBrane upperBrane a
        (fun _ ↦ low) (fun _ ↦ high) input output k
      Tendsto (fun n ↦ retainedIndexPoint (u n) (wu n) (hIndex n)) atTop
        (𝓝 (retainedIndexPoint v wv hvIndex)) := by
  have hvIndex := fixedPair_retainedState_index_of_original_relative_law
    u v wu wv maslov hRelativeIndex hIndex hConverges
  exact ⟨hvIndex, tendsto_retainedIndexFibre_of_maps
    u v wu wv hIndex hvIndex hConverges⟩

end FixedPairFibre

section ActualCollaredFibre

open JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.ContinuationCollaredMaslov

local instance unbrokenFibreSphereDim : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance unbrokenFibreSphereAnalytic : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance unbrokenFibreSphereSmooth : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {ι : Type} [Fintype ι] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR)

local notation "Target" => CobordismFixedBoundaryAmbient (ι → UnitSphere)
local notation "Model" =>
  (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel ι))

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  {form : SmoothTwoForm Model Target} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O K : Set Target}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K}
  {δ : ℝ} {a : HilbertParameters}
  {lower upper : CI → Set Target}
  {lowerBrane upperBrane : CI → BraneData Model Target}
  {input output : C(CI, Target)} {clock : CI → ℝ}
  (hclock : Continuous clock)
  (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere))) (U : Set Target)
  (hLower : ∀ s, lower s = cobordismFixedBoundaryLower
    (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock s)) L)
  (hUpper : ∀ s, upper s = U)

local notation "Labels" => stripLabels (cobordismFixedBoundaryLower W.outgoingProfile L) U

/-- The actual moving native limit lies in its retained regular-witness
index fibre and the given whole-square convergent sequence converges there.
The original collared class may stabilize after one refinement, used only
for the scalar index comparison; the convergence conclusion keeps the
original sequence. -/
theorem collared_retainedIndexFibre_converges_of_original_class_refinement
    (u : ℕ → ContinuationStrip (family.data a) lower upper input output)
    (v : ContinuationStrip (family.data a) lower upper input output)
    (wu : ∀ n, RetainedNativeState (Z := Z) family δ lowerBrane upperBrane (u n))
    (wv : RetainedNativeState (Z := Z) family δ lowerBrane upperBrane v)
    (maslov : (PolygonClass.boundary (X := TopCat.of Target) Labels).ker →+ ℤ)
    (hClass : ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ᶠ n in atTop,
        actualCollaredClass W hclock (u (τ n)) L U hLower hUpper =
          actualCollaredClass W hclock v L U hLower hUpper)
    (hRelativeIndex : ∀ n,
      (wu n).stateOperator.index - wv.stateOperator.index =
        maslov (actualCollaredClosedDifference W hclock hclock (u n) v L U
          hLower hUpper hLower hUpper rfl rfl))
    {k : ℤ} (hIndex : ∀ n, (wu n).stateOperator.index = k)
    (hConverges : Tendsto (fun n ↦ (u n).map) atTop (𝓝 v.map)) :
    ∃ hvIndex : wv.stateOperator.index = k,
      letI := retainedIndexFibreTopology (Z := Z) family δ lowerBrane upperBrane a
        lower upper input output k
      Tendsto (fun n ↦ retainedIndexPoint (u n) (wu n) (hIndex n)) atTop
        (𝓝 (retainedIndexPoint v wv hvIndex)) := by
  have hvIndex := collared_retainedState_index_of_original_class_refinement
    W hclock L U hLower hUpper u v wu wv maslov hClass hRelativeIndex hIndex
  exact ⟨hvIndex, tendsto_retainedIndexFibre_of_maps
    u v wu wv hIndex hvIndex hConverges⟩

end ActualCollaredFibre

end JainFirst.Unconditional.ContinuationUnbrokenConvergence
