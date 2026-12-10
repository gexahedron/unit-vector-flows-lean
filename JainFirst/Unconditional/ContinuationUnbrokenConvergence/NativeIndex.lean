module

public import JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.RegularWitnessReadback
public import JainFirst.Unconditional.ContinuationCollaredMaslov.ClosedDifference

/-!
# The index of an unbroken limit in the original retained charts

The index below is always the Fredholm index of the actual state derivative
of a retained native chart, at its represented state and original parameter.
The weight, full chords, native map, zero, and regularity witness stay together.

The relative-index law is an explicit predecessor, not proved in this file.
For fixed boundaries its argument is the literal closed signed-square
difference. For moving boundaries it is the literal original collared closed
difference, including the original full exterior paths. The caller must use
the geometric Maslov character belonging to those same original branes.

The compact consumer obtains eventual class equality from the already proved
native neighbourhood theorem. The moving consumer accepts either the exact
singleton class-conservation readback or a neighbourhood for the actual
collared class. A coefficient-only class neighbourhood does not supply that
collared-class hypothesis.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationUnbrokenConvergence

open Floer Floer.V4 Analysis NativeInterface.V2
open JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Unconditional.ContinuationNativeClassLocalConstancy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "CI" => ChordInterval
local notation "Square" => CI × CI

section RetainedWitness

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O K : Set M}

/-- The exact chart and represented state already present in native regularity.
The operator used below is this witness's original state derivative, not an
independently assigned integer-valued index on the native solution carrier. -/
structure RetainedNativeState
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (δ : ℝ)
    (lowerBrane upperBrane : CI → BraneData I M)
    {a : HilbertParameters} {lower upper : CI → Set M}
    {input output : C(CI, M)}
    (u : ContinuationStrip (family.data a) lower upper input output) where
  chart : RetainedNativeChart (Z := Z) family δ lower upper
    lowerBrane upperBrane input output
  state : StripW1p δ chart.planes 4
  mem_stateDomain : (state, a) ∈ chart.stateDomain
  mem_core : state ∈ chart.tube.core
  map_eq : chart.tube.map state = u.map
  zero : chart.sectionMap (state, a) = 0
  fredholm : (fderiv ℝ (fun y ↦ chart.sectionMap (y, a)) state).IsFredholm
  index_eq_centre :
    (fderiv ℝ (fun y ↦ chart.sectionMap (y, a)) state).index =
      chart.stateLinearization.index
  surjective : Surjective (fderiv ℝ (fun y ↦ chart.sectionMap (y, a)) state)

variable {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K}
  {δ : ℝ} {a : HilbertParameters} {lower upper : CI → Set M}
  {lowerBrane upperBrane : CI → BraneData I M}
  {input output : C(CI, M)}
  {u : ContinuationStrip (family.data a) lower upper input output}

/-- The literal original state derivative at the retained represented state. -/
def RetainedNativeState.stateOperator
    (w : RetainedNativeState (Z := Z) family δ lowerBrane upperBrane u) :
    StripW1p δ w.chart.planes 4 →L[ℝ] StripLp (E := E) 4 :=
  fderiv ℝ (fun y ↦ w.chart.sectionMap (y, a)) w.state

/-- Forgetting no analytic data, the retained state supplies the existing
native regularity predicate for its identical original map and parameter. -/
theorem RetainedNativeState.nativeRegularAt
    (w : RetainedNativeState (Z := Z) family δ lowerBrane upperBrane u) :
    NativeRegularAt (Z := Z) family δ lower upper lowerBrane upperBrane
      input output (a, u.map) :=
  ⟨w.chart, w.state, w.mem_stateDomain, w.mem_core, w.map_eq, w.zero,
    w.fredholm, w.index_eq_centre, w.surjective⟩

end RetainedWitness

section FixedPair

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {low high : Set M} {input output : C(CI, M)}

/-- The literal closed relative class of two native fixed-pair continuations
with the same complete ordered chords. There is no absolute Maslov number
assigned to either open strip. -/
def fixedPairClosedDifference
    (u v : ContinuationStrip D (fun _ ↦ low) (fun _ ↦ high) input output) :
    (PolygonClass.boundary (X := TopCat.of M) (stripLabels low high)).ker :=
  closedSignedSquareDifference (X := TopCat.of M) (stripLabels low high) false true
    u.map v.map u.atLower u.atUpper v.atLower v.atUpper
    (fun t ↦ (u.atOutput t).trans (v.atOutput t).symm)
    (fun t ↦ (u.atInput t).trans (v.atInput t).symm)

/-- Read the same closed class in the original native polygon convention. -/
@[simp] theorem fixedPairClosedDifference_val
    (u v : ContinuationStrip D (fun _ ↦ low) (fun _ ↦ high) input output) :
    (fixedPairClosedDifference u v).val = u.polygonClass - v.polygonClass := by
  simp only [fixedPairClosedDifference, closedSignedSquareDifference,
    ContinuationLevelClass.continuation_polygonClass_eq_signedSquareClass]

variable {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set M}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K}
  {δ : ℝ} {a : HilbertParameters}
  {lowerBrane upperBrane : CI → BraneData I M}

/-- Whole-square convergence enters the existing native neighbourhood of the
same limit map. The original full-chord polygon difference is then zero on
the given sequence; no further subsequence is selected. -/
theorem eventually_fixedPairClosedDifference_eq_zero
    (u : ℕ → ContinuationStrip (family.data a) (fun _ ↦ low) (fun _ ↦ high)
      input output)
    (v : ContinuationStrip (family.data a) (fun _ ↦ low) (fun _ ↦ high) input output)
    (hRegular : NativeRegularAt (Z := Z) family δ (fun _ ↦ low) (fun _ ↦ high)
      lowerBrane upperBrane input output (a, v.map))
    (hConverges : Tendsto (fun n ↦ (u n).map) atTop (𝓝 v.map)) :
    ∀ᶠ n in atTop, fixedPairClosedDifference (u n) v = 0 := by
  obtain ⟨U, hU, hv, hClass⟩ :=
    exists_native_polygonClass_neighborhood_of_regularAt v hRegular
  filter_upwards [hConverges.eventually (hU.mem_nhds hv)] with n hn
  apply Subtype.ext
  change (fixedPairClosedDifference (u n) v).val = 0
  rw [fixedPairClosedDifference_val]
  exact sub_eq_zero.mpr (hClass (u n) hn).symm

/-- Conditional consumer of the original relative-index predecessor at the
exact retained source and limit states. The geometric character is evaluated
on their actual closed class difference. Convergence supplies its vanishing,
so the literal limit state derivative has the prescribed source index. -/
theorem fixedPair_retainedState_index_of_original_relative_law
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
    wv.stateOperator.index = k := by
  obtain ⟨n, hn⟩ :=
    (eventually_fixedPairClosedDifference_eq_zero u v wv.nativeRegularAt hConverges).exists
  have h := hRelativeIndex n
  rw [hn, map_zero] at h
  exact (sub_eq_zero.mp h).symm.trans (hIndex n)

end FixedPair

section ActualCollaredPair

open JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.ContinuationCollaredMaslov

local instance unbrokenIndexSphereDim : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance unbrokenIndexSphereAnalytic : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance unbrokenIndexSphereSmooth : IsManifold (𝓡 2) ∞ UnitSphere :=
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

/-- The singleton specialization of original collared class conservation
and the actual relative-index formula retain every selected native witness.
The original collars, clock, signed class, full ends and common weight remain
literal. A coefficient-only class equality cannot be used in place of hClass. -/
theorem collared_retainedState_index_of_original_class_and_relative_law
    (u : ℕ → ContinuationStrip (family.data a) lower upper input output)
    (v : ContinuationStrip (family.data a) lower upper input output)
    (wu : ∀ n, RetainedNativeState (Z := Z) family δ lowerBrane upperBrane (u n))
    (wv : RetainedNativeState (Z := Z) family δ lowerBrane upperBrane v)
    (maslov : (PolygonClass.boundary (X := TopCat.of Target) Labels).ker →+ ℤ)
    (hClass : ∀ᶠ n in atTop,
      actualCollaredClass W hclock (u n) L U hLower hUpper =
        actualCollaredClass W hclock v L U hLower hUpper)
    (hRelativeIndex : ∀ n,
      (wu n).stateOperator.index - wv.stateOperator.index =
        maslov (actualCollaredClosedDifference W hclock hclock (u n) v L U
          hLower hUpper hLower hUpper rfl rfl))
    {k : ℤ} (hIndex : ∀ n, (wu n).stateOperator.index = k) :
    wv.stateOperator.index = k := by
  obtain ⟨n, hn⟩ := hClass.exists
  have hZero : actualCollaredClosedDifference W hclock hclock (u n) v L U
      hLower hUpper hLower hUpper rfl rfl = 0 := by
    apply Subtype.ext
    change (actualCollaredClosedDifference W hclock hclock (u n) v L U
      hLower hUpper hLower hUpper rfl rfl).val = 0
    rw [actualCollaredClosedDifference_val]
    exact sub_eq_zero.mpr hn
  have h := hRelativeIndex n
  rw [hZero, map_zero] at h
  exact (sub_eq_zero.mp h).symm.trans (hIndex n)

/-- The original class-conservation predecessor is allowed one further
strict refinement. Its late class equality determines the same retained
limit derivative. This proof changes no whole-square convergence statement
on the original sequence; the refinement is used only to compare one index. -/
theorem collared_retainedState_index_of_original_class_refinement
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
    {k : ℤ} (hIndex : ∀ n, (wu n).stateOperator.index = k) :
    wv.stateOperator.index = k := by
  obtain ⟨τ, _hτ, hClass⟩ := hClass
  exact collared_retainedState_index_of_original_class_and_relative_law
    W hclock L U hLower hUpper (fun n ↦ u (τ n)) v
    (fun n ↦ wu (τ n)) wv maslov hClass
    (fun n ↦ hRelativeIndex (τ n)) (fun n ↦ hIndex (τ n))

/-- An actual-collared-class neighbourhood and whole-square convergence
supply the singleton class-conservation input on the original sequence.
The neighbourhood here concerns the literal original collared class. -/
theorem collared_retainedState_index_of_original_class_neighborhood
    (u : ℕ → ContinuationStrip (family.data a) lower upper input output)
    (v : ContinuationStrip (family.data a) lower upper input output)
    (wu : ∀ n, RetainedNativeState (Z := Z) family δ lowerBrane upperBrane (u n))
    (wv : RetainedNativeState (Z := Z) family δ lowerBrane upperBrane v)
    (maslov : (PolygonClass.boundary (X := TopCat.of Target) Labels).ker →+ ℤ)
    (hClass : ∃ V : Set C(Square, Target), IsOpen V ∧ v.map ∈ V ∧
      ∀ w : ContinuationStrip (family.data a) lower upper input output,
        w.map ∈ V →
          actualCollaredClass W hclock v L U hLower hUpper =
            actualCollaredClass W hclock w L U hLower hUpper)
    (hRelativeIndex : ∀ n,
      (wu n).stateOperator.index - wv.stateOperator.index =
        maslov (actualCollaredClosedDifference W hclock hclock (u n) v L U
          hLower hUpper hLower hUpper rfl rfl))
    {k : ℤ} (hIndex : ∀ n, (wu n).stateOperator.index = k)
    (hConverges : Tendsto (fun n ↦ (u n).map) atTop (𝓝 v.map)) :
    wv.stateOperator.index = k := by
  apply collared_retainedState_index_of_original_class_and_relative_law
    W hclock L U hLower hUpper u v wu wv maslov _ hRelativeIndex hIndex
  obtain ⟨V, hV, hv, hRead⟩ := hClass
  filter_upwards [hConverges.eventually (hV.mem_nhds hv)] with n hn
  exact (hRead (u n) hn).symm

end ActualCollaredPair

end JainFirst.Unconditional.ContinuationUnbrokenConvergence
