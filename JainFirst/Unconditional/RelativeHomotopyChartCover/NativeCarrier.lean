module

public import JainFirst.Floer.ContinuationCore
public import JainFirst.Analysis.SeparableHilbertParameters
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The original native carrier of a relative continuation family

The topology is the product of the actual geometric and perturbation
parameters with the compact-open topology on the entire compactified map.
The native solution predicate retains the supplied family, both boundary
tracks and the two complete endpoint paths. No chart is used to define this
topology, and no family or endpoint is reselected.

The perturbation type is left explicit: compact relative comparisons use
one original Hilbert parameter, while moving relative comparisons use the
product of the two original Hilbert parameters.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti TopologicalSpace Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.RelativeHomotopyChartCover

open Floer Analysis

set_option autoImplicit false

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  {CParam : Type*} [TopologicalSpace CParam]
  (family : (ℝ × CParam) → ContinuationData form)
  (lower upper : (ℝ × CParam) → ChordInterval → Set M)
  (input output : C(ChordInterval, M))

local notation "Square" => ChordInterval × ChordInterval

/-- Full native zeros, with the original joint parameters and literal map. -/
abbrev NativeCarrier :=
  {q : (ℝ × CParam) × C(Square, M) //
    ∃ u : ContinuationStrip (family q.1) (lower q.1) (upper q.1) input output,
      u.map = q.2}

/-- The positive-neck part is a subtype of the same original native carrier. -/
abbrev NativePositiveSolutions :=
  {q : NativeCarrier family lower upper input output // 0 < q.val.1.1}

/-- The retained geometric parameter, without a change of coordinates. -/
def nativeTime (q : NativeCarrier family lower upper input output) : ℝ := q.val.1.1

/-- The original perturbation parameter, including both moving directions. -/
def nativeParameter (q : NativeCarrier family lower upper input output) : CParam := q.val.1.2

/-- The complete original compactified map, without a quotient or translation. -/
def nativeMap (q : NativeCarrier family lower upper input output) : C(Square, M) := q.val.2

theorem continuous_nativeTime :
    Continuous (nativeTime family lower upper input output) :=
  continuous_fst.comp (continuous_fst.comp continuous_subtype_val)

theorem continuous_nativeParameter :
    Continuous (nativeParameter family lower upper input output) :=
  continuous_snd.comp (continuous_fst.comp continuous_subtype_val)

theorem continuous_nativeMap :
    Continuous (nativeMap family lower upper input output) :=
  continuous_snd.comp continuous_subtype_val

/-- Positive geometric parameter is open in the native carrier's original
topology; zero neck is not represented by this open restriction. -/
theorem isOpen_positiveNativeCarrier :
    IsOpen {q : NativeCarrier family lower upper input output | 0 < q.val.1.1} :=
  isOpen_Ioi.preimage (continuous_nativeTime family lower upper input output)

/-- Compactness of the source square and the actual parameter topology
give second countability before any native zero charts have been chosen. -/
theorem nativeCarrier_secondCountable
    [SecondCountableTopology CParam] [SecondCountableTopology M] :
    SecondCountableTopology (NativeCarrier family lower upper input output) := by
  let : LocallyCompactSpace ChordInterval := isClosed_Icc.locallyCompactSpace
  let : SecondCountableTopology C(Square, M) := ContinuousMap.instSecondCountableTopology
  let : SecondCountableTopology ((ℝ × CParam) × C(Square, M)) := inferInstance
  exact (IsEmbedding.subtypeVal : IsEmbedding
    (Subtype.val : NativeCarrier family lower upper input output →
      (ℝ × CParam) × C(Square, M))).secondCountableTopology

theorem positiveNativeCarrier_secondCountable
    [SecondCountableTopology CParam] [SecondCountableTopology M] :
    SecondCountableTopology (NativePositiveSolutions family lower upper input output) := by
  let : SecondCountableTopology (NativeCarrier family lower upper input output) :=
    nativeCarrier_secondCountable family lower upper input output
  exact (IsEmbedding.subtypeVal : IsEmbedding
    (Subtype.val : NativePositiveSolutions family lower upper input output →
      NativeCarrier family lower upper input output)).secondCountableTopology

/-- A solution enters the carrier with its original parameter and map. -/
def nativePoint (p : ℝ × CParam)
    (u : ContinuationStrip (family p) (lower p) (upper p) input output) :
    NativeCarrier family lower upper input output := ⟨(p, u.map), u, rfl⟩

omit [TopologicalSpace CParam] in
@[simp] theorem nativePoint_time (p : ℝ × CParam)
    (u : ContinuationStrip (family p) (lower p) (upper p) input output) :
    nativeTime family lower upper input output
      (nativePoint family lower upper input output p u) = p.1 := rfl

omit [TopologicalSpace CParam] in
@[simp] theorem nativePoint_parameter (p : ℝ × CParam)
    (u : ContinuationStrip (family p) (lower p) (upper p) input output) :
    nativeParameter family lower upper input output
      (nativePoint family lower upper input output p u) = p.2 := rfl

omit [TopologicalSpace CParam] in
@[simp] theorem nativePoint_map (p : ℝ × CParam)
    (u : ContinuationStrip (family p) (lower p) (upper p) input output) :
    nativeMap family lower upper input output
      (nativePoint family lower upper input output p u) = u.map := rfl

end JainFirst.Unconditional.RelativeHomotopyChartCover
