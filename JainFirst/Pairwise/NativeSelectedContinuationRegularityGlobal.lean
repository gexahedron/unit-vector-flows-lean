module

public import JainFirst.Pairwise.NativeSelectedContinuationRegularityLocal
public import JainFirst.Pairwise.CobordismFixedBoundaryCountableRegularityCover
public import JainFirst.Floer.ContinuationCore
public import JainFirst.Analysis.SeparableHilbertParameters
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# One regular parameter for the full native continuation carrier

The topology used here is the original parameter times the compact-open
topology on the entire compactified physical strip map. Its second
countability is derived from the actual Hilbert parameter and target;
there is no supplied countable atlas or compactness premise.

Local exceptional sets for every native solution give one dense residual
set of parameters for all solutions. The final theorem intersects
countably many such requirements and chooses the parameter in any
prescribed nonempty open set, so a curvature-control ball can be fixed
before the one selection.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti TopologicalSpace Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationRegularity

open Floer Analysis

set_option autoImplicit false

local notation "Λ" => HilbertParameters
local notation "Square" => ChordInterval × ChordInterval

section NativeCarrier

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  (family : Λ → ContinuationData form)
  (lower upper : ChordInterval → Set M) (input output : C(ChordInterval,M))

/-- All original native continuation solutions, retaining the literal
parameter, both full end paths and the entire compactified strip map. -/
abbrev NativeCarrier :=
  {q : Λ × C(Square,M) //
    ∃ u : ContinuationStrip (family q.1) lower upper input output, u.map = q.2}

/-- The native carrier is second countable in its original topology.
The source square is compact and second countable; no choice of native
charts occurs in this derivation. -/
theorem nativeCarrier_secondCountable [SecondCountableTopology M] :
    SecondCountableTopology (NativeCarrier family lower upper input output) := by
  let : SecondCountableTopology Λ := secondCountableTopology_hilbertParameters
  let : LocallyCompactSpace ChordInterval := isClosed_Icc.locallyCompactSpace
  let : SecondCountableTopology C(Square,M) := ContinuousMap.instSecondCountableTopology
  let : SecondCountableTopology (Λ × C(Square,M)) := inferInstance
  exact (IsEmbedding.subtypeVal : IsEmbedding
    (Subtype.val : NativeCarrier family lower upper input output → Λ × C(Square,M))).secondCountableTopology

variable [SecondCountableTopology M]

/-- Global generic regularity on the full fixed-ended native carrier.
Local neighborhoods are allowed to depend on the solution. Their
countable subcover is proved using the actual carrier topology. -/
theorem exists_dense_nativeRegularParameters
    (Regular : Λ × C(Square,M) → Prop)
    (hLocal : ∀ a (u : ContinuationStrip (family a) lower upper input output),
      ∃ U : Set (NativeCarrier family lower upper input output),
        U ∈ 𝓝 (⟨(a,u.map),u,rfl⟩ : NativeCarrier family lower upper input output) ∧
        ∃ Bad : Set Λ, IsClosed Bad ∧ IsNowhereDense Bad ∧
          ∀ q ∈ U, q.val.1 ∉ Bad → Regular q.val) :
    ∃ Good : Set Λ, Dense Good ∧ IsGδ Good ∧
      ∀ a ∈ Good, ∀ u : ContinuationStrip (family a) lower upper input output,
        Regular (a,u.map) := by
  let : SecondCountableTopology (NativeCarrier family lower upper input output) :=
    nativeCarrier_secondCountable family lower upper input output
  have hCover (q : NativeCarrier family lower upper input output) :
      ∃ U ∈ 𝓝 q, ∃ Bad : Set Λ, IsClosed Bad ∧ IsNowhereDense Bad ∧
        ∀ y ∈ U, y.val.1 ∉ Bad → Regular y.val := by
    rcases q with ⟨⟨a,m⟩,u,hu⟩
    change u.map = m at hu
    have hPoint : (⟨(a,u.map),u,rfl⟩ : NativeCarrier family lower upper input output) =
        ⟨(a,m),u,hu⟩ := Subtype.ext (Prod.ext rfl hu)
    exact hPoint ▸ hLocal a u
  obtain ⟨Good,hDense,hGδ,hGood⟩ :=
    exists_cobordismFixedBoundary_denseRegularParameters_of_localCover
      (fun q : NativeCarrier family lower upper input output ↦ q.val.1)
      (fun q ↦ Regular q.val) hCover
  exact ⟨Good,hDense,hGδ,fun a ha u ↦ hGood ⟨(a,u.map),u,rfl⟩ ha⟩

/-- The good parameters form a residual set in the original Hilbert
space, with regularity on every original solution and no energy cutoff. -/
theorem residual_nativeRegularParameters
    (Regular : Λ × C(Square,M) → Prop)
    (hLocal : ∀ a (u : ContinuationStrip (family a) lower upper input output),
      ∃ U : Set (NativeCarrier family lower upper input output),
        U ∈ 𝓝 (⟨(a,u.map),u,rfl⟩ : NativeCarrier family lower upper input output) ∧
        ∃ Bad : Set Λ, IsClosed Bad ∧ IsNowhereDense Bad ∧
          ∀ q ∈ U, q.val.1 ∉ Bad → Regular q.val) :
    ∀ᶠ a in residual Λ,
      ∀ u : ContinuationStrip (family a) lower upper input output, Regular (a,u.map) := by
  obtain ⟨Good,hDense,hGδ,hGood⟩ :=
    exists_dense_nativeRegularParameters family lower upper input output Regular hLocal
  filter_upwards [residual_of_dense_Gδ hGδ hDense] with a ha
  exact hGood a ha

end NativeCarrier

/-- Countably many original endpoint/family requirements admit one
simultaneously regular parameter in any prescribed nonempty open set.
All predicates are tested at this identical parameter. -/
theorem exists_commonRegularParameter_mem_open
    {ι : Type*} [Countable ι] (Regular : ι → Λ → Prop)
    (hResidual : ∀ i, ∀ᶠ a in residual Λ, Regular i a)
    {U : Set Λ} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ a ∈ U, ∀ i, Regular i a := by
  have hAll := JainFirst.dense_residual_forall hResidual
  obtain ⟨a,ha,haU⟩ := hAll.2.exists_mem_open hU hne
  exact ⟨a,haU,ha⟩

/-- The one common parameter can be chosen in an arbitrarily small
original Hilbert ball without changing any required family or endpoint. -/
theorem exists_commonRegularParameter_mem_ball
    {ι : Type*} [Countable ι] (Regular : ι → Λ → Prop)
    (hResidual : ∀ i, ∀ᶠ a in residual Λ, Regular i a)
    (a₀ : Λ) {r : ℝ} (hr : 0 < r) :
    ∃ a ∈ Metric.ball a₀ r, ∀ i, Regular i a :=
  exists_commonRegularParameter_mem_open Regular hResidual Metric.isOpen_ball
    ⟨a₀,Metric.mem_ball_self hr⟩

end JainFirst.Pairwise.NativeSelectedContinuationRegularity
