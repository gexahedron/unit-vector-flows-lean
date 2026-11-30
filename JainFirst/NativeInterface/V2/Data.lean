module

public import JainFirst.NativeInterface.Data
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Basic

/-!
# V2 geometric presentations

V1 map: all declarations of `NativeInterface.Data` are unchanged, re-exported.
`BraneData` adds manifold presentations so V2 never accepts an arbitrary tangent field.
It stores mathematical data only; smoothness, embeddedness and Lagrangian conditions
are propositions to prove, rather than theorem fields of an assumed theory.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A finite-dimensional manifold and its proposed embedding into the ambient target. -/
structure BraneData (I : ModelWithCorners ℝ E H) (M : Type) where
  /-- Actual model vector space. -/
  modelSpace : Type
  /-- Norm and real scalar multiplication of the model. -/
  [normedGroup : NormedAddCommGroup modelSpace]
  /-- Real scalar multiplication of the model. -/
  [normedSpace : NormedSpace ℝ modelSpace]
  /-- Brane models are finite-dimensional. -/
  [finiteDimension : FiniteDimensional ℝ modelSpace]
  /-- Chart target with its topology. -/
  chartSpace : Type
  /-- Topology of the chart target. -/
  [chartTopology : TopologicalSpace chartSpace]
  /-- The actual model with corners. -/
  model : ModelWithCorners ℝ modelSpace chartSpace
  /-- Source of the proposed parametrization. -/
  carrier : Type
  /-- The source topology. -/
  [topology : TopologicalSpace carrier]
  /-- Actual smooth coordinate charts on the source. -/
  [charts : ChartedSpace chartSpace carrier]
  /-- The proposed embedding. -/
  embedding : carrier → M

attribute [instance] BraneData.normedGroup BraneData.normedSpace BraneData.finiteDimension
  BraneData.chartTopology BraneData.topology BraneData.charts

/-- The actual subset specified by a brane presentation. -/
def BraneData.support (b : BraneData I M) : Set M := range b.embedding

/-- Actual tangent image at a point of the source. -/
def BraneData.tangent (b : BraneData I M) (x : b.carrier) :
    Submodule ℝ (TangentSpace I (b.embedding x)) :=
  (mfderiv b.model I b.embedding x).range

/-- Smooth compact embedded Lagrangian realization of this particular support. -/
def BraneData.Valid {form : SmoothTwoForm I M} (hform : form.IsNondegenerate)
    (b : BraneData I M) : Prop :=
  IsManifold b.model ∞ b.carrier ∧
    hform.IsLagrangianEmbedding b.model b.embedding ∧ IsCompact b.support

/-- A tangent vector lies in the brane tangent at its actual image point.
The transport is equality transport in the tangent fibre, not an arbitrary frame. -/
def BraneData.TangentAt (b : BraneData I M) (x : M) (v : TangentSpace I x) : Prop :=
  ∃ y : b.carrier, ∃ _h : b.embedding y = x,
    v ∈ (b.tangent y).map (tangentSpaceCast I (b.embedding y) x).toLinearMap

end JainFirst.NativeInterface.V2
