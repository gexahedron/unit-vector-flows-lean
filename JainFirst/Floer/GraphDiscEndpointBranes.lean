module

public import JainFirst.NativeInterface.V2.Data
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.Finiteness.Prod
import all JainFirst.NativeInterface.V2.Data

/-!
# Actual finite product brane presentations

These are the literal product carriers, product intrinsic atlases and
coordinatewise embeddings used by the retained physical disc factors.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Product

variable {E₁ E₂ H₁ H₂ M₁ M₂ : Type}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [TopologicalSpace H₁] [TopologicalSpace H₂]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}

/-- The literal product of two original brane presentations. -/
def graphDiscEndpointProductBrane (B₁ : BraneData I₁ M₁) (B₂ : BraneData I₂ M₂) :
    BraneData (I₁.prod I₂) (M₁ × M₂) where
  modelSpace := B₁.modelSpace × B₂.modelSpace
  chartSpace := ModelProd B₁.chartSpace B₂.chartSpace
  model := B₁.model.prod B₂.model
  carrier := B₁.carrier × B₂.carrier
  embedding := fun y ↦ (B₁.embedding y.1, B₂.embedding y.2)

theorem graphDiscEndpointProductBrane_support (B₁ : BraneData I₁ M₁)
    (B₂ : BraneData I₂ M₂) :
    (graphDiscEndpointProductBrane B₁ B₂).support = B₁.support ×ˢ B₂.support := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨⟨y.1, rfl⟩, ⟨y.2, rfl⟩⟩
  · rintro ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩
    exact ⟨(y₁, y₂), Prod.ext hy₁ hy₂⟩

end Product

section Pi

variable {ι E H M : Type} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- The original dependent product of intrinsic carriers and atlases,
with a homogeneous physical ambient manifold. -/
def graphDiscEndpointPiBrane (B : ι → BraneData I M) :
    BraneData (ModelWithCorners.pi fun _ : ι ↦ I) (ι → M) where
  modelSpace := ∀ i, (B i).modelSpace
  chartSpace := ModelPi fun i ↦ (B i).chartSpace
  model := ModelWithCorners.pi fun i ↦ (B i).model
  carrier := ∀ i, (B i).carrier
  embedding := fun y i ↦ (B i).embedding (y i)

theorem graphDiscEndpointPiBrane_support (B : ι → BraneData I M) :
    (graphDiscEndpointPiBrane B).support = Set.pi Set.univ (fun i ↦ (B i).support) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩ i _
    exact ⟨y i, rfl⟩
  · intro hx
    choose y hy using fun i ↦ hx i (Set.mem_univ i)
    exact ⟨y, funext hy⟩

end Pi

end JainFirst.NativeInterface.V2
