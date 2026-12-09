module

public import JainFirst.Floer.V4.PairExistence.RoundGraphNormalizedEndModel

/-!
# The end-model weight condition (pair-level input of package C2)

`EndModelWeight G φ δ`: at the single weight `δ`, every height chord has a normalized chart `ψ`
centred at its start, with a constant transverse strip model `c` (the two Lagrangian images, the
centred principal structure of `J₀`) whose constant strip operator is invertible at weight `δ`.
This is exactly the conclusion of `V4.exists_roundGraphHeight_uniform_normalizedEndModels` at one
weight; `exists_endModelWeight` gives one threshold below which it holds.

The end models of the centre derivative (`Centre/SelectedEndModels.lean`) need it at the selected
weight `δ⋆` (`selectedWeight G φ`). This module imports no `Polygon/Spec` file, so the owner of the
selection of `δ⋆` can import it and add `exists_endModelWeight`'s threshold to the minimum.
-/

public noncomputable section

open Manifold Set TauCeti
open JainFirst.Floer JainFirst.Native.StripAnalysis
open scoped ContDiff ENNReal Manifold

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Centre

open JainFirst.Floer.V4
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **The end-model weight condition at `δ`.** -/
@[expose] def EndModelWeight (δ : ℝ) : Prop :=
  ∀ (X Y : Option V2.Label)
    (g : HamiltonianChord (roundGraphHeightPairData G φ X Y) (V2.decoratedLabels G X)
      (V2.decoratedLabels G Y)),
    ∃ (ψ : PartialDiffeomorph (sphereProductModel (Dart E))
        𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) (Dart E → UnitSphere)
        (Dart E → EuclideanSpace ℝ (Fin 2)) ∞)
      (_ : g.val chordStart ∈ ψ.source) (c : StripTransverseModel (Dart E → EuclideanSpace ℝ (Fin 2))),
      ψ (g.val chordStart) = 0 ∧
      ψ.toOpenPartialHomeomorph.IsImage (V2.decoratedLabels G X) c.lowerPlane ∧
      ψ.toOpenPartialHomeomorph.IsImage
        (chordFlow (roundGraphHeightPairData G φ X Y) 0 1 ⁻¹' V2.decoratedLabels G Y)
        c.upperPlane ∧
      (potentialProductStructure (Dart E)).chartPushforward ψ.toOpenPartialHomeomorph 0 =
        c.principal 0 ∧
      (stripConstantPrincipal (c.principal 0) δ c.planes 4).IsInvertible

/-- One positive threshold below which the end-model weight condition holds. -/
theorem exists_endModelWeight :
    ∃ ε > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < ε → EndModelWeight G φ δ := by
  obtain ⟨ε, hε, h⟩ := exists_roundGraphHeight_uniform_normalizedEndModels G φ
  refine ⟨ε, hε, fun δ hδ hδε X Y g ↦ ?_⟩
  obtain ⟨ψ, hx, c, hzero, -, hL, hU, hC, hInv⟩ := h X Y g
  exact ⟨ψ, hx, c, hzero, hL, hU, hC, hInv δ (by rw [abs_of_pos hδ]; exact hδε)⟩

/-- **The end-model weight condition with an interval of invertibility** (node `cap-degree`): the
clauses of `EndModelWeight G φ δ` and, as last component, invertibility of the same constant model on
`|ν| < ε` for some `ε > δ` (the interval of `exists_roundGraphHeight_uniform_normalizedEndModels`).
Floer's strip index theorem (`exists_index_stripEuclidean_of_movingBoundary`) needs this interval at
the ends of a strip; invertibility at the single weight `δ` does not give it without spectral theory. -/
@[expose] def EndModelWeightInterval (δ : ℝ) : Prop :=
  ∀ (X Y : Option V2.Label)
    (g : HamiltonianChord (roundGraphHeightPairData G φ X Y) (V2.decoratedLabels G X)
      (V2.decoratedLabels G Y)),
    ∃ (ψ : PartialDiffeomorph (sphereProductModel (Dart E))
        𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) (Dart E → UnitSphere)
        (Dart E → EuclideanSpace ℝ (Fin 2)) ∞)
      (_ : g.val chordStart ∈ ψ.source) (c : StripTransverseModel (Dart E → EuclideanSpace ℝ (Fin 2))),
      ψ (g.val chordStart) = 0 ∧
      ψ.toOpenPartialHomeomorph.IsImage (V2.decoratedLabels G X) c.lowerPlane ∧
      ψ.toOpenPartialHomeomorph.IsImage
        (chordFlow (roundGraphHeightPairData G φ X Y) 0 1 ⁻¹' V2.decoratedLabels G Y)
        c.upperPlane ∧
      (potentialProductStructure (Dart E)).chartPushforward ψ.toOpenPartialHomeomorph 0 =
        c.principal 0 ∧
      (stripConstantPrincipal (c.principal 0) δ c.planes 4).IsInvertible ∧
      ∃ ε > δ, ∀ ν : ℝ, |ν| < ε → (stripConstantPrincipal (c.principal 0) ν c.planes 4).IsInvertible

/-- The interval condition implies the single-weight condition. -/
theorem EndModelWeightInterval.toEndModelWeight {δ : ℝ} (h : EndModelWeightInterval G φ δ) :
    EndModelWeight G φ δ := fun X Y g ↦ by
  obtain ⟨ψ, hx, c, hzero, hL, hU, hC, hInv, -⟩ := h X Y g
  exact ⟨ψ, hx, c, hzero, hL, hU, hC, hInv⟩

end JainFirst.Unconditional.Polygon.Centre
