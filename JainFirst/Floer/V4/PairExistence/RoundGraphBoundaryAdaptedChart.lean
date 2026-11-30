module

public import JainFirst.Floer.V4.PairExistence.RoundGraphNativePairs
public import TauCeti.Geometry.Manifold.Complex.TotallyReal.AdaptedChart
import all JainFirst.Floer.V4.PairExistence.RoundGraphNativePairs
import all JainFirst.NativeInterface.Data
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Adapted boundary charts for the actual compatible graph pair

At a fixed boundary time, the genuine target structure is smooth and
compatible. Its action on the actual graph brane gives a smooth adapted
chart whose real trace and standard structure support boundary reflection.
-/

public noncomputable section

open Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

open Floer NativeInterface NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2750000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D

private theorem graphBrane_model_boundaryless (X : V2.Label) :
    (graphBranes G φ X).model.Boundaryless := by
  cases X <;> dsimp [graphBranes] <;> infer_instance

/-- At every point of an actual graph brane, the frozen true structure at
the given time has a smooth native adapted chart. Its `IsAdaptedChart`
certificate gives exact straightening of the brane and the standard
complex structure along its entire real slice. -/
theorem exists_roundGraphBoundary_adaptedChart (A : PairData (form := σ))
    (X : V2.Label) (t : ℝ) (y : P) (hy : y ∈ (graphBranes G φ X).support) :
    ∃ ψ : PartialDiffeomorph Iₛ
        𝓘(ℝ, (graphBranes G φ X).modelSpace × (graphBranes G φ X).modelSpace) P
        ((graphBranes G φ X).modelSpace × (graphBranes G φ X).modelSpace) ∞,
      y ∈ ψ.source ∧ IsAdaptedChart (A.complexStructure.freeze t)
        (graphBranes G φ X).support ψ.toOpenPartialHomeomorph := by
  let B := graphBranes G φ X
  let J := A.complexStructure.freeze t
  have hB := graphBranes_valid G φ X
  let : IsManifold B.model ∞ B.carrier := hB.1
  let : B.model.Boundaryless := graphBrane_model_boundaryless G φ X
  have hLag := hB.2.1
  have hTR : IsTotallyRealEmbedding B.model Iₛ ∞ J.almostComplexStructureAt B.embedding := by
    apply hLag.isTotallyRealEmbedding_of_finrank (graphBranes_half_dimension G φ X)
    intro x v hv
    rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
      ContMDiffAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
    have hF : (J.toEndomorphism (B.embedding x)).toLinearMap v =
        A.complexStructure.tangentEndomorphism (t, B.embedding x) v :=
      A.complexStructure.freeze_apply t (B.embedding x) v
    change (0 : ℝ) < (σ).eval₂ (B.embedding x) v ((J.toEndomorphism (B.embedding x)).toLinearMap v)
    rw [hF]
    exact A.tame t (B.embedding x) v hv
  obtain ⟨x, hx⟩ := hy
  obtain ⟨ψ, e, he, ht, hinv, hmem, hsrc, had⟩ :=
    hTR.exists_adaptedChart (by simp) (by simp) x
  let c : PartialDiffeomorph Iₛ 𝓘(ℝ, B.modelSpace × B.modelSpace) P (B.modelSpace × B.modelSpace) ∞ :=
    { ψ with contMDiffOn_toFun := had.contMDiffOn
             contMDiffOn_invFun := had.contMDiffOn_symm }
  exact ⟨c, hx ▸ hmem, had⟩

end JainFirst.Floer.V4
