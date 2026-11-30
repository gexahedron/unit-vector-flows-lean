module

public import JainFirst.Floer.V4.PairExistence.RoundGraphBoundaryAdaptedChart
import all JainFirst.Floer.V4.PairExistence.RoundGraphBoundaryAdaptedChart
import all JainFirst.Floer.V4.PairExistence.RoundGraphNativePairs

/-! A fixed compatible target structure gives actual adapted coordinates
along every labelled graph brane. -/

public noncomputable section

open Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

open NativeInterface NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D

theorem exists_graphBrane_adaptedChart_of_compatible
    (J : SmoothAlmostComplexStructure Iₛ P) (hJ : (σ).Compatible J)
    (X : V2.Label) (y : P) (hy : y ∈ (graphBranes G φ X).support) :
    ∃ ψ : PartialDiffeomorph Iₛ
        𝓘(ℝ, (graphBranes G φ X).modelSpace × (graphBranes G φ X).modelSpace) P
        ((graphBranes G φ X).modelSpace × (graphBranes G φ X).modelSpace) ∞,
      y ∈ ψ.source ∧ IsAdaptedChart (J.toContMDiff (⊤ : ℕ∞))
        (graphBranes G φ X).support ψ.toOpenPartialHomeomorph := by
  let B := graphBranes G φ X
  let J₀ := J.toContMDiff (⊤ : ℕ∞)
  have hB := graphBranes_valid G φ X
  let : IsManifold B.model ∞ B.carrier := hB.1
  let : B.model.Boundaryless := graphBrane_model_boundaryless G φ X
  have hTR : IsTotallyRealEmbedding B.model Iₛ ∞ J₀.almostComplexStructureAt B.embedding := by
    apply hB.2.1.isTotallyRealEmbedding_of_finrank (graphBranes_half_dimension G φ X)
    intro x v hv
    simpa only [J₀, ContMDiffAlmostComplexStructure.almostComplexStructureAt_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply, SmoothAlmostComplexStructure.toContMDiff_apply] using
      (hJ.isNondegenerate.tames_iff.mp hJ.tames) (B.embedding x) v hv
  obtain ⟨x,hx⟩ := hy
  obtain ⟨ψ,e,he,ht,hi,hm,hsrc,had⟩ := hTR.exists_adaptedChart (by simp) (by simp) x
  let c : PartialDiffeomorph Iₛ 𝓘(ℝ, B.modelSpace × B.modelSpace) P (B.modelSpace × B.modelSpace) ∞ :=
    {ψ with contMDiffOn_toFun := had.contMDiffOn, contMDiffOn_invFun := had.contMDiffOn_symm}
  exact ⟨c,hx ▸ hm,had⟩

end JainFirst.Floer.V4
