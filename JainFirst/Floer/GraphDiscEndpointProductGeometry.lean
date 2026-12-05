module

public import JainFirst.Floer.GraphDiscEndpointGeometry
public import JainFirst.Floer.GraphDiscEndpointTangent
public import JainFirst.Floer.RoundDiscProductSection
import all JainFirst.Floer.GraphDiscEndpointGeometry
import all JainFirst.Floer.RoundDiscProductSection
import all JainFirst.Floer.RoundDiscProductTube
import all JainFirst.Floer.RoundDiscProductTangentFrame

/-!
# Physical geometry on the same literal product section

The source readers are the actual maps on the completed raw jets.  The
physical state derivative is obtained from the two manifold derivatives;
the tangent condition uses the original product brane, and one positive
constant bounds both directions of the same product frame.
-/

public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000

variable {E F H K M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ F K}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MetricSpace N] [ChartedSpace K N] [IsManifold I' ∞ N]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P

variable {P : ℂ → Submodule ℝ E} {Q : ℂ → Submodule ℝ F}
  {A : SmoothAlmostComplexStructure I M} {B : SmoothAlmostComplexStructure I' N}
  {a : ℂ → M} {b : ℂ → N} {S : Set M} {T : Set N}

local notation "G" => roundDiscProductDomainEquiv (p := p) P Q
local notation "R" => (fun z ↦ Submodule.prod (P z) (Q z))

private theorem graphDiscEndpointProductClauses
    (B₁ : BraneData I M) (B₂ : BraneData I' N)
    (hB₁ : MDifferentiable B₁.model I B₁.embedding)
    (hB₂ : MDifferentiable B₂.model I' B₂.embedding)
    (d : GraphDiscSection (p := p) P A a S)
    (e : GraphDiscSection (p := p) Q B b T)
    (hd : GraphDiscEndpointGeometry B₁ d) (he : GraphDiscEndpointGeometry B₂ e)
    (U core : Set W(R))
    (hU : U ⊆ (G) ⁻¹' (d.U ×ˢ e.U))
    (hC : core ⊆ (G) ⁻¹' (d.core ×ˢ e.core))
    (m : W(R) → ℂ → M × N)
    (frame : ∀ x z, TangentSpace (I.prod I') (m x z) ≃L[ℝ] E × F)
    (hm : m = roundDiscProductMap d.map e.map)
    (hf : HEq frame (fun x z ↦
      roundDiscProductTangentFrame (d.frame (G x).1 z) (e.frame (G x).2 z))) :
    (∀ x ∈ core, ∀ w ∈ discBoundary, ∀ v,
      frame x w v ∈ R w ↔ (graphDiscEndpointProductBrane B₁ B₂).TangentAt (m x w) v) ∧
    (∀ x ∈ core, ∀ (ξ : ℂ → E × F) (v : W(R)),
      ContDiffOn ℝ ∞ ξ closedDisc →
      (v.val : ℂ → (E × F) × (E × F) × (E × F)) =ᵐ[μ] jet ξ →
      ∀ z ∈ closedDisc,
        HasMFDerivAt 𝓘(ℝ) (I.prod I') (fun t : ℝ ↦ m (x + t • v) z) 0
          ((1 : ℝ →L[ℝ] ℝ).smulRight ((frame x z).symm (ξ z)))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ x ∈ U, ∀ z ∈ closedDisc, ∀ v,
      ‖frame x z v‖ ≤ C * ‖tangentSpaceCastModel (I.prod I') (m x z) v‖ ∧
        ‖tangentSpaceCastModel (I.prod I') (m x z) v‖ ≤ C * ‖frame x z v‖) := by
  subst m
  have hframe := eq_of_heq hf
  subst frame
  refine ⟨?_, ?_, ?_⟩
  · intro x hx w hw v
    change ((d.frame (G x).1 w v.1 ∈ P w) ∧
      (e.frame (G x).2 w v.2 ∈ Q w)) ↔ _
    exact ((hd.boundary_tangent (G x).1 (hC hx).1 w hw v.1).and
      (he.boundary_tangent (G x).2 (hC hx).2 w hw v.2)).trans
      (graphDiscEndpointProductBrane_tangentAt B₁ B₂ hB₁ hB₂ _ v).symm
  · intro x hx ξ v hξ hraw z hz
    have hr := roundDiscProduct_represented_factors v hξ hraw
    have h₁ := hd.state_variation (G x).1 (hC hx).1
      ((ContinuousLinearMap.fst ℝ E F) ∘ ξ) (G v).1
      ((ContinuousLinearMap.fst ℝ E F).contDiff.comp_contDiffOn hξ) hr.1 z hz
    have h₂ := he.state_variation (G x).2 (hC hx).2
      ((ContinuousLinearMap.snd ℝ E F) ∘ ξ) (G v).2
      ((ContinuousLinearMap.snd ℝ E F).contDiff.comp_contDiffOn hξ) hr.2 z hz
    have h := roundDiscProductPhysicalVariation
      (fun t : ℝ ↦ d.map ((G x).1 + t • (G v).1) z)
      (fun t : ℝ ↦ e.map ((G x).2 + t • (G v).2) z)
      (d.frame (G x).1 z) (e.frame (G x).2 z) (ξ z) h₁ h₂
    convert h using 1
    · funext t
      simp only [roundDiscProductMap, map_add, map_smul, Prod.fst_add, Prod.snd_add]
      rfl
    · rfl
  · obtain ⟨C₁, hC₁, h₁⟩ := hd.frame_bounds
    obtain ⟨C₂, hC₂, h₂⟩ := he.frame_bounds
    refine ⟨C₁ + C₂, add_pos hC₁ hC₂, ?_⟩
    intro x hx z hz v
    have hleft := h₁ (G x).1 (hU hx).1 z hz v.1
    have hright := h₂ (G x).2 (hU hx).2 z hz v.2
    change ‖d.frame (G x).1 z v.1‖ ≤ C₁ * ‖v.1‖ ∧
      ‖v.1‖ ≤ C₁ * ‖d.frame (G x).1 z v.1‖ at hleft
    change ‖e.frame (G x).2 z v.2‖ ≤ C₂ * ‖v.2‖ ∧
      ‖v.2‖ ≤ C₂ * ‖e.frame (G x).2 z v.2‖ at hright
    change max ‖d.frame (G x).1 z v.1‖ ‖e.frame (G x).2 z v.2‖ ≤
        (C₁ + C₂) * max ‖v.1‖ ‖v.2‖ ∧
      max ‖v.1‖ ‖v.2‖ ≤
        (C₁ + C₂) * max ‖d.frame (G x).1 z v.1‖ ‖e.frame (G x).2 z v.2‖
    constructor
    · apply max_le
      · exact hleft.1.trans (mul_le_mul (le_add_of_nonneg_right hC₂.le)
          (le_max_left _ _) (norm_nonneg _) (add_pos hC₁ hC₂).le)
      · exact hright.1.trans (mul_le_mul (le_add_of_nonneg_left hC₁.le)
          (le_max_right _ _) (norm_nonneg _) (add_pos hC₁ hC₂).le)
    · apply max_le
      · exact hleft.2.trans (mul_le_mul (le_add_of_nonneg_right hC₂.le)
          (le_max_left _ _) (norm_nonneg _) (add_pos hC₁ hC₂).le)
      · exact hright.2.trans (mul_le_mul (le_add_of_nonneg_left hC₁.le)
          (le_max_right _ _) (norm_nonneg _) (add_pos hC₁ hC₂).le)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Attach all three physical clauses to a supplied retained product
section.  Its map, frame and source readers must be the literal ones;
its residual, regularity, normalization and quotient are never reselected. -/
theorem graphDiscEndpointProductGeometry
    (B₁ : BraneData I M) (B₂ : BraneData I' N)
    (hB₁ : MDifferentiable B₁.model I B₁.embedding)
    (hB₂ : MDifferentiable B₂.model I' B₂.embedding)
    (d : GraphDiscSection (p := p) P A a S)
    (e : GraphDiscSection (p := p) Q B b T)
    (hd : GraphDiscEndpointGeometry B₁ d) (he : GraphDiscEndpointGeometry B₂ e)
    {centre : ℂ → M × N} {support : Set (M × N)}
    (D : GraphDiscSection (p := p) R (discProductStructure A B) centre support)
    (hm : D.map = roundDiscProductMap d.map e.map)
    (hf : HEq D.frame (fun x z ↦
      roundDiscProductTangentFrame (d.frame (G x).1 z) (e.frame (G x).2 z)))
    (hU : D.U ⊆ (G) ⁻¹' (d.U ×ˢ e.U))
    (hC : D.core ⊆ (G) ⁻¹' (d.core ×ˢ e.core)) :
    GraphDiscEndpointGeometry (graphDiscEndpointProductBrane B₁ B₂) D := by
  obtain ⟨ht, hv, hb⟩ := graphDiscEndpointProductClauses B₁ B₂ hB₁ hB₂ d e hd he
    D.U D.core hU hC D.map D.frame hm hf
  exact ⟨ht, hv, hb⟩

end JainFirst.NativeInterface.V2
