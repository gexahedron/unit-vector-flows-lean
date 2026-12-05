module

public import JainFirst.Floer.RoundDiscProductStateVariation
public import JainFirst.Floer.GraphRegroupingPhysicalProduct
public import JainFirst.Floer.GraphConstantDiscMarkedPair
import all JainFirst.Floer.GraphConstantDiscMarkedPair
import all JainFirst.Floer.GraphConstantDiscMarkedSection
import all JainFirst.Floer.RoundDiscProductDomain
import all JainFirst.Floer.RoundDiscProductRawCoordinates
import all JainFirst.Floer.RoundDiscProductTangentFrame
import all JainFirst.Floer.RoundDiscProductTube
import all JainFirst.Floer.RoundDiscRawLinearCoordinates
import all JainFirst.NativeInterface.V2.Data

/-! Physical geometry of the EXACT retained constant pair marked section.
The actual factors, map, frame, completion and marked chart remain unchanged. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E F H K M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ F K}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MetricSpace N] [ChartedSpace K N] [IsManifold I' ∞ N]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P

variable (P : Submodule ℝ E) (Q : Submodule ℝ F)
  (A : SmoothAlmostComplexStructure I M) (B : SmoothAlmostComplexStructure I' N)
  (a : M) (b : N) (S : Set M) (T : Set N) (k l : ℤ)
  (b₀ : BraneData I M) (b₁ : BraneData I' N)
  (d : GraphConstantDiscMarkedSection (p := p) P A a S k)
  (e : GraphConstantDiscMarkedSection (p := p) Q B b T l)

local notation "G" => roundDiscProductDomainEquiv (p := p) (fun _ : ℂ ↦ P) (fun _ : ℂ ↦ Q)
local notation "D" => graphConstantDiscPairMarkedSection P Q A B a b S T k l d e

/-- The actual common core projects to both SAME retained factor cores. -/
theorem graphRegroupingConstantPair_factor_core_mem
    (x : W(fun _ : ℂ ↦ P.prod Q)) (hx : x ∈ (D).core) :
    (G x).1 ∈ d.core ∧ (G x).2 ∈ e.core := by
  let ht := exists_roundDiscProduct_tubularRealization d.open_U e.open_U d.zero_core e.zero_core
    d.core_subset e.core_subset d.core_dense e.core_dense d.tube e.tube
  obtain ⟨hU,h0,hC,hD,hUi,hCi,hT⟩ := ht.choose_spec.choose_spec
  change x ∈ ht.choose_spec.choose at hx
  exact hCi hx

/-- The exact common neighbourhood projects to the SAME factor neighbourhoods. -/
theorem graphRegroupingConstantPair_factor_mem
    (x : W(fun _ : ℂ ↦ P.prod Q)) (hx : x ∈ (D).U) :
    (G x).1 ∈ d.U ∧ (G x).2 ∈ e.U := by
  let ht := exists_roundDiscProduct_tubularRealization d.open_U e.open_U d.zero_core e.zero_core
    d.core_subset e.core_subset d.core_dense e.core_dense d.tube e.tube
  obtain ⟨hU,h0,hC,hD,hUi,hCi,hT⟩ := ht.choose_spec.choose_spec
  change x ∈ ht.choose at hx
  exact hUi hx

variable
  (hd : GraphRegroupingPhysicalClauses b₀ d.toGraphDiscRegularSection.toGraphDiscSection)
  (he : GraphRegroupingPhysicalClauses b₁ e.toGraphDiscRegularSection.toGraphDiscSection)

include hd he

/-- True tangent recognition in the exact constant pair frame. -/
theorem graphRegroupingConstantPair_boundary_tangent
    (x : W(fun _ : ℂ ↦ P.prod Q)) (hx : x ∈ (D).core)
    (w : ℂ) (hw : w ∈ discBoundary) (v : TangentSpace (I.prod I') ((D).map x w)) :
    (D).frame x w v ∈ P.prod Q ↔
      b₀.TangentAt (d.map (G x).1 w) v.1 ∧ b₁.TangentAt (e.map (G x).2 w) v.2 := by
  obtain ⟨hxd,hxe⟩ := graphRegroupingConstantPair_factor_core_mem P Q A B a b S T k l d e x hx
  change (d.frame (G x).1 w v.1 ∈ P ∧ e.frame (G x).2 w v.2 ∈ Q) ↔ _
  exact and_congr (hd.boundary_tangent (G x).1 hxd w hw v.1)
    (he.boundary_tangent (G x).2 hxe w hw v.2)

/-- The represented product state derivative uses the same product frame. -/
theorem graphRegroupingConstantPair_state_variation
    (x : W(fun _ : ℂ ↦ P.prod Q)) (hx : x ∈ (D).core)
    (ξ : ℂ → E × F) (v : W(fun _ : ℂ ↦ P.prod Q))
    (hξ : ContDiffOn ℝ ∞ ξ closedDisc)
    (hraw : (v.val : ℂ → (E × F) × (E × F) × (E × F)) =ᵐ[μ] jet ξ)
    (z : ℂ) (hz : z ∈ closedDisc) :
    HasMFDerivAt 𝓘(ℝ) (I.prod I') (fun t : ℝ ↦ (D).map (x + t • v) z) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (((D).frame x z).symm (ξ z))) := by
  obtain ⟨hxd,hxe⟩ := graphRegroupingConstantPair_factor_core_mem P Q A B a b S T k l d e x hx
  obtain ⟨hvd,hve⟩ := graphRegroupingProduct_represented (fun _ : ℂ ↦ P) (fun _ : ℂ ↦ Q) v hξ hraw
  have hleft := hd.state_variation (G x).1 hxd (fun w ↦ (ξ w).1) (G v).1
    ((ContinuousLinearMap.fst ℝ E F).contDiff.comp_contDiffOn hξ) hvd z hz
  have hright := he.state_variation (G x).2 hxe (fun w ↦ (ξ w).2) (G v).2
    ((ContinuousLinearMap.snd ℝ E F).contDiff.comp_contDiffOn hξ) hve z hz
  change HasMFDerivAt 𝓘(ℝ) (I.prod I')
    (fun t : ℝ ↦ roundDiscProductMap d.map e.map (x + t • v) z) 0
    ((1 : ℝ →L[ℝ] ℝ).smulRight
      ((roundDiscProductTangentFrame (d.frame (G x).1 z) (e.frame (G x).2 z)).symm (ξ z)))
  exact roundDiscProductStateVariation d.map e.map x v z (ξ z)
    (d.frame (G x).1 z) (e.frame (G x).2 z) hleft hright

/-- One positive constant bounds the same product frame and its inverse. -/
theorem graphRegroupingConstantPair_frame_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ (D).U, ∀ z ∈ closedDisc, ∀ v,
      ‖(D).frame x z v‖ ≤ C * ‖tangentSpaceCastModel (I.prod I') ((D).map x z) v‖ ∧
      ‖tangentSpaceCastModel (I.prod I') ((D).map x z) v‖ ≤ C * ‖(D).frame x z v‖ := by
  obtain ⟨C,hC,hCd⟩ := hd.frame_bounds
  obtain ⟨C',hC',hCe⟩ := he.frame_bounds
  let C₀ := max C C'
  have hC₀ : 0 < C₀ := hC.trans_le (le_max_left _ _)
  refine ⟨C₀,hC₀,fun x hx z hz v ↦ ?_⟩
  obtain ⟨hxd,hxe⟩ := graphRegroupingConstantPair_factor_mem P Q A B a b S T k l d e x hx
  have h₀ := hCd (G x).1 hxd z hz v.1
  have h₁ := hCe (G x).2 hxe z hz v.2
  change max ‖d.frame (G x).1 z v.1‖ ‖e.frame (G x).2 z v.2‖ ≤
      C₀ * max ‖v.1‖ ‖v.2‖ ∧
    max ‖v.1‖ ‖v.2‖ ≤ C₀ * max ‖d.frame (G x).1 z v.1‖ ‖e.frame (G x).2 z v.2‖
  constructor
  · apply max_le
    · exact h₀.1.trans ((mul_le_mul_of_nonneg_right (le_max_left C C') (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hC₀.le))
    · exact h₁.1.trans ((mul_le_mul_of_nonneg_right (le_max_right C C') (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hC₀.le))
  · apply max_le
    · exact h₀.2.trans ((mul_le_mul_of_nonneg_right (le_max_left C C') (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hC₀.le))
    · exact h₁.2.trans ((mul_le_mul_of_nonneg_right (le_max_right C C') (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hC₀.le))

/-- All three physical clauses hold for the EXACT constant pair section and
its genuine product brane presentation. -/
theorem graphRegroupingConstantPair_physicalClauses
    (h₀ : ContMDiff b₀.model I ∞ b₀.embedding)
    (h₁ : ContMDiff b₁.model I' ∞ b₁.embedding) :
    GraphRegroupingPhysicalClauses (graphRegroupingProductBrane b₀ b₁)
      (D).toGraphDiscRegularSection.toGraphDiscSection := by
  refine ⟨?_,?_,?_⟩
  · intro x hx w hw v
    exact (graphRegroupingConstantPair_boundary_tangent P Q A B a b S T k l
      b₀ b₁ d e hd he x hx w hw v).trans
      (graphRegroupingProductBrane_tangentAt b₀ b₁ h₀ h₁ ((D).map x w) v).symm
  · exact graphRegroupingConstantPair_state_variation P Q A B a b S T k l
      b₀ b₁ d e hd he
  · exact graphRegroupingConstantPair_frame_bounds P Q A B a b S T k l
      b₀ b₁ d e hd he


end JainFirst.NativeInterface.V2
