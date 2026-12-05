module

public import JainFirst.Floer.RoundDiscProductStateVariation
public import JainFirst.Floer.GraphRegroupingPhysicalClauses
public import JainFirst.Floer.GraphDiscPhysicalOrbitProductSection
import all JainFirst.Floer.GraphRegroupingPhysicalClauses
import all JainFirst.Floer.GraphDiscPhysicalOrbitProductSection
import all JainFirst.Floer.RoundDiscProductDomain
import all JainFirst.Floer.RoundDiscProductRawCoordinates
import all JainFirst.Floer.RoundDiscProductTangentFrame
import all JainFirst.Floer.RoundDiscProductTube
import all JainFirst.Floer.GraphDiscPiSlicedRegularity
import all JainFirst.Floer.GraphDiscRightSliceNormalization
import all JainFirst.Floer.GraphDiscSliceNormalization
import all JainFirst.Floer.RoundDiscRawLinearCoordinates
import all JainFirst.NativeInterface.V2.Data

/-! Physical geometry of the SAME literal product section.  No new
factor section, tube, frame, residual, full derivative or slice is selected. -/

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

/-- The actual product presentation, with its genuine product embedding. -/
def graphRegroupingProductBrane (b : BraneData I M) (c : BraneData I' N) :
    BraneData (I.prod I') (M × N) where
  modelSpace := b.modelSpace × c.modelSpace
  chartSpace := ModelProd b.chartSpace c.chartSpace
  model := b.model.prod c.model
  carrier := b.carrier × c.carrier
  embedding := Prod.map b.embedding c.embedding

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The literal product presentation is smoothly embedded whenever its
two given factor presentations are smoothly embedded. -/
theorem graphRegroupingProductBrane_isSmoothEmbedding
    (b : BraneData I M) (c : BraneData I' N)
    [IsManifold b.model ∞ b.carrier] [IsManifold c.model ∞ c.carrier]
    (hb : IsSmoothEmbedding b.model I ∞ b.embedding)
    (hc : IsSmoothEmbedding c.model I' ∞ c.embedding) :
    IsSmoothEmbedding (graphRegroupingProductBrane b c).model (I.prod I') ∞
      (graphRegroupingProductBrane b c).embedding :=
  hb.prodMap hc

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MetricSpace N] [ChartedSpace K N] [IsManifold I' ∞ N] in
@[simp] theorem graphRegroupingProductBrane_support (b : BraneData I M) (c : BraneData I' N) :
    (graphRegroupingProductBrane b c).support = b.support ×ˢ c.support := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨⟨y.1,rfl⟩,⟨y.2,rfl⟩⟩
  · rintro ⟨⟨y,hy⟩,⟨z,hz⟩⟩
    exact ⟨(y,z),Prod.ext hy hz⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A direct range readout, retaining the actual base-point equality. -/
theorem graphRegrouping_tangentAt_iff (b : BraneData I M) (x : M)
    (v : TangentSpace I x) :
    b.TangentAt x v ↔ ∃ y : b.carrier, b.embedding y = x ∧
      ∃ w : TangentSpace b.model y, mfderiv b.model I b.embedding y w = v := by
  constructor
  · rintro ⟨y,hy,hv⟩
    rcases hv with ⟨w,⟨a,ha⟩,hw⟩
    refine ⟨y,hy,a,?_⟩
    change mfderiv b.model I b.embedding y a = w at ha
    change w = v at hw
    exact ha.trans hw
  · rintro ⟨y,hy,w,hw⟩
    exact ⟨y,hy,⟨mfderiv b.model I b.embedding y w,⟨w,rfl⟩,hw⟩⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [IsManifold I ∞ M] [IsManifold I' ∞ N] in
/-- The product's actual tangent predicate is exactly the two genuine
factor predicates, derived from the product embedding differential. -/
theorem graphRegroupingProductBrane_tangentAt
    (b : BraneData I M) (c : BraneData I' N)
    (hb : ContMDiff b.model I ∞ b.embedding)
    (hc : ContMDiff c.model I' ∞ c.embedding)
    (x : M × N) (v : TangentSpace (I.prod I') x) :
    (graphRegroupingProductBrane b c).TangentAt x v ↔
      b.TangentAt x.1 v.1 ∧ c.TangentAt x.2 v.2 := by
  rw [graphRegrouping_tangentAt_iff,graphRegrouping_tangentAt_iff,
    graphRegrouping_tangentAt_iff]
  have hd (y : b.carrier × c.carrier) (w : TangentSpace (b.model.prod c.model) y) :
      mfderiv (b.model.prod c.model) (I.prod I') (Prod.map b.embedding c.embedding) y w =
        (mfderiv b.model I b.embedding y.1 w.1,
          mfderiv c.model I' c.embedding y.2 w.2) := by
    rw [mfderiv_prodMap (hb.mdifferentiable (by simp) y.1)
      (hc.mdifferentiable (by simp) y.2)]
    rfl
  constructor
  · rintro ⟨y,hy,w,hw⟩
    change Prod.map b.embedding c.embedding y = x at hy
    change mfderiv (b.model.prod c.model) (I.prod I')
      (Prod.map b.embedding c.embedding) y w = v at hw
    rw [hd] at hw
    exact ⟨⟨y.1,congrArg Prod.fst hy,w.1,congrArg Prod.fst hw⟩,
      ⟨y.2,congrArg Prod.snd hy,w.2,congrArg Prod.snd hw⟩⟩
  · rintro ⟨⟨y,hy,w,hw⟩,⟨z,hz,a,ha⟩⟩
    refine ⟨(y,z),Prod.ext hy hz,(w,a),?_⟩
    change mfderiv (b.model.prod c.model) (I.prod I')
      (Prod.map b.embedding c.embedding) (y,z) (w,a) = v
    rw [hd]
    exact Prod.ext hw ha

section Product

variable (P : ℂ → Submodule ℝ E) (Q : ℂ → Submodule ℝ F)
  (A : SmoothAlmostComplexStructure I M) (B : SmoothAlmostComplexStructure I' N)
  (a : ℂ → M) (b : ℂ → N) (S : Set M) (T : Set N) (k l : ℤ)
  (d : GraphDiscRegularSection (p := p) P A a S k)
  (e : GraphDiscRegularSection (p := p) Q B b T l)
  (nrm : GraphDiscSliceNormalization (roundDiscProductDerivative d.linearization e.linearization))
  (hnrm : ∀ j : Fin 2,
    GraphDiscPhysicalOrbit P (d.map 0) (d.frame 0)
      ((roundDiscProductDomainEquiv P Q) (graphDiscNormalizationOrbit nrm j)).1 (graphDiscMarkedSource j) ∧
    GraphDiscPhysicalOrbit Q (e.map 0) (e.frame 0)
      ((roundDiscProductDomainEquiv P Q) (graphDiscNormalizationOrbit nrm j)).2 (graphDiscMarkedSource j))

local notation "G" => roundDiscProductDomainEquiv (p := p) P Q
local notation "D" => graphDiscProductPhysicalSlicedSection P Q A B a b S T k l d e nrm hnrm

/-- The actual chosen product core projects to both SAME factor cores. -/
theorem graphRegroupingProduct_factor_core_mem (x : W(fun z ↦ (P z).prod (Q z)))
    (hx : x ∈ (D).core) : (G x).1 ∈ d.core ∧ (G x).2 ∈ e.core := by
  let ht := exists_roundDiscProduct_tubularRealization d.open_U e.open_U d.zero_core e.zero_core
    d.core_subset e.core_subset d.core_dense e.core_dense d.tube e.tube
  obtain ⟨hU,h0,hC,hD,hUi,hCi,hT⟩ := ht.choose_spec.choose_spec
  change x ∈ ht.choose_spec.choose at hx
  exact hCi hx

/-- The product's chosen neighbourhood projects to the SAME factor neighbourhoods. -/
theorem graphRegroupingProduct_factor_mem (x : W(fun z ↦ (P z).prod (Q z)))
    (hx : x ∈ (D).U) : (G x).1 ∈ d.U ∧ (G x).2 ∈ e.U := by
  let ht := exists_roundDiscProduct_tubularRealization d.open_U e.open_U d.zero_core e.zero_core
    d.core_subset e.core_subset d.core_dense e.core_dense d.tube e.tube
  obtain ⟨hU,h0,hC,hD,hUi,hCi,hT⟩ := ht.choose_spec.choose_spec
  change x ∈ ht.choose at hx
  exact hUi hx

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- A represented product raw jet reads the two literal factor raw jets. -/
theorem graphRegroupingProduct_represented (v : W(fun z ↦ (P z).prod (Q z)))
    {ξ : ℂ → E × F} (hξ : ContDiffOn ℝ ∞ ξ closedDisc)
    (hraw : (v.val : ℂ → (E × F) × (E × F) × (E × F)) =ᵐ[μ] jet ξ) :
    (((G v).1).val : ℂ → E × E × E) =ᵐ[μ] jet (fun z ↦ (ξ z).1) ∧
      (((G v).2).val : ℂ → F × F × F) =ᵐ[μ] jet (fun z ↦ (ξ z).2) := by
  have hp := roundDiscProductDomainEquiv_val P Q v
  have hfst : ((G v).1).val = compactDiscRawSlotMapLp (ContinuousLinearMap.fst ℝ E F) v.val :=
    congrArg Prod.fst hp
  have hsnd : ((G v).2).val = compactDiscRawSlotMapLp (ContinuousLinearMap.snd ℝ E F) v.val :=
    congrArg Prod.snd hp
  rw [hfst,hsnd]
  exact ⟨compactDiscRawSlotMapLp_represented (ContinuousLinearMap.fst ℝ E F) v.val hξ hraw,
    compactDiscRawSlotMapLp_represented (ContinuousLinearMap.snd ℝ E F) v.val hξ hraw⟩

end Product

section Geometry

variable (P : ℂ → Submodule ℝ E) (Q : ℂ → Submodule ℝ F)
  (A : SmoothAlmostComplexStructure I M) (B : SmoothAlmostComplexStructure I' N)
  (a : ℂ → M) (b : ℂ → N) (S : Set M) (T : Set N) (k l : ℤ)
  (b₀ : BraneData I M) (b₁ : BraneData I' N)
  (d : GraphDiscRegularSection (p := p) P A a S k)
  (e : GraphDiscRegularSection (p := p) Q B b T l)
  (nrm : GraphDiscSliceNormalization (roundDiscProductDerivative d.linearization e.linearization))
  (hnrm : ∀ j : Fin 2,
    GraphDiscPhysicalOrbit P (d.map 0) (d.frame 0)
      ((roundDiscProductDomainEquiv P Q) (graphDiscNormalizationOrbit nrm j)).1 (graphDiscMarkedSource j) ∧
    GraphDiscPhysicalOrbit Q (e.map 0) (e.frame 0)
      ((roundDiscProductDomainEquiv P Q) (graphDiscNormalizationOrbit nrm j)).2 (graphDiscMarkedSource j))
  (hd : GraphRegroupingPhysicalClauses b₀ d.toGraphDiscSection)
  (he : GraphRegroupingPhysicalClauses b₁ e.toGraphDiscSection)

include hd he

local notation "G" => roundDiscProductDomainEquiv (p := p) P Q
local notation "D" => graphDiscProductPhysicalSlicedSection P Q A B a b S T k l d e nrm hnrm

/-- Physical tangent recognition in the exact original product frame. -/
theorem graphRegroupingProduct_boundary_tangent
    (x : W(fun z ↦ (P z).prod (Q z))) (hx : x ∈ (D).core)
    (w : ℂ) (hw : w ∈ discBoundary) (v : TangentSpace (I.prod I') ((D).map x w)) :
    (D).frame x w v ∈ (P w).prod (Q w) ↔
      b₀.TangentAt (d.map (G x).1 w) v.1 ∧ b₁.TangentAt (e.map (G x).2 w) v.2 := by
  obtain ⟨hxd,hxe⟩ := graphRegroupingProduct_factor_core_mem P Q A B a b S T k l d e nrm hnrm x hx
  change (d.frame (G x).1 w v.1 ∈ P w ∧ e.frame (G x).2 w v.2 ∈ Q w) ↔ _
  exact and_congr (hd.boundary_tangent (G x).1 hxd w hw v.1)
    (he.boundary_tangent (G x).2 hxe w hw v.2)

/-- The represented product state derivative uses the same product frame. -/
theorem graphRegroupingProduct_state_variation
    (x : W(fun z ↦ (P z).prod (Q z))) (hx : x ∈ (D).core)
    (ξ : ℂ → E × F) (v : W(fun z ↦ (P z).prod (Q z)))
    (hξ : ContDiffOn ℝ ∞ ξ closedDisc)
    (hraw : (v.val : ℂ → (E × F) × (E × F) × (E × F)) =ᵐ[μ] jet ξ)
    (z : ℂ) (hz : z ∈ closedDisc) :
    HasMFDerivAt 𝓘(ℝ) (I.prod I') (fun t : ℝ ↦ (D).map (x + t • v) z) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (((D).frame x z).symm (ξ z))) := by
  obtain ⟨hxd,hxe⟩ := graphRegroupingProduct_factor_core_mem P Q A B a b S T k l d e nrm hnrm x hx
  obtain ⟨hvd,hve⟩ := graphRegroupingProduct_represented P Q v hξ hraw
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
theorem graphRegroupingProduct_frame_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ (D).U, ∀ z ∈ closedDisc, ∀ v,
      ‖(D).frame x z v‖ ≤ C * ‖tangentSpaceCastModel (I.prod I') ((D).map x z) v‖ ∧
      ‖tangentSpaceCastModel (I.prod I') ((D).map x z) v‖ ≤ C * ‖(D).frame x z v‖ := by
  obtain ⟨C,hC,hCd⟩ := hd.frame_bounds
  obtain ⟨C',hC',hCe⟩ := he.frame_bounds
  let C₀ := max C C'
  have hC₀ : 0 < C₀ := hC.trans_le (le_max_left _ _)
  refine ⟨C₀,hC₀,fun x hx z hz v ↦ ?_⟩
  obtain ⟨hxd,hxe⟩ := graphRegroupingProduct_factor_mem P Q A B a b S T k l d e nrm hnrm x hx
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

/-- All three physical clauses hold for the EXACT product section and
its genuine product brane presentation. -/
theorem graphRegroupingProduct_physicalClauses
    (h₀ : ContMDiff b₀.model I ∞ b₀.embedding)
    (h₁ : ContMDiff b₁.model I' ∞ b₁.embedding) :
    GraphRegroupingPhysicalClauses (graphRegroupingProductBrane b₀ b₁)
      (D).toGraphDiscSlicedRegularSection.toGraphDiscRegularSection.toGraphDiscSection := by
  refine ⟨?_,?_,?_⟩
  · intro x hx w hw v
    exact (graphRegroupingProduct_boundary_tangent P Q A B a b S T k l
      b₀ b₁ d e nrm hnrm hd he x hx w hw v).trans
      (graphRegroupingProductBrane_tangentAt b₀ b₁ h₀ h₁ ((D).map x w) v).symm
  · exact graphRegroupingProduct_state_variation P Q A B a b S T k l
      b₀ b₁ d e nrm hnrm hd he
  · exact graphRegroupingProduct_frame_bounds P Q A B a b S T k l
      b₀ b₁ d e nrm hnrm hd he

end Geometry

/-- The left-active adapter retains the exact canonical product section
and its original source normalization; no new factor is selected. -/
theorem graphRegroupingProductLeft_physicalClauses
    (P : ℂ → Submodule ℝ E) (Q : ℂ → Submodule ℝ F)
    (A : SmoothAlmostComplexStructure I M) (B : SmoothAlmostComplexStructure I' N)
    (a : ℂ → M) (y : N) (S : Set M) (T : Set N) (k l : ℤ)
    (b₀ : BraneData I M) (b₁ : BraneData I' N)
    (d : GraphDiscPhysicalSlicedSection (p := p) P A a S k)
    (e : GraphDiscRegularSection (p := p) Q B (fun _ ↦ y) T l)
    (hd : GraphRegroupingPhysicalClauses b₀
      d.toGraphDiscSlicedRegularSection.toGraphDiscRegularSection.toGraphDiscSection)
    (he : GraphRegroupingPhysicalClauses b₁ e.toGraphDiscSection)
    (h₀ : ContMDiff b₀.model I ∞ b₀.embedding)
    (h₁ : ContMDiff b₁.model I' ∞ b₁.embedding) :
    GraphRegroupingPhysicalClauses (graphRegroupingProductBrane b₀ b₁)
      (graphDiscProductPhysicalSlicedSectionLeft P Q A B a y S T k l d e).toGraphDiscSlicedRegularSection.toGraphDiscRegularSection.toGraphDiscSection := by
  let nrm := graphDiscProductNormalization P Q d.linearization e.linearization d.normalization
  have hnrm : ∀ j : Fin 2,
      GraphDiscPhysicalOrbit P (d.map 0) (d.frame 0)
        ((roundDiscProductDomainEquiv P Q) (graphDiscNormalizationOrbit nrm j)).1 (graphDiscMarkedSource j) ∧
      GraphDiscPhysicalOrbit Q (e.map 0) (e.frame 0)
        ((roundDiscProductDomainEquiv P Q) (graphDiscNormalizationOrbit nrm j)).2 (graphDiscMarkedSource j) := by
    intro j
    have h : roundDiscProductDomainEquiv P Q (graphDiscNormalizationOrbit nrm j) =
        (graphDiscNormalizationOrbit d.normalization j, 0) := by
      fin_cases j <;> exact (roundDiscProductDomainEquiv P Q).apply_symm_apply _
    rw [h]
    refine ⟨d.physical_orbit j, ?_⟩
    rw [e.map_zero]
    exact graphDiscPhysicalOrbit_constant Q y (e.frame 0) (graphDiscMarkedSource j)
  exact graphRegroupingProduct_physicalClauses P Q A B a (fun _ ↦ y) S T k l b₀ b₁
    d.toGraphDiscSlicedRegularSection.toGraphDiscRegularSection e nrm hnrm hd he h₀ h₁

/-- The right-active adapter uses the exact right-active normalization
already retained by the canonical physical product constructor. -/
theorem graphRegroupingProductRight_physicalClauses
    (P : ℂ → Submodule ℝ E) (Q : ℂ → Submodule ℝ F)
    (A : SmoothAlmostComplexStructure I M) (B : SmoothAlmostComplexStructure I' N)
    (y : M) (b : ℂ → N) (S : Set M) (T : Set N) (k l : ℤ)
    (b₀ : BraneData I M) (b₁ : BraneData I' N)
    (d : GraphDiscRegularSection (p := p) P A (fun _ ↦ y) S k)
    (e : GraphDiscPhysicalSlicedSection (p := p) Q B b T l)
    (hd : GraphRegroupingPhysicalClauses b₀ d.toGraphDiscSection)
    (he : GraphRegroupingPhysicalClauses b₁
      e.toGraphDiscSlicedRegularSection.toGraphDiscRegularSection.toGraphDiscSection)
    (h₀ : ContMDiff b₀.model I ∞ b₀.embedding)
    (h₁ : ContMDiff b₁.model I' ∞ b₁.embedding) :
    GraphRegroupingPhysicalClauses (graphRegroupingProductBrane b₀ b₁)
      (graphDiscProductPhysicalSlicedSectionRight P Q A B y b S T k l d e).toGraphDiscSlicedRegularSection.toGraphDiscRegularSection.toGraphDiscSection := by
  let nrm := graphDiscProductRightNormalization P Q d.linearization e.linearization e.normalization
  have hnrm : ∀ j : Fin 2,
      GraphDiscPhysicalOrbit P (d.map 0) (d.frame 0)
        ((roundDiscProductDomainEquiv P Q) (graphDiscNormalizationOrbit nrm j)).1 (graphDiscMarkedSource j) ∧
      GraphDiscPhysicalOrbit Q (e.map 0) (e.frame 0)
        ((roundDiscProductDomainEquiv P Q) (graphDiscNormalizationOrbit nrm j)).2 (graphDiscMarkedSource j) := by
    intro j
    have h : roundDiscProductDomainEquiv P Q (graphDiscNormalizationOrbit nrm j) =
        (0, graphDiscNormalizationOrbit e.normalization j) := by
      fin_cases j <;> exact (roundDiscProductDomainEquiv P Q).apply_symm_apply _
    rw [h]
    refine ⟨?_,e.physical_orbit j⟩
    rw [d.map_zero]
    exact graphDiscPhysicalOrbit_constant P y (d.frame 0) (graphDiscMarkedSource j)
  exact graphRegroupingProduct_physicalClauses P Q A B (fun _ ↦ y) b S T k l b₀ b₁
    d e.toGraphDiscSlicedRegularSection.toGraphDiscRegularSection nrm hnrm hd he h₀ h₁

end JainFirst.NativeInterface.V2
