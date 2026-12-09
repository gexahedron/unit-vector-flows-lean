module

public import JainFirst.Floer.GraphRegroupingConstantGeometry
public import JainFirst.Floer.GraphConstantRoundFactors
public import JainFirst.Floer.RoundTrineDiscEndpointAcceptance
public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all JainFirst.Floer.GraphConstantRoundFactors
import all JainFirst.Floer.RoundTrineDiscEndpointAcceptance
import all JainFirst.Pairwise.TrineArcFrameBounds
import all JainFirst.Native.SliceBlockGeometry

/-! Actual constant trine and antidiagonal factors, retaining intrinsic
evaluation and all physical clauses on the SAME constructed section. -/

public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4
open JainFirst.Pairwise.TrineAmbient
  (trineInclusion trineInclusion_contMDiff norm_mvfderiv_trineInclusion)
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp⟩
local notation "F₂" => EuclideanSpace ℝ (Fin 2)
local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "I₂" => ModelWithCorners.prod (𝓡 2) (𝓡 2)
local notation "J₂" => discProductStructure TiltedTorus.sphereStructure TiltedTorus.sphereStructure

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

private def scalarCoordinates : F₂ ≃L[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv

/-- The literal original antidiagonal presentation. -/
def graphRegroupingAntidiagonalBrane : BraneData I₂ (UnitSphere × UnitSphere) where
  modelSpace := F₂
  chartSpace := F₂
  model := 𝓡 2
  carrier := UnitSphere
  embedding := fun x ↦ (x, -x)

theorem graphRegroupingAntidiagonalBrane_support :
    graphRegroupingAntidiagonalBrane.support = {x : UnitSphere × UnitSphere | x.2 = -x.1} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rfl
  · intro hx
    exact ⟨x.1, Prod.ext rfl hx.symm⟩

private def pairInclusion : UnitSphere × UnitSphere → Vec3 × Vec3 := Prod.map (↑) (↑)

private theorem pairInclusion_smooth : ContMDiff I₂ 𝓘(ℝ, Vec3 × Vec3) ∞ pairInclusion := by
  have h : ContMDiff (𝓡 2) 𝓘(ℝ, Vec3) ∞ ((↑) : UnitSphere → Vec3) := contMDiff_coe_sphere
  simpa +instances only [pairInclusion, ModelProd, ← modelWithCornersSelf_prod,
    chartedSpaceSelf_prod] using h.prodMap h

private theorem pairInclusion_norm (x : UnitSphere × UnitSphere) (v : TangentSpace I₂ x) :
    ‖mvfderiv I₂ pairInclusion x v‖ = ‖tangentSpaceCastModel I₂ x v‖ := by
  let c : UnitSphere → Vec3 := (↑)
  have hc : ContMDiff (𝓡 2) 𝓘(ℝ, Vec3) ∞ c := contMDiff_coe_sphere
  have h₁ := mfderiv_comp_apply x
    (ContinuousLinearMap.fst ℝ Vec3 Vec3).differentiableAt.mdifferentiableAt
    ((pairInclusion_smooth x).mdifferentiableAt (by simp)) v
  have h₂ := mfderiv_comp_apply x
    (ContinuousLinearMap.snd ℝ Vec3 Vec3).differentiableAt.mdifferentiableAt
    ((pairInclusion_smooth x).mdifferentiableAt (by simp)) v
  have he₁ : (ContinuousLinearMap.fst ℝ Vec3 Vec3 : (Vec3 × Vec3) → Vec3) ∘ pairInclusion = c ∘ Prod.fst := rfl
  have he₂ : (ContinuousLinearMap.snd ℝ Vec3 Vec3 : (Vec3 × Vec3) → Vec3) ∘ pairInclusion = c ∘ Prod.snd := rfl
  rw [he₁, ContinuousLinearMap.mfderiv_eq] at h₁
  rw [he₂, ContinuousLinearMap.mfderiv_eq] at h₂
  have hf := mfderiv_comp_apply x ((hc x.1).mdifferentiableAt (by simp)) mdifferentiableAt_fst v
  have hs := mfderiv_comp_apply x ((hc x.2).mdifferentiableAt (by simp)) mdifferentiableAt_snd v
  rw [mfderiv_fst] at hf
  rw [mfderiv_snd] at hs
  have hd : mvfderiv I₂ pairInclusion x v =
      (mvfderiv (𝓡 2) c x.1 v.1, mvfderiv (𝓡 2) c x.2 v.2) :=
    Prod.ext (h₁.symm.trans hf) (h₂.symm.trans hs)
  rw [hd]
  change max ‖mvfderiv (𝓡 2) c x.1 v.1‖ ‖mvfderiv (𝓡 2) c x.2 v.2‖ =
    max ‖tangentSpaceCastModel (𝓡 2) x.1 v.1‖ ‖tangentSpaceCastModel (𝓡 2) x.2 v.2‖
  rw [norm_mvfderiv_unitSphere_coe, norm_mvfderiv_unitSphere_coe]

/-- The inactive original trine factor carries physical geometry and
intrinsic evaluation together, on its original tangent-plane completion. -/
theorem exists_graphRegroupingConstantTrineGeometry (hq : 2 < q) (p₀ : TrineLevel) :
    ∃ d : GraphConstantDiscMarkedSection (p := (q : ℝ≥0∞))
        (graphConstantTrinePlanes p₀ 0) triangleProductStructure p₀.val triangle 3,
      GraphRegroupingPhysicalClauses roundTrineEndpointBrane
        d.toGraphDiscRegularSection.toGraphDiscSection ∧
      Nonempty (GraphDiscNativeEvaluation Iₜ (Subtype.val : TrineLevel → TrineProduct)
        d.U d.map d.linearization) := by
  let : Nonempty TrineLevel := ⟨p₀⟩
  let : IsManifold roundTrineEndpointBrane.model ∞ roundTrineEndpointBrane.carrier := by
    change IsManifold Iₜ ∞ TrineLevel
    exact trineLevelIsManifold
  let : roundTrineEndpointBrane.model.Boundaryless := by
    change (Iₜ).Boundaryless
    infer_instance
  have hTR := isLagrangianEmbedding_trineLevel.isTotallyRealEmbedding triangleProductStructure_tames
  have h := exists_graphRegroupingConstantIntrinsicGeometry
    (scalarCoordinates.prodCongr (scalarCoordinates.prodCongr scalarCoordinates)) hq
    triangleProductStructure roundTrineEndpointBrane hTR p₀
    trineInclusion trineInclusion_contMDiff norm_mvfderiv_trineInclusion
  have hdim : (Module.finrank ℝ roundTrineEndpointBrane.modelSpace : ℤ) = 3 := by
    simp [roundTrineEndpointBrane]
  dsimp only at h
  rw [hdim] at h
  obtain ⟨d, hG, ⟨e⟩⟩ := h
  let d' := d.regroupingSupportEq roundTrineEndpointBrane_support
  exact ⟨d', d.regroupingSupportEq_physical roundTrineEndpointBrane_support
    roundTrineEndpointBrane (GraphRegroupingPhysicalClauses.ofCanonical hG),
    ⟨d.regroupingSupportEq_evaluation roundTrineEndpointBrane_support Iₜ
      (Subtype.val : TrineLevel → TrineProduct) e⟩⟩

/-- The inactive original antidiagonal factor has one physical constant
section and the original sphere-model evaluation on its SAME kernel. -/
theorem exists_graphRegroupingConstantAntidiagonalGeometry (hq : 2 < q) (p₀ : UnitSphere) :
    ∃ d : GraphConstantDiscMarkedSection (I := I₂) (p := (q : ℝ≥0∞))
        (graphConstantAntidiagonalPlanes p₀ 0) J₂ (p₀, -p₀) {x | x.2 = -x.1} 2,
      GraphRegroupingPhysicalClauses graphRegroupingAntidiagonalBrane
        d.toGraphDiscRegularSection.toGraphDiscSection ∧
      Nonempty (GraphDiscNativeEvaluation (𝓡 2) (fun x : UnitSphere ↦ (x, -x))
        d.U d.map d.linearization) := by
  let : IsManifold graphRegroupingAntidiagonalBrane.model ∞
      graphRegroupingAntidiagonalBrane.carrier := by
    change IsManifold (𝓡 2) ∞ UnitSphere
    infer_instance
  let : graphRegroupingAntidiagonalBrane.model.Boundaryless := by
    change (𝓡 2).Boundaryless
    infer_instance
  have hTR := isLagrangianEmbedding_antidiagonal.isTotallyRealEmbedding
    graphAntidiagonalRoundStructure_tames
  have h := exists_graphRegroupingConstantIntrinsicGeometry
    (scalarCoordinates.prodCongr scalarCoordinates) hq J₂ graphRegroupingAntidiagonalBrane
    hTR p₀ pairInclusion pairInclusion_smooth pairInclusion_norm
  have hdim : (Module.finrank ℝ graphRegroupingAntidiagonalBrane.modelSpace : ℤ) = 2 := by
    simp [graphRegroupingAntidiagonalBrane]
  dsimp only at h
  rw [hdim] at h
  obtain ⟨d, hG, ⟨e⟩⟩ := h
  let d' := d.regroupingSupportEq graphRegroupingAntidiagonalBrane_support
  exact ⟨d', d.regroupingSupportEq_physical graphRegroupingAntidiagonalBrane_support
    graphRegroupingAntidiagonalBrane (GraphRegroupingPhysicalClauses.ofCanonical hG),
    ⟨d.regroupingSupportEq_evaluation graphRegroupingAntidiagonalBrane_support (𝓡 2)
      (fun x : UnitSphere ↦ (x, -x)) e⟩⟩

end JainFirst.NativeInterface.V2
