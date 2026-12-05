module

public import JainFirst.Floer.GraphRegroupingPhysicalPi
public import JainFirst.Floer.GraphRegroupingPhysicalRegroup
public import JainFirst.Floer.GraphRegroupingBraneTangent
import all JainFirst.Floer.GraphRegroupingPhysicalPi
import all JainFirst.Floer.GraphRegroupingPhysicalRegroup
import all JainFirst.Floer.GraphRegroupingPhysicalProduct
public import JainFirst.Floer.RoundTrineDiscEndpointAcceptance
public import JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Floer.RoundTrineDiscEndpointAcceptance
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.NativeInterface.V2.Application
public import JainFirst.Floer.GraphVertexDiscNativeMarkedChart
public import JainFirst.Floer.GraphDiscNativeEvaluationPi
public import JainFirst.Floer.GraphDiscRegroupEvaluation
import all JainFirst.Floer.GraphDiscNativeEvaluationPi
import all JainFirst.Floer.GraphDiscRegroupEvaluation
public import JainFirst.Floer.GraphDiscNativeMarkedSection
public import JainFirst.Floer.GraphDiscRegroupMarkedChart
public import JainFirst.Floer.GraphDiscMarkedChartRestriction
public import JainFirst.Floer.GraphDiscPhysicalOrbitRegroupSection
public import JainFirst.Floer.GraphDiscRegroupSectionGeometry
import all JainFirst.Floer.GraphVertexDiscNativeMarkedChart
import all JainFirst.Floer.GraphDiscNativeMarkedSection
import all JainFirst.Floer.GraphDiscPhysicalOrbitPiSection
import all JainFirst.Floer.GraphDiscPhysicalOrbitRegroupSection
import all JainFirst.Floer.GraphDiscPiSlicedRegularity
import all JainFirst.Floer.GraphDiscSliceNormalization
import all JainFirst.Floer.GraphDiscRegroupRegularity
import all JainFirst.Floer.GraphDiscRegroupSectionGeometry
import all JainFirst.Floer.GraphVertexDiscRegroup
import all JainFirst.Floer.GraphVertexDiscNativeMarked
import all JainFirst.Floer.GraphDiscPiMarkedChart
import all JainFirst.Floer.GraphDiscPiTube
import all JainFirst.Floer.V4.Cards.Generators2Branes

/-!
# Physical geometry and intrinsic evaluation on one vertex section

The regular factor sections and their intrinsic evaluations are selected
together. The common physical product, actual derivative, source orbits,
native marked quotient and intrinsic evaluation are assembled from those
same factors. The evaluation derivative is onto on the exact retained
slice after the literal original dart regrouping.
-/

public noncomputable section

open Complex Function Manifold MeasureTheory Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.PaperFaithful.Pearl2
open scoped BigOperators ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance graphRegroupingVertexGeometryAssemblySubmoduleNormedSpace
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) : NormedSpace ℝ S :=
  SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ) S

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- Assemble the exact original native quotient on the same full
physical section, source normalization and true derivative selected by
the factor constructions. -/
theorem graphRegroupingVertexGeometrySectionOfFactors
    (P : V → ℂ → Submodule ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) (v : V) (i : Fin 3)
    (p₀ : G.vertexConstraint)
    (u₀ : MarkedDisc triangleProductStructure 1 (trineDiagonalBasis i))
    (hu₀ : u₀.mark 0 = ⟨1, by simp [discBoundary]⟩) (κ : V → ℤ)
    (d : ∀ w, GraphDiscRegularSection (p := p) (P w) triangleProductStructure
      (fun z ↦ if w = v then u₀.map.val z else (vertexEvaluationPoint G φ p₀ w).val)
      triangle (κ w))
    (physical : ∀ w, GraphRegroupingPhysicalClauses roundTrineEndpointBrane (d w).toGraphDiscSection)
    (N : GraphDiscSliceNormalization (d v).linearization)
    (hactive : ∀ j : Fin 2, GraphDiscPhysicalOrbit (P v) ((d v).map 0) ((d v).frame 0)
      (graphDiscNormalizationOrbit N j) (graphDiscMarkedSource j))
    (α : OpenPartialHomeomorph {x : N.slice.ker // (d v).residual x.val = 0}
      (DiscModuli triangleProductStructure 1 (trineDiagonalBasis i)))
    (hαS : α.source = {x | x.val.val ∈ (d v).U})
    (hα₀ : α ⟨0, (d v).residual_zero⟩ = Quotient.mk _ u₀)
    (hα : ∀ x ∈ α.source,
      ∃ u : MarkedDisc triangleProductStructure 1 (trineDiagonalBasis i),
        u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
        EqOn u.map.val.toFun ((d v).map x.val.val) closedDisc ∧ α x = Quotient.mk _ u)
    (g : ∀ w : {w : V // w ≠ v},
      OpenPartialHomeomorph {x : RealCompactDiscW1p (p := p) (P w.val) //
        (d w.val).residual x = 0} TrineLevel)
    (hgS : ∀ w, (g w).source = {x | x.val ∈ (d w.val).U})
    (hg₀ : ∀ w, (g w ⟨0, (d w.val).residual_zero⟩).val =
      (vertexEvaluationPoint G φ p₀ w.val).val)
    (hg : ∀ w x, x ∈ (g w).source → ∀ z ∈ closedDisc,
      (d w.val).map x.val z = (g w x).val)
    (eA : GraphDiscNativeEvaluation (X := N.slice.ker) 𝓘(ℝ, Fin 3 → ℝ) (fun a : TrineLevel ↦ a.val)
      (Subtype.val ⁻¹' (d v).U) (fun x z ↦ (d v).map x.val z)
      ((d v).linearization.comp N.slice.ker.subtypeL))
    (eI : ∀ w : {w : V // w ≠ v},
      GraphDiscNativeEvaluation 𝓘(ℝ, Fin 3 → ℝ) (fun a : TrineLevel ↦ a.val)
        (d w.val).U (d w.val).map (d w.val).linearization) :
    ∃ D : GraphDiscNativeMarkedSection (p := p)
      (graphDiscRegroupPlanes (graphVertexRegroupLinear G φ) (graphDiscPiPlanes P))
      (potentialProductStructure (Dart E))
      (graphVertexNativeMarkedProduct G φ v i p₀ u₀
        (fun w ↦ vertexEvaluationPoint G φ p₀ w.val)) (∑ w, κ w),
      GraphRegroupingPhysicalClauses (graphBranes G φ Floer.V2.Label.vertex)
        D.toGraphDiscPhysicalSlicedSection.toGraphDiscSlicedRegularSection.toGraphDiscRegularSection.toGraphDiscSection ∧
      Nonempty (GraphDiscNativeEvaluation (X := D.normalization.slice.ker)
        (ModelWithCorners.pi fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ)) (vertexBraneParam G φ)
        (Subtype.val ⁻¹' D.U) (fun x z ↦ D.map x.val z)
        (D.linearization.comp D.normalization.slice.ker.subtypeL)) := by
  let : Nonempty V := ⟨v⟩
  let : NormedSpace ℝ (RealCompactDiscW1p (p := p) (graphDiscPiPlanes P)) :=
    SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ)
      (RealCompactDiscW1p (p := p) (graphDiscPiPlanes P))
  let centre : V → ℂ → TrineProduct := fun w z ↦
    if w = v then u₀.map.val z else (vertexEvaluationPoint G φ p₀ w).val
  have hconstant : ∀ w, w ≠ v → ∃ y : TrineProduct, centre w = fun _ ↦ y := by
    intro w hw
    exact ⟨(vertexEvaluationPoint G φ p₀ w).val, by simp only [centre, ite_eq_right hw]⟩
  let D := graphDiscPiPhysicalSlicedSection P (fun _ ↦ triangleProductStructure)
    (graphVertexGroupedStructure G φ) (graphVertexGroupedStructure_apply G φ)
    centre (fun _ ↦ triangle) κ d v N hactive hconstant
  let f : RealCompactDiscW1p (p := p) (graphDiscPiPlanes P) →
      Lp (V → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) p
        (surfaceMeasure compactDiscNorm openDisc) :=
    graphDiscPiResidual (p := p) P (fun w ↦ (d w).residual)
  let σ : RealCompactDiscW1p (p := p) (graphDiscPiPlanes P) →L[ℝ] (ℝ × ℝ) :=
    graphDiscPiSlice (p := p) P v N.slice
  let C₀ := graphVertexDiscNativeMarkedOpenChart G φ P v i p₀ N.slice
    (fun w ↦ (d w).residual) α g
  have hCU (x : {x : σ.ker // f x.val = 0}) (hx : x.val.val ∈ D.U) : x ∈ C₀.source := by
    rw [graphVertexDiscNativeMarkedOpenChart_source,
      graphDiscNativeMarkedPiOpenChart_source P v N.slice (fun w ↦ (d w).residual)
        (fun w ↦ (d w).U) α g hαS hgS]
    exact graphDiscPiPhysicalSlicedSection_factor_mem P (fun _ ↦ triangleProductStructure)
      (graphVertexGroupedStructure G φ) (graphVertexGroupedStructure_apply G φ)
      centre (fun _ ↦ triangle) κ d v N hactive hconstant x.val.val hx
  let C := graphDiscMarkedChartRestrict (X := RealCompactDiscW1p (p := p) (graphDiscPiPlanes P)) σ.ker f C₀ D.U
  have hCS : C.source = {x | x.val.val ∈ D.U} :=
    graphDiscMarkedChartRestrict_source (X := RealCompactDiscW1p (p := p) (graphDiscPiPlanes P)) σ.ker f C₀ D.U D.open_U hCU
  let R := graphVertexRegroupLinear G φ
  let Ψ := graphVertexRegroupDiffeomorph G φ
  let : NormedSpace ℝ (RealCompactDiscW1p (p := p)
      (graphDiscRegroupPlanes R (graphDiscPiPlanes P))) :=
    SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ)
      (RealCompactDiscW1p (p := p) (graphDiscRegroupPlanes R (graphDiscPiPlanes P)))
  let A := graphDiscRegroupDomain (p := p) R (graphDiscPiPlanes P)
  let T := graphDiscTargetEquiv (p := p) R.symm.toContinuousLinearEquiv
    (surfaceMeasure compactDiscNorm openDisc)
  let D' := graphDiscRegroupPhysicalSlicedSection R Ψ (graphDiscPiPlanes P)
    (potentialProductStructure (Dart E)) (graphVertexGroupedStructure G φ)
    (fun y w ↦ SmoothAlmostComplexStructure.mfderiv_pullback_apply Ψ.symm
      (potentialProductStructure (Dart E)) y w)
    (fun z w ↦ centre w z) (Set.pi Set.univ (fun _ : V ↦ triangle)) (∑ w, κ w) D
  let Q := graphDiscRegroupMarkedOpenChart A T σ f C
  let c₀ : {w : V // w ≠ v} → TrineLevel := fun w ↦ vertexEvaluationPoint G φ p₀ w.val
  let u := graphVertexNativeMarkedProduct G φ v i p₀ u₀ c₀
  have hcentre : Ψ.symm ∘ (fun z w ↦ centre w z) = u.map.val.toFun := by
    funext z
    apply Ψ.injective
    change Ψ (Ψ.symm (fun w ↦ centre w z)) = Ψ (u.map.val z)
    rw [Ψ.apply_symm_apply, graphVertexNativeMarkedProduct_grouped]
    funext w
    by_cases hw : w = v
    · subst w
      rw [Function.update_self]
      exact ite_eq_left rfl
    · rw [Function.update_of_ne hw]
      have hp := congrArg Subtype.val
        (graphVertexNativeMarkedPoint_inactive G φ v i (Quotient.mk _ u₀) c₀ ⟨w,hw⟩)
      exact (ite_eq_right hw).trans hp.symm
  have hsupport : Ψ ⁻¹' Set.pi Set.univ (fun _ : V ↦ triangle) = G.vertexConstraint := by
    ext x
    rw [G.mem_vertexConstraint_iff_trine φ]
    constructor
    · intro hx w
      have ht := (trineMomentCoordinates_eq_zero_iff_mem_trine _).1 (hx w (Set.mem_univ w))
      convert ht using 1
      funext j
      fin_cases j <;> rfl
    · intro hx w hw
      apply (trineMomentCoordinates_eq_zero_iff_mem_trine _).2
      convert hx w using 1
      funext j
      fin_cases j <;> rfl
  let bπ := graphRegroupingPiBrane (fun _ : V ↦ roundTrineEndpointBrane)
  let : IsManifold roundTrineEndpointBrane.model ∞ roundTrineEndpointBrane.carrier := by
    change IsManifold 𝓘(ℝ, Fin 3 → ℝ) ∞ TrineLevel
    exact trineLevelIsManifold
  let : roundTrineEndpointBrane.model.Boundaryless := by
    change (𝓘(ℝ, Fin 3 → ℝ)).Boundaryless
    infer_instance
  let : IsManifold bπ.model ∞ bπ.carrier := by
    change IsManifold (ModelWithCorners.pi fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ)) ∞ (V → TrineLevel)
    infer_instance
  let : bπ.model.Boundaryless := by
    change (ModelWithCorners.pi fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ)).Boundaryless
    infer_instance
  have hb : IsSmoothEmbedding roundTrineEndpointBrane.model triangleModel ∞
      roundTrineEndpointBrane.embedding := isLagrangianEmbedding_trineLevel.isSmoothEmbedding
  have hbπ : IsSmoothEmbedding bπ.model
      (ModelWithCorners.pi fun _ : V ↦ triangleModel) ∞ bπ.embedding :=
    graphRegroupingPiBrane_isSmoothEmbedding (fun _ : V ↦ roundTrineEndpointBrane) (fun _ ↦ hb)
  have hπ := graphRegroupingPi_physicalClauses P (fun _ ↦ triangleProductStructure)
    (graphVertexGroupedStructure G φ) (graphVertexGroupedStructure_apply G φ)
    centre (fun _ ↦ triangle) (fun _ : V ↦ roundTrineEndpointBrane) κ d v N
    hactive hconstant physical (fun _ ↦ hb.contMDiff)
  have hR := graphRegroupingRegroup_physicalClauses R Ψ (graphDiscPiPlanes P)
    (potentialProductStructure (Dart E)) (graphVertexGroupedStructure G φ)
    (fun y w ↦ SmoothAlmostComplexStructure.mfderiv_pullback_apply Ψ.symm
      (potentialProductStructure (Dart E)) y w)
    (fun z w ↦ centre w z) (Set.pi Set.univ (fun _ : V ↦ triangle))
    (∑ w, κ w) D bπ hπ hbπ.contMDiff (graphVertexRegroup_symm_mfderiv G φ)
  have hPull : IsSmoothEmbedding (graphRegroupingPullbackBrane Ψ bπ).model
      (sphereProductModel (Dart E)) ∞ (graphRegroupingPullbackBrane Ψ bπ).embedding :=
    graphRegroupingPullbackBrane_isSmoothEmbedding Ψ bπ hbπ
  have hOriginal : IsSmoothEmbedding (graphBranes G φ Floer.V2.Label.vertex).model
      (sphereProductModel (Dart E)) ∞ (graphBranes G φ Floer.V2.Label.vertex).embedding :=
    (JainFirst.Floer.V4.graphLagrangianObligation G φ Floer.V2.Label.vertex).isSmoothEmbedding
  have hSame : (graphRegroupingPullbackBrane Ψ bπ).support =
      (graphBranes G φ Floer.V2.Label.vertex).support := by
    rw [graphRegroupingPullbackBrane_support,graphRegroupingPiBrane_support]
    simp only [roundTrineEndpointBrane_support]
    exact hsupport.trans (graphBranes_support G φ Floer.V2.Label.vertex).symm
  have hPhysical := hR.of_support_eq (graphRegroupingPullbackBrane Ψ bπ)
    (graphBranes G φ Floer.V2.Label.vertex) hPull hOriginal hSame
  let D'' : GraphDiscPhysicalSlicedSection (p := p)
      (graphDiscRegroupPlanes R (graphDiscPiPlanes P)) (potentialProductStructure (Dart E))
      u.map.val.toFun G.vertexConstraint (∑ w, κ w) :=
    { D' with
      map_zero := D'.map_zero.trans hcentre
      boundary := fun x hx w ↦ hsupport ▸ D'.boundary x hx w }
  refine ⟨{
    toGraphDiscPhysicalSlicedSection := D''
    reference_mark := ?_
    zeroChart := Q
    zeroChart_source := ?_
    zeroChart_at_zero := ?_
    zeroChart_physical := ?_ }, ?_, ?_⟩
  · exact (congrArg (fun m ↦ m 0) (graphVertexNativeMarkedProduct_mark G φ v i p₀ u₀ c₀)).trans hu₀
  · exact graphDiscRegroupMarkedOpenChart_source A T σ f C D.U hCS
  · change C₀ (graphDiscRegroupSlicedZeroHomeomorph A T σ f ⟨0, D''.residual_zero⟩) = _
    have hz : graphDiscRegroupSlicedZeroHomeomorph A T σ f ⟨0, D''.residual_zero⟩ =
        (⟨0, D.residual_zero⟩ : {x : σ.ker // f x.val = 0}) := by
      apply Subtype.ext
      apply Subtype.ext
      exact A.map_zero
    rw [hz]
    have hzA : (graphDiscPiSlicedZeroHomeomorph P v N.slice (fun w ↦ (d w).residual)
        (⟨0, D.residual_zero⟩ : {x : σ.ker // f x.val = 0})).1 =
          ⟨0, (d v).residual_zero⟩ := by
      apply Subtype.ext
      apply Subtype.ext
      exact congrFun (graphDiscPiDomainEquiv P).map_zero v
    have hzI (w : {w : V // w ≠ v}) :
        (graphDiscPiSlicedZeroHomeomorph P v N.slice (fun w ↦ (d w).residual)
          (⟨0, D.residual_zero⟩ : {x : σ.ker // f x.val = 0})).2 w =
            ⟨0, (d w.val).residual_zero⟩ := by
      apply Subtype.ext
      exact congrFun (graphDiscPiDomainEquiv P).map_zero w.val
    rw [graphVertexDiscNativeMarkedOpenChart_apply_rep G φ P v i p₀ N.slice
      (fun w ↦ (d w).residual) α g _ u₀ (hzA ▸ hα₀)]
    congr 2
    funext w
    rw [hzI]
    exact Subtype.ext (hg₀ w)
  · intro x hx
    let y := graphDiscRegroupSlicedZeroHomeomorph A T σ f x
    have hy : y ∈ C.source := hx.2
    have hyU : y.val.val ∈ D.U := by rwa [hCS] at hy
    obtain ⟨w, hm, hp, hq⟩ := graphVertexDiscNativeMarkedOpenChart_physical G φ P v i p₀
      N.slice (fun w ↦ (d w).residual) α g (fun w ↦ (d w).map) hα hg y (hCU y hyU)
    exact ⟨w, hm, hp, hq⟩
  · exact ⟨hPhysical.boundary_tangent,hPhysical.state_variation,hPhysical.frame_bounds⟩
  · let eπ := graphDiscPiNativeEvaluation P v N.slice
      (fun w ↦ (d w).linearization) (fun w ↦ (d w).U)
      (fun w ↦ (d w).map) (fun a : TrineLevel ↦ a.val) eA eI
    let eR := (eπ.sourceEquiv (graphDiscRegroupSliceEquiv A σ) T).mapTarget Ψ.symm
    have hemb : Ψ.symm ∘ (fun z : V → TrineLevel ↦ fun w ↦ (z w).val) =
        vertexBraneParam G φ := rfl
    let e := eR.restrictBase (Subtype.val ⁻¹' D''.U)
      (D''.open_U.preimage continuous_subtype_val) (D''.core_subset D''.zero_core)
    refine ⟨?_⟩
    change GraphDiscNativeEvaluation (X := D''.normalization.slice.ker)
      (ModelWithCorners.pi fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ)) (vertexBraneParam G φ)
      (Subtype.val ⁻¹' D''.U) (fun x z ↦ D''.map x.val z)
      (D''.linearization.comp D''.normalization.slice.ker.subtypeL)
    rw [← hemb]
    exact e

end JainFirst.NativeInterface.V2
