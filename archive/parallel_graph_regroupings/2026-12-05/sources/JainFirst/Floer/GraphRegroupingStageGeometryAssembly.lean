module

public import JainFirst.Floer.GraphRegroupingStageGeometryBranes
import all JainFirst.Floer.GraphRegroupingStageGeometryBranes
import all JainFirst.Floer.GraphRegroupingPhysicalPi
import all JainFirst.Floer.GraphRegroupingPhysicalRegroup

public import JainFirst.Floer.GraphStageDiscNativeMarkedChart
public import JainFirst.Floer.GraphStageDiscIntrinsicEvaluationAssemblyFactors
public import JainFirst.Floer.GraphDiscRegroupEvaluation
import all JainFirst.Floer.GraphStageDiscIntrinsicEvaluationAssemblyFactors
import all JainFirst.Floer.GraphDiscRegroupEvaluation
public import JainFirst.Floer.GraphDiscNativeMarkedSection
public import JainFirst.Floer.GraphDiscRegroupMarkedChart
public import JainFirst.Floer.GraphDiscMarkedChartRestriction
public import JainFirst.Floer.GraphDiscPhysicalOrbitRegroupSection
public import JainFirst.Floer.GraphDiscRegroupSectionGeometry
import all JainFirst.Floer.GraphStageDiscNativeMarkedChart
import all JainFirst.Floer.GraphStageDiscNativeMarked
import all JainFirst.Floer.GraphStageDiscNativeMarkedGeometry
import all JainFirst.Floer.GraphDiscRegroupSectionGeometry
import all JainFirst.Floer.GraphDiscNativeMarkedSection
import all JainFirst.Floer.GraphDiscPhysicalOrbitPiSection
import all JainFirst.Floer.GraphDiscPhysicalOrbitRegroupSection
import all JainFirst.Floer.GraphDiscPiSlicedRegularity
import all JainFirst.Floer.GraphDiscSliceNormalization
import all JainFirst.Floer.GraphDiscRegroupRegularity
import all JainFirst.Floer.GraphStageDiscRegroup
import all JainFirst.Floer.GraphDiscPiMarkedChart
import all JainFirst.Floer.GraphDiscPiTube

/-!
# The original stage quotient, evaluation and physical geometry on one section

One selected active edge section and the same selected constant edge
sections determine the whole physical tube, nonlinear residual, derivative,
source normalization and native quotient chart. Their intrinsic marked
evaluations assemble in the original native stage atlas and are retained
on the same sliced kernel after the identical original dart regrouping.
Both neighbourhoods are restricted to that selected physical tube.
-/

public noncomputable section

open Complex Function Manifold MeasureTheory Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open scoped BigOperators ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance graphRegroupingStageGeometryAssemblySubmoduleNormedSpace
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) : NormedSpace ℝ S :=
  SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ) S

variable {E : Type} [Fintype E] [DecidableEq E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "J₂" => discProductStructure TiltedTorus.sphereStructure TiltedTorus.sphereStructure

/-- Assemble the original whole-stage native marked chart while retaining
one choice of every physical section and every actual source coordinate. -/
theorem graphRegroupingStageGeometrySectionOfFactors
    (s : Finset E) (P : E → ℂ → Submodule ℝ (F × F))
    (e : E) (he : e ∉ s) (b k : Bool) (p₀ : edgeStage s)
    (u₀ : MarkedDisc (potentialProductStructure (Dart Unit)) 1
      (graphStageNativeActiveClass s e he b k p₀))
    (hu₀ : u₀.mark 0 = ⟨1, by simp [discBoundary]⟩) (κ : E → ℤ)
    (d : ∀ j, GraphDiscRegularSection (p := p) (P j) J₂
      (fun z ↦ if j = e then (u₀.map.val z ((),false), u₀.map.val z ((),true))
        else (p₀.val (j,false), p₀.val (j,true)))
      (graphStageNativeEdgeSupport s j) (κ j))
    (hgeometry : ∀ j, GraphRegroupingPhysicalClauses (graphRegroupingStageEdgeBrane s j)
      (d j).toGraphDiscSection)
    (N : GraphDiscSliceNormalization (d e).linearization)
    (hactive : ∀ l : Fin 2, GraphDiscPhysicalOrbit (P e) ((d e).map 0) ((d e).frame 0)
      (graphDiscNormalizationOrbit N l) (graphDiscMarkedSource l))
    (α : OpenPartialHomeomorph {x : N.slice.ker // (d e).residual x.val = 0}
      (DiscModuli (potentialProductStructure (Dart Unit)) 1
        (graphStageNativeActiveClass s e he b k p₀)))
    (hαS : α.source = {x | x.val.val ∈ (d e).U})
    (hα₀ : α ⟨0, (d e).residual_zero⟩ = Quotient.mk _ u₀)
    (hα : ∀ x ∈ α.source,
      ∃ u : MarkedDisc (potentialProductStructure (Dart Unit)) 1
          (graphStageNativeActiveClass s e he b k p₀),
        u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
        EqOn (fun z ↦ (u.map.val z ((),false), u.map.val z ((),true)))
          ((d e).map x.val.val) closedDisc ∧ α x = Quotient.mk _ u)
    (g : ∀ j : {j : E // j ≠ e},
      OpenPartialHomeomorph {x : RealCompactDiscW1p (p := p) (P j.val) //
        (d j.val).residual x = 0} (graphStageNativeEdgeSupport s j.val))
    (hgS : ∀ j, (g j).source = {x | x.val ∈ (d j.val).U})
    (hg₀ : ∀ j, (g j ⟨0, (d j.val).residual_zero⟩).val =
      (p₀.val (j.val,false), p₀.val (j.val,true)))
    (hg : ∀ j x, x ∈ (g j).source → ∀ z ∈ closedDisc,
      (d j.val).map x.val z = (g j x).val)
    (eA : GraphDiscNativeEvaluation (X := N.slice.ker) ((𝓡 1).prod (𝓡 1))
      (fun z : Circle × Circle ↦ (equatorBraneParam z.1, equatorBraneParam z.2))
      (Subtype.val ⁻¹' (d e).U) (fun x z ↦ (d e).map x.val z)
      ((d e).linearization.comp N.slice.ker.subtypeL))
    (eIS : ∀ j : {j : E // j ≠ e}, j.val ∈ s →
      GraphDiscNativeEvaluation (𝓡 2) (fun z : UnitSphere ↦ (z, -z))
        (d j.val).U (d j.val).map (d j.val).linearization)
    (eIC : ∀ j : {j : E // j ≠ e}, j.val ∉ s →
      GraphDiscNativeEvaluation ((𝓡 1).prod (𝓡 1))
        (fun z : Circle × Circle ↦ (equatorBraneParam z.1, equatorBraneParam z.2))
        (d j.val).U (d j.val).map (d j.val).linearization) :
    ∃ D : GraphDiscNativeMarkedSection (p := p)
      (graphDiscRegroupPlanes (graphStageRegroupLinear (E := E)) (graphDiscPiPlanes P))
      (potentialProductStructure (Dart E))
      (graphStageNativeMarkedProduct s e he b k p₀ u₀
        (fun j ↦ graphStageNativeBoundaryHomeomorph s p₀ j.val)) (∑ j, κ j),
      GraphRegroupingPhysicalClauses (nativeStageBrane s)
        D.toGraphDiscPhysicalSlicedSection.toGraphDiscSlicedRegularSection.toGraphDiscRegularSection.toGraphDiscSection ∧
      Nonempty (GraphDiscNativeEvaluation (X := D.normalization.slice.ker) (nativeStageModel s) (nativeStageParam s)
        (Subtype.val ⁻¹' D.U) (fun x z ↦ D.map x.val z)
        (D.linearization.comp D.normalization.slice.ker.subtypeL)) := by
  let : Nonempty E := ⟨e⟩
  let : NormedSpace ℝ (RealCompactDiscW1p (p := p) (graphDiscPiPlanes P)) :=
    SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ)
      (RealCompactDiscW1p (p := p) (graphDiscPiPlanes P))
  let centre : E → ℂ → UnitSphere × UnitSphere := fun j z ↦
    if j = e then (u₀.map.val z ((),false), u₀.map.val z ((),true))
    else (p₀.val (j,false), p₀.val (j,true))
  have hconstant : ∀ j, j ≠ e → ∃ y : UnitSphere × UnitSphere, centre j = fun _ ↦ y := by
    intro j hj
    exact ⟨(p₀.val (j,false), p₀.val (j,true)), by simp only [centre, ite_eq_right hj]⟩
  let D := graphDiscPiPhysicalSlicedSection P (fun _ ↦ J₂)
    (graphStageGroupedStructure (E := E)) graphStageGroupedStructure_apply
    centre (graphStageNativeEdgeSupport s) κ d e N hactive hconstant
  let f : RealCompactDiscW1p (p := p) (graphDiscPiPlanes P) →
      Lp (E → F × F) p (surfaceMeasure compactDiscNorm openDisc) :=
    graphDiscPiResidual (p := p) P (fun j ↦ (d j).residual)
  let σ : RealCompactDiscW1p (p := p) (graphDiscPiPlanes P) →L[ℝ] (ℝ × ℝ) :=
    graphDiscPiSlice (p := p) P e N.slice
  let C₀ := graphStageDiscNativeMarkedOpenChart s P e he b k p₀ N.slice
    (fun j ↦ (d j).residual) α g
  have hCU (x : {x : σ.ker // f x.val = 0}) (hx : x.val.val ∈ D.U) : x ∈ C₀.source := by
    rw [graphStageDiscNativeMarkedOpenChart_source,
      graphDiscNativeMarkedPiOpenChart_source P e N.slice (fun j ↦ (d j).residual)
        (fun j ↦ (d j).U) α g hαS hgS]
    exact graphDiscPiPhysicalSlicedSection_factor_mem P (fun _ ↦ J₂)
      (graphStageGroupedStructure (E := E)) graphStageGroupedStructure_apply
      centre (graphStageNativeEdgeSupport s) κ d e N hactive hconstant x.val.val hx
  let C := graphDiscMarkedChartRestrict
    (X := RealCompactDiscW1p (p := p) (graphDiscPiPlanes P)) σ.ker f C₀ D.U
  have hCS : C.source = {x | x.val.val ∈ D.U} :=
    graphDiscMarkedChartRestrict_source
      (X := RealCompactDiscW1p (p := p) (graphDiscPiPlanes P)) σ.ker f C₀ D.U D.open_U hCU
  let R := graphStageRegroupLinear (E := E)
  let Ψ := graphStageRegroupDiffeomorph (E := E)
  let : NormedSpace ℝ (RealCompactDiscW1p (p := p)
      (graphDiscRegroupPlanes R (graphDiscPiPlanes P))) :=
    SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ)
      (RealCompactDiscW1p (p := p) (graphDiscRegroupPlanes R (graphDiscPiPlanes P)))
  let A := graphDiscRegroupDomain (p := p) R (graphDiscPiPlanes P)
  let T := graphDiscTargetEquiv (p := p) R.symm.toContinuousLinearEquiv
    (surfaceMeasure compactDiscNorm openDisc)
  let D' := graphDiscRegroupPhysicalSlicedSection R Ψ (graphDiscPiPlanes P)
    (potentialProductStructure (Dart E)) (graphStageGroupedStructure (E := E))
    (fun y w ↦ SmoothAlmostComplexStructure.mfderiv_pullback_apply Ψ.symm
      (potentialProductStructure (Dart E)) y w)
    (fun z j ↦ centre j z) (Set.pi Set.univ (graphStageNativeEdgeSupport s)) (∑ j, κ j) D
  let Q := graphDiscRegroupMarkedOpenChart A T σ f C
  let c₀ : (j : {j : E // j ≠ e}) → graphStageNativeEdgeSupport s j.val :=
    fun j ↦ graphStageNativeBoundaryHomeomorph s p₀ j.val
  let u := graphStageNativeMarkedProduct s e he b k p₀ u₀ c₀
  have hcentre : Ψ.symm ∘ (fun z j ↦ centre j z) = u.map.val.toFun := by
    funext z
    apply Ψ.injective
    change Ψ (Ψ.symm (fun j ↦ centre j z)) = Ψ (u.map.val z)
    rw [Ψ.apply_symm_apply, graphStageNativeMarkedProduct_grouped]
    funext j
    by_cases hj : j = e
    · subst j
      rw [Function.update_self]
      exact ite_eq_left rfl
    · rw [Function.update_of_ne hj]
      have hp := congrArg Subtype.val
        (graphStageNativeMarkedPoint_inactive s e he b k p₀ (Quotient.mk _ u₀) c₀ ⟨j,hj⟩)
      exact (ite_eq_right hj).trans hp.symm
  have hsupport : Ψ ⁻¹' Set.pi Set.univ (graphStageNativeEdgeSupport s) = edgeStage s := by
    ext x
    constructor
    · intro hx j
      have hp := hx j (Set.mem_univ j)
      change (x (j,false), x (j,true)) ∈ graphStageNativeEdgeSupport s j at hp
      by_cases hj : j ∈ s
      · simpa only [graphStageNativeEdgeSupport, mem_ofPred_eq, ite_eq_left hj] using hp
      · have ht : x (j,false) ∈ roundDiscSphereEquator ∧ x (j,true) ∈ roundDiscSphereEquator := by
          simpa only [graphStageNativeEdgeSupport, mem_ofPred_eq, ite_eq_right hj] using hp
        rw [ite_eq_right hj]
        intro a
        cases a
        · exact ht.1
        · exact ht.2
    · intro hx j _
      change (x (j,false), x (j,true)) ∈ graphStageNativeEdgeSupport s j
      by_cases hj : j ∈ s
      · simpa only [graphStageNativeEdgeSupport, mem_ofPred_eq, ite_eq_left hj] using hx j
      · have ht : ∀ a : Bool, (x (j,a) : Vec3) 2 = 0 := by
          simpa only [ite_eq_right hj] using hx j
        simpa only [graphStageNativeEdgeSupport, mem_ofPred_eq, ite_eq_right hj,
          roundDiscSphereEquator] using And.intro (ht false) (ht true)
  let D'' : GraphDiscPhysicalSlicedSection (p := p)
      (graphDiscRegroupPlanes R (graphDiscPiPlanes P)) (potentialProductStructure (Dart E))
      u.map.val.toFun (edgeStage s) (∑ j, κ j) :=
    { D' with map_zero := D'.map_zero.trans hcentre
              boundary := fun x hx w ↦ hsupport ▸ D'.boundary x hx w }
  let β := graphRegroupingStageEdgeBrane s
  have hβ : ∀ j, IsSmoothEmbedding (β j).model
      ((𝓡 2).prod (𝓡 2)) ∞ (β j).embedding :=
    fun j ↦ graphRegroupingStageEdgeBrane_isSmoothEmbedding s j
  have hπ := graphRegroupingPi_physicalClauses P (fun _ ↦ J₂)
    (graphStageGroupedStructure (E := E)) graphStageGroupedStructure_apply
    centre (graphStageNativeEdgeSupport s) β κ d e N hactive hconstant hgeometry
    (fun j ↦ (hβ j).contMDiff)
  have heπ := graphRegroupingPiBrane_isSmoothEmbedding β hβ
  have hr := graphRegroupingRegroup_physicalClauses R Ψ (graphDiscPiPlanes P)
    (potentialProductStructure (Dart E)) (graphStageGroupedStructure (E := E))
    (fun y w ↦ SmoothAlmostComplexStructure.mfderiv_pullback_apply Ψ.symm
      (potentialProductStructure (Dart E)) y w)
    (fun z j ↦ centre j z) (Set.pi Set.univ (graphStageNativeEdgeSupport s))
    (∑ j, κ j) D (graphRegroupingPiBrane β) hπ heπ.contMDiff
    graphRegroupingStage_inverse_mfderiv
  have hpull : GraphRegroupingPhysicalClauses
      (graphRegroupingPullbackBrane Ψ (graphRegroupingPiBrane β))
      D''.toGraphDiscSlicedRegularSection.toGraphDiscRegularSection.toGraphDiscSection :=
    ⟨hr.boundary_tangent, hr.state_variation, hr.frame_bounds⟩
  have hsupp : (graphRegroupingPullbackBrane Ψ (graphRegroupingPiBrane β)).support =
      (nativeStageBrane s).support := by
    rw [graphRegroupingPullbackBrane_support, graphRegroupingPiBrane_support,
      nativeStageBrane_support]
    change Ψ ⁻¹' Set.pi Set.univ (fun j ↦ (graphRegroupingStageEdgeBrane s j).support) = edgeStage s
    simp_rw [graphRegroupingStageEdgeBrane_support]
    exact hsupport
  have hwhole : GraphRegroupingPhysicalClauses (nativeStageBrane s)
      D''.toGraphDiscSlicedRegularSection.toGraphDiscRegularSection.toGraphDiscSection :=
    GraphRegroupingPhysicalClauses.of_support_eq _ _
      (graphRegroupingPullbackBrane_isSmoothEmbedding Ψ _ heπ)
      (nativeStageParam_isLagrangianEmbedding s).isSmoothEmbedding hsupp hpull
  refine ⟨{
    toGraphDiscPhysicalSlicedSection := D''
    reference_mark := ?_
    zeroChart := Q
    zeroChart_source := ?_
    zeroChart_at_zero := ?_
    zeroChart_physical := ?_ }, ?_, ?_⟩
  · change (graphStageNativeMarkedProduct s e he b k p₀ u₀ c₀).mark 0 = _
    rw [graphStageNativeMarkedProduct_mark]
    exact hu₀
  · exact graphDiscRegroupMarkedOpenChart_source A T σ f C D.U hCS
  · change C₀ (graphDiscRegroupSlicedZeroHomeomorph A T σ f ⟨0, D''.residual_zero⟩) = _
    have hz : graphDiscRegroupSlicedZeroHomeomorph A T σ f ⟨0, D''.residual_zero⟩ =
        (⟨0, D.residual_zero⟩ : {x : σ.ker // f x.val = 0}) := by
      apply Subtype.ext
      apply Subtype.ext
      exact A.map_zero
    rw [hz]
    have hzA : (graphDiscPiSlicedZeroHomeomorph P e N.slice (fun j ↦ (d j).residual)
        (⟨0, D.residual_zero⟩ : {x : σ.ker // f x.val = 0})).1 =
          ⟨0, (d e).residual_zero⟩ := by
      apply Subtype.ext
      apply Subtype.ext
      exact congrFun (graphDiscPiDomainEquiv P).map_zero e
    have hzI (j : {j : E // j ≠ e}) :
        (graphDiscPiSlicedZeroHomeomorph P e N.slice (fun j ↦ (d j).residual)
          (⟨0, D.residual_zero⟩ : {x : σ.ker // f x.val = 0})).2 j =
            ⟨0, (d j.val).residual_zero⟩ := by
      apply Subtype.ext
      exact congrFun (graphDiscPiDomainEquiv P).map_zero j.val
    rw [graphStageDiscNativeMarkedOpenChart_apply_rep s P e he b k p₀ N.slice
      (fun j ↦ (d j).residual) α g _ u₀ (hzA ▸ hα₀)]
    congr 2
    funext j
    rw [hzI]
    exact Subtype.ext (hg₀ j)
  · intro x hx
    let y := graphDiscRegroupSlicedZeroHomeomorph A T σ f x
    have hyU : y.val.val ∈ D.U := by
      have h := hx
      rw [graphDiscRegroupMarkedOpenChart_source A T σ f C D.U hCS] at h
      exact h
    obtain ⟨u, hm, hp, hq⟩ := graphStageDiscNativeMarkedOpenChart_physical s P e he b k p₀
      N.slice (fun j ↦ (d j).residual) α g (fun j ↦ (d j).map) hα hg y (hCU y hyU)
    exact ⟨u, hm, hp, hq⟩
  · exact hwhole
  · let eπ := graphStagePiNativeEvaluation s P e he N.slice
      (fun j ↦ (d j).linearization) (fun j ↦ (d j).U)
      (fun j ↦ (d j).map) eA eIS eIC
    let eR := eπ.sourceEquiv (graphDiscRegroupSliceEquiv A σ) T
    let ev := eR.restrictBase (Subtype.val ⁻¹' D''.U)
      (D''.open_U.preimage continuous_subtype_val) (D''.core_subset D''.zero_core)
    refine ⟨?_⟩
    change GraphDiscNativeEvaluation (X := D''.normalization.slice.ker) (nativeStageModel s) (nativeStageParam s)
      (Subtype.val ⁻¹' D''.U) (fun x z ↦ D''.map x.val z)
      (D''.linearization.comp D''.normalization.slice.ker.subtypeL)
    exact ev

end JainFirst.NativeInterface.V2
