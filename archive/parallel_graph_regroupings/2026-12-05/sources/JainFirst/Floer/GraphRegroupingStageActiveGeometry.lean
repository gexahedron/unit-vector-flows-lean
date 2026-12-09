module

public import JainFirst.Floer.GraphStageDiscIntrinsicEvaluationAttachment
public import JainFirst.Floer.GraphStageDiscActiveMarkedProduct
public import JainFirst.Floer.GraphStageDiscActiveMarkedZero
public import JainFirst.Floer.GraphStageDiscActiveMarkedConstant
public import JainFirst.Floer.GraphDiscPhysicalOrbitProductSection
import all JainFirst.Floer.GraphStageDiscActiveMarkedAttachment
import all JainFirst.Floer.GraphStageDiscActiveMarkedProduct
import all JainFirst.Floer.GraphStageDiscActiveMarkedZero
import all JainFirst.Floer.GraphStageDiscActiveMarkedScalar
import all JainFirst.Floer.GraphStageDiscActiveMarkedGeometry
import all JainFirst.Floer.GraphDiscPhysicalOrbitProductSection
import all JainFirst.Floer.GraphActiveDiscPhysicalOrbit
import all JainFirst.Floer.GraphActiveDiscSliceNormalization
import all JainFirst.Floer.GraphCliffordDiscTube
import all JainFirst.Floer.GraphDiscSliceNormalization
import all JainFirst.Floer.GraphDiscPiSlicedRegularity
import all JainFirst.Floer.GraphDiscRightSliceNormalization
import all JainFirst.Floer.RoundDiscProductLinearization
import all JainFirst.Floer.RoundDiscProductZeroDomain
import all JainFirst.Floer.RoundDiscProductSection
import all JainFirst.Floer.RoundDiscProductTube
import all JainFirst.Floer.RoundDiscProductEquatorNativeFredholm
import all JainFirst.Floer.RoundDiscProductEquatorNativeTube
import all JainFirst.Floer.GraphStageDiscTube

public import JainFirst.Floer.GraphRegroupingStageGeometryBranes
import all JainFirst.Floer.GraphRegroupingStageGeometryBranes
public import JainFirst.Floer.GraphRegroupingActiveGeometryCircle
public import JainFirst.Floer.GraphRegroupingActiveGeometryStageAttachment
import all JainFirst.Floer.GraphRegroupingPhysicalProduct
import all JainFirst.Floer.GraphCliffordDiscSection
import all JainFirst.Floer.GraphActiveDiscRegularity
import all JainFirst.Floer.GraphActiveDiscSlicedSection
import all JainFirst.Floer.GraphStageDiscActiveMarkedConstant
import all JainFirst.Floer.GraphStageDiscIntrinsicEvaluationActive

public import JainFirst.Floer.GraphStageDiscActiveMarkedFactor
public import JainFirst.Floer.GraphStageDiscIntrinsicEvaluationProduct
import all JainFirst.Floer.GraphDiscNativeEvaluation
import all JainFirst.Floer.GraphStageDiscActiveMarkedFactor
import all JainFirst.Floer.GraphDiscNativeMarkedSection
import all JainFirst.Floer.GraphDiscPhysicalOrbit

/-! Attach the original Unit-edge zero chart and actual intrinsic evaluation
to the same physical pair section. The open restriction preserves its
map, frame, residual, derivative, normalization and source directions. -/

public noncomputable section

open Function Manifold MeasureTheory Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance graphRegroupingStageActiveGeometrySubmoduleNormedSpace
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) : NormedSpace ℝ S :=
  SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ) S

variable {E : Type} [Fintype E] [DecidableEq E]
  {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "J₂" => discProductStructure TiltedTorus.sphereStructure TiltedTorus.sphereStructure

local notation "Pₘ" => roundTorusMovingHemisphereDiscNativePlanes
local notation "P꜀" => roundDiscEquatorNativePlanes
local notation "Wₘ" => RoundTorusMovingHemisphereDiscNativeGraph (q := q)
local notation "W꜀" => RoundDiscEquatorNativeGraph (q := q)
local notation "D꜀" => roundDiscEquatorNativeResidual (q := q)
local notation "S" => roundTorusMovingHemisphereDiscNativeSection

/-- Restriction attaches a genuine original quotient germ to precisely
the physical pair section from which its nonlinear zeros were taken. -/
theorem exists_graphRegroupingStageActiveGeometry_of_chart
    (s : Finset E) (e : E) (he : e ∉ s) (b k : Bool) (p₀ : edgeStage s)
    (P : ℂ → Submodule ℝ (F × F)) (centre : ℂ → UnitSphere × UnitSphere)
    (hP : P = graphStageEquatorPairPlanes e b e)
    (hc : centre = fun z ↦ ((graphStageRoundStandardDisc s e he b k p₀).val z (e, false),
      (graphStageRoundStandardDisc s e he b k p₀).val z (e, true)))
    (d : GraphDiscPhysicalSlicedSection (p := (q : ℝ≥0∞)) P J₂ centre
      (roundDiscSphereEquator ×ˢ roundDiscSphereEquator) 4)
    (Γ : GraphRegroupingPhysicalClauses graphRegroupingStageEquatorPairBrane
      d.toGraphDiscSlicedRegularSection.toGraphDiscRegularSection.toGraphDiscSection)
    (ev : GraphDiscNativeEvaluation (X := d.normalization.slice.ker) ((𝓡 1).prod (𝓡 1))
      (Prod.map (fun z : Circle ↦ (roundDiscSphereEquatorPoint z).val)
        (fun z : Circle ↦ (roundDiscSphereEquatorPoint z).val))
      (Subtype.val ⁻¹' d.U) (fun x z ↦ d.map x.val z)
      (d.linearization.comp d.normalization.slice.ker.subtypeL))
    (α : OpenPartialHomeomorph {x : d.normalization.slice.ker // d.residual x.val = 0}
      (DiscModuli (potentialProductStructure (Dart Unit)) 1
        (graphStageNativeActiveClass s e he b k p₀)))
    (hα₀ : (⟨0, d.residual_zero⟩ : {x : d.normalization.slice.ker // d.residual x.val = 0}) ∈ α.source)
    (hαz : α ⟨0, d.residual_zero⟩ = Quotient.mk _ (graphStageActiveMarkedReference s e he b k p₀))
    (hα : ∀ x ∈ α.source,
      ∃ u : MarkedDisc (potentialProductStructure (Dart Unit)) 1
          (graphStageNativeActiveClass s e he b k p₀),
        u.mark 0 = ⟨1, by simp [discBoundary]⟩ ∧
        EqOn (fun z ↦ (u.map.val z ((), false), u.map.val z ((), true)))
          (d.map x.val.val) closedDisc ∧ α x = Quotient.mk _ u) :
    ∃ a : GraphStageDiscActiveMarkedFactor (q := q) s e he b k p₀,
      GraphRegroupingPhysicalClauses graphRegroupingStageEquatorPairBrane
        a.toGraphDiscPhysicalSlicedSection.toGraphDiscSlicedRegularSection.toGraphDiscRegularSection.toGraphDiscSection ∧
      Nonempty (GraphDiscNativeEvaluation (X := a.normalization.slice.ker) ((𝓡 1).prod (𝓡 1))
        (Prod.map (fun z : Circle ↦ (roundDiscSphereEquatorPoint z).val)
          (fun z : Circle ↦ (roundDiscSphereEquatorPoint z).val))
        (Subtype.val ⁻¹' a.U) (fun x z ↦ a.map x.val z)
        (a.linearization.comp a.normalization.slice.ker.subtypeL)) := by
  subst P
  subst centre
  obtain ⟨a,hm,hf,hU,hcore,hr,hlin,hslice,ea⟩ :=
    exists_graphRegroupingStageActiveRetainedIntrinsicFactor_of_chart
      s e he b k p₀ d ev α hα₀ hαz hα
  exact ⟨a, graphRegroupingStageActive_geometry_of_retained
    s e he b k p₀ d a graphRegroupingStageEquatorPairBrane hm hf hU hcore Γ, ea⟩

/-- Construct the entire original active edge attachment from its
actual hemisphere and constant equator analysis, with no supplied
Fredholm, marked quotient or weak recovery premise. -/
theorem exists_graphRegroupingStageActiveGeometry (hq : 2 < q)
    (s : Finset E) (e : E) (he : e ∉ s) (b k : Bool) (p₀ : edgeStage s) :
    ∃ a : GraphStageDiscActiveMarkedFactor (q := q) s e he b k p₀,
      GraphRegroupingPhysicalClauses graphRegroupingStageEquatorPairBrane
        a.toGraphDiscPhysicalSlicedSection.toGraphDiscSlicedRegularSection.toGraphDiscRegularSection.toGraphDiscSection ∧
      Nonempty (GraphDiscNativeEvaluation (X := a.normalization.slice.ker) ((𝓡 1).prod (𝓡 1))
        (Prod.map (fun z : Circle ↦ (roundDiscSphereEquatorPoint z).val)
          (fun z : Circle ↦ (roundDiscSphereEquatorPoint z).val))
        (Subtype.val ⁻¹' a.U) (fun x z ↦ a.map x.val z)
        (a.linearization.comp a.normalization.slice.ker.subtypeL)) := by
  let a (d : Bool) := graphStageBoundaryPhase s e he d false p₀
  have ha (d : Bool) : (roundDiscSphereEquatorPoint (a d)).val = p₀.val (e, d) :=
    graphStageTube_phasePoint s e he d p₀
  have hscalar (b d : Bool) (z : ℂ) :
      (if d = b then OnePoint.homeomorphSphere
          (EquatorDisc.standard k (graphCliffordHemispherePhase k (a d)) z)
        else (roundDiscSphereEquatorPoint (a d)).val) =
        (graphStageRoundStandardDisc s e he b k p₀).val z (e, d) := by
    have h := graphStageTube_scalar_zero hq s e he b k p₀ e he d z
    rw [graphCliffordFactorMap_zero] at h
    simpa only [a, Prod.mk.injEq, true_and, decide_eq_true_eq] using h
  let σ := (graphActiveHemisphereDiscNormalization hq).slice
  cases b
  · let da := graphCliffordActivePhysicalSlicedSection hq k (a false)
    let dc := graphStageActiveEquatorRegularSection hq (a true)
    let d := graphDiscProductPhysicalSlicedSectionLeft
      (graphCliffordFactorPlanes true) P꜀ TiltedTorus.sphereStructure TiltedTorus.sphereStructure
      (graphCliffordFactorMap hq k (a false) true 0) (roundDiscSphereEquatorPoint (a true)).val
      roundDiscSphereEquator roundDiscSphereEquator 3 1 da dc
    let Z := {x : d.normalization.slice.ker // d.residual x.val = 0}
    let x₀ : Z := ⟨0, d.residual_zero⟩
    let H : Z ≃ₜ (GraphStageActiveHemisphereZero hq × (D꜀).ker) :=
      roundDiscProductSlicedZeroHomeomorph σ (S hq) (D꜀)
    let G := roundDiscProductDomainEquiv (p := (q : ℝ≥0∞)) Pₘ P꜀
    have hval (x : Z) : ((H x).1.val.val, (H x).2.val) = G x.val.val :=
      roundDiscProductSlicedZeroHomeomorph_val σ (S hq) (D꜀) x
    have hH₀ : H x₀ = (graphStageActiveHemisphereZeroOrigin hq, 0) := by
      have h := hval x₀
      change ((H x₀).1.val.val, (H x₀).2.val) = G 0 at h
      rw [G.map_zero] at h
      exact Prod.ext (Subtype.ext (Subtype.ext (congrArg Prod.fst h)))
        (Subtype.ext (congrArg Prod.snd h))
    obtain ⟨C, hC₀, hCz, hC⟩ := exists_graphStageActiveFactorZeroChart hq
      s e he false k p₀ (a false) (a true) (ha false) (ha true)
    let α := H.toOpenPartialHomeomorph.trans C
    have hP : (fun z ↦ (graphCliffordFactorPlanes true z).prod (P꜀ z)) =
        graphStageEquatorPairPlanes e false e := by
      funext z
      simp only [graphStageEquatorPairPlanes, Prod.mk.injEq, true_and,
        decide_true, Bool.true_eq_false, decide_false]
      rfl
    have hc : (fun z ↦ (graphCliffordFactorMap hq k (a false) true 0 z,
        (roundDiscSphereEquatorPoint (a true)).val)) =
        (fun z ↦ ((graphStageRoundStandardDisc s e he false k p₀).val z (e, false),
          (graphStageRoundStandardDisc s e he false k p₀).val z (e, true))) := by
      funext z
      apply Prod.ext
      · rw [graphCliffordFactorMap_zero]
        simpa only [ite_true] using hscalar false false z
      · simpa only [Bool.true_eq_false, ite_false] using hscalar false true z
    refine exists_graphRegroupingStageActiveGeometry_of_chart s e he false k p₀ _ _ hP hc d ?_
      (graphStageActivePairNativeEvaluationLeft hq k (a false) (a true)) α ?_ ?_ ?_
    · have hga := graphRegroupingCliffordFactor_geometry hq k (a false) true
      have hgc := graphRegroupingCliffordFactor_geometry hq false (a true) false
      exact graphRegroupingProductLeft_physicalClauses
        (graphCliffordFactorPlanes true) P꜀ TiltedTorus.sphereStructure TiltedTorus.sphereStructure
        (graphCliffordFactorMap hq k (a false) true 0) (roundDiscSphereEquatorPoint (a true)).val
        roundDiscSphereEquator roundDiscSphereEquator 3 1
        roundDiscEquatorEndpointBrane roundDiscEquatorEndpointBrane da dc
        ⟨hga.boundary_tangent,hga.state_variation,hga.frame_bounds⟩
        ⟨hgc.boundary_tangent,hgc.state_variation,hgc.frame_bounds⟩
        contMDiff_roundDiscEquatorEndpointBrane contMDiff_roundDiscEquatorEndpointBrane
    · refine ⟨trivial, ?_⟩
      change H x₀ ∈ C.source
      rw [hH₀]
      exact hC₀
    · change C (H x₀) = _
      rw [hH₀]
      exact hCz
    · intro x hx
      obtain ⟨u, hm, hu, hquot⟩ := hC (H x) hx.2
      refine ⟨u, hm, ?_, hquot⟩
      intro z hz
      change (u.map.val z ((), false), u.map.val z ((), true)) =
        (graphStageActiveHemisphereMap hq k (a false) (G x.val.val).1 z,
          roundDiscEquatorNativeMap hq (a true) (G x.val.val).2 z)
      exact (hu hz).trans (congrArg (fun y : Wₘ × W꜀ ↦
        (graphStageActiveHemisphereMap hq k (a false) y.1 z,
          roundDiscEquatorNativeMap hq (a true) y.2 z)) (hval x))
  · let da := graphCliffordActivePhysicalSlicedSection hq k (a true)
    let dc := graphStageActiveEquatorRegularSection hq (a false)
    let d := graphDiscProductPhysicalSlicedSectionRight
      P꜀ (graphCliffordFactorPlanes true) TiltedTorus.sphereStructure TiltedTorus.sphereStructure
      (roundDiscSphereEquatorPoint (a false)).val (graphCliffordFactorMap hq k (a true) true 0)
      roundDiscSphereEquator roundDiscSphereEquator 1 3 dc da
    let Z := {x : d.normalization.slice.ker // d.residual x.val = 0}
    let x₀ : Z := ⟨0, d.residual_zero⟩
    let H₀ : Z ≃ₜ ((D꜀).ker × GraphStageActiveHemisphereZero hq) :=
      graphStageActiveRightZeroHomeomorph σ (D꜀) (S hq)
    let H := H₀.trans (Homeomorph.prodComm _ _)
    let G := roundDiscProductDomainEquiv (p := (q : ℝ≥0∞)) P꜀ Pₘ
    have hval (x : Z) : ((H x).2.val, (H x).1.val.val) = G x.val.val :=
      graphStageActiveRightZeroHomeomorph_val σ (D꜀) (S hq) x
    have hH₀ : H x₀ = (graphStageActiveHemisphereZeroOrigin hq, 0) := by
      have h := hval x₀
      change ((H x₀).2.val, (H x₀).1.val.val) = G 0 at h
      rw [G.map_zero] at h
      exact Prod.ext (Subtype.ext (Subtype.ext (congrArg Prod.snd h)))
        (Subtype.ext (congrArg Prod.fst h))
    obtain ⟨C, hC₀, hCz, hC⟩ := exists_graphStageActiveFactorZeroChart hq
      s e he true k p₀ (a false) (a true) (ha false) (ha true)
    let α := H.toOpenPartialHomeomorph.trans C
    have hP : (fun z ↦ (P꜀ z).prod (graphCliffordFactorPlanes true z)) =
        graphStageEquatorPairPlanes e true e := by
      funext z
      simp only [graphStageEquatorPairPlanes, Prod.mk.injEq, true_and,
        Bool.false_eq_true, decide_false, decide_true]
      rfl
    have hc : (fun z ↦ ((roundDiscSphereEquatorPoint (a false)).val,
        graphCliffordFactorMap hq k (a true) true 0 z)) =
        (fun z ↦ ((graphStageRoundStandardDisc s e he true k p₀).val z (e, false),
          (graphStageRoundStandardDisc s e he true k p₀).val z (e, true))) := by
      funext z
      apply Prod.ext
      · simpa only [Bool.false_eq_true, ite_false] using hscalar true false z
      · rw [graphCliffordFactorMap_zero]
        simpa only [ite_true] using hscalar true true z
    refine exists_graphRegroupingStageActiveGeometry_of_chart s e he true k p₀ _ _ hP hc d ?_
      (graphStageActivePairNativeEvaluationRight hq k (a true) (a false)) α ?_ ?_ ?_
    · have hga := graphRegroupingCliffordFactor_geometry hq k (a true) true
      have hgc := graphRegroupingCliffordFactor_geometry hq false (a false) false
      exact graphRegroupingProductRight_physicalClauses
        P꜀ (graphCliffordFactorPlanes true) TiltedTorus.sphereStructure TiltedTorus.sphereStructure
        (roundDiscSphereEquatorPoint (a false)).val (graphCliffordFactorMap hq k (a true) true 0)
        roundDiscSphereEquator roundDiscSphereEquator 1 3
        roundDiscEquatorEndpointBrane roundDiscEquatorEndpointBrane dc da
        ⟨hgc.boundary_tangent,hgc.state_variation,hgc.frame_bounds⟩
        ⟨hga.boundary_tangent,hga.state_variation,hga.frame_bounds⟩
        contMDiff_roundDiscEquatorEndpointBrane contMDiff_roundDiscEquatorEndpointBrane
    · refine ⟨trivial, ?_⟩
      change H x₀ ∈ C.source
      rw [hH₀]
      exact hC₀
    · change C (H x₀) = _
      rw [hH₀]
      exact hCz
    · intro x hx
      obtain ⟨u, hm, hu, hquot⟩ := hC (H x) hx.2
      refine ⟨u, hm, ?_, hquot⟩
      intro z hz
      change (u.map.val z ((), false), u.map.val z ((), true)) =
        (roundDiscEquatorNativeMap hq (a false) (G x.val.val).1 z,
          graphStageActiveHemisphereMap hq k (a true) (G x.val.val).2 z)
      exact (hu hz).trans (congrArg (fun y : W꜀ × Wₘ ↦
        (roundDiscEquatorNativeMap hq (a false) y.1 z,
          graphStageActiveHemisphereMap hq k (a true) y.2 z)) (hval x))

end JainFirst.NativeInterface.V2
