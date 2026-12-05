module

public import JainFirst.Floer.GraphActiveDiscEndpointStageAttachment
public import JainFirst.Floer.GraphActiveDiscEndpointStageProduct
public import JainFirst.Floer.GraphStageDiscIntrinsicEvaluationProduct
public import JainFirst.Floer.GraphStageDiscActiveMarkedProduct
public import JainFirst.Floer.GraphStageDiscActiveMarkedZero
public import JainFirst.Floer.GraphStageDiscActiveMarkedConstant
public import JainFirst.Floer.GraphDiscPhysicalOrbitProductSection
import all JainFirst.Floer.GraphStageDiscActiveMarkedAttachment
import all JainFirst.Floer.GraphStageDiscActiveMarkedProduct
import all JainFirst.Floer.GraphStageDiscActiveMarkedZero
import all JainFirst.Floer.GraphStageDiscActiveMarkedScalar
import all JainFirst.Floer.GraphStageDiscActiveMarkedGeometry
import all JainFirst.Floer.GraphStageDiscActiveMarkedConstant
import all JainFirst.Floer.GraphDiscPhysicalOrbitProductSection
import all JainFirst.Floer.GraphActiveDiscPhysicalOrbit
import all JainFirst.Floer.GraphActiveDiscSlicedSection
import all JainFirst.Floer.GraphActiveDiscRegularity
import all JainFirst.Floer.GraphActiveDiscSliceNormalization
import all JainFirst.Floer.GraphCliffordDiscSection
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

/-! Every original active graph edge retains its physical endpoint
geometry, original marked quotient and intrinsic evaluation on one
section. Both darts and hemispheres use the actual constructed factors. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 150000

local instance graphActiveDiscEndpointStageFactorSubmoduleNormedSpace
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) : NormedSpace ℝ S :=
  SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ) S

variable {E : Type} [Fintype E] [DecidableEq E]
  {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "Pₘ" => roundTorusMovingHemisphereDiscNativePlanes
local notation "P꜀" => roundDiscEquatorNativePlanes
local notation "Wₘ" => RoundTorusMovingHemisphereDiscNativeGraph (q := q)
local notation "W꜀" => RoundDiscEquatorNativeGraph (q := q)
local notation "D꜀" => roundDiscEquatorNativeResidual (q := q)
local notation "S" => roundTorusMovingHemisphereDiscNativeSection
local notation "J₂" => discProductStructure TiltedTorus.sphereStructure TiltedTorus.sphereStructure
local notation "B₂" => graphDiscEndpointProductBrane roundDiscEquatorEndpointBrane roundDiscEquatorEndpointBrane

/-- Construct the entire original active edge attachment from its
actual hemisphere and constant equator analysis, with no supplied
Fredholm, marked quotient or weak recovery premise. -/
theorem exists_graphStageDiscActiveIntrinsicEndpointFactor (hq : 2 < q)
    (s : Finset E) (e : E) (he : e ∉ s) (b k : Bool) (p₀ : edgeStage s) :
    ∃ a : GraphStageDiscActiveMarkedFactor (q := q) s e he b k p₀,
      Nonempty (GraphDiscNativeEvaluation (X := a.normalization.slice.ker) ((𝓡 1).prod (𝓡 1))
        (Prod.map (fun z : Circle ↦ (roundDiscSphereEquatorPoint z).val)
          (fun z : Circle ↦ (roundDiscSphereEquatorPoint z).val))
        (Subtype.val ⁻¹' a.U) (fun x z ↦ a.map x.val z)
        (a.linearization.comp a.normalization.slice.ker.subtypeL)) ∧
      GraphDiscEndpointGeometry B₂ a.toGraphDiscSection := by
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
    apply exists_graphStageDiscActiveIntrinsicEndpointFactor_of_chart s e he false k p₀ _ _ hP hc d
      B₂ (graphStageActivePairEndpointGeometryLeft hq k (a false) (a true))
      (graphStageActivePairNativeEvaluationLeft hq k (a false) (a true)) α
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
    apply exists_graphStageDiscActiveIntrinsicEndpointFactor_of_chart s e he true k p₀ _ _ hP hc d
      B₂ (graphStageActivePairEndpointGeometryRight hq k (a true) (a false))
      (graphStageActivePairNativeEvaluationRight hq k (a true) (a false)) α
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
