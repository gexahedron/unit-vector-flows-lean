module

public import JainFirst.Floer.GraphDiscNativeEvaluationPi
public import JainFirst.Floer.GraphStageDiscRegroup
public import JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.Floer.GraphDiscNativeEvaluation
import all JainFirst.Floer.GraphDiscPiEvaluation
import all JainFirst.Floer.GraphDiscPiLiftedEvaluation
import all JainFirst.Floer.GraphStageDiscRegroup
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.Floer.V4.Cards.Generators2Branes
import TauCeti.Geometry.Manifold.ExtChartAt

/-!
# Intrinsic evaluation in the original stage atlas

Sphere factors are read at replaced edges, and the two original circle
coordinates are read at each unreplaced edge.  This directly constructs
the literal native stage carrier and its extended chart, without changing
the atlas through a topological support homeomorphism.
-/

public noncomputable section

open Function Manifold MeasureTheory Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open scoped ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 180000

local instance graphStageDiscIntrinsicEvaluationAssemblyFactorsSubmoduleNormedSpace
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) : NormedSpace ℝ S :=
  SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ) S

variable {E : Type} [Fintype E] [DecidableEq E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "F₂" => EuclideanSpace ℝ (Fin 2)
local notation "F₁" => EuclideanSpace ℝ (Fin 1)
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P

omit [DecidableEq E] in
private theorem stageRegroupInverse_apply (c : E → UnitSphere × UnitSphere)
    (j : E) (b : Bool) :
    (graphStageRegroupDiffeomorph (E := E)).symm c (j, b) =
      if b then (c j).2 else (c j).1 := rfl

/-- Read the original sphere and dart-circle tangent coordinates from
the edge-factor evaluations.  Unused factor coordinates are discarded. -/
@[expose]
def graphStageNativeEvaluationRead (s : Finset E) :
    ((E → F₂) × (E → F₁ × F₁)) →L[ℝ]
      ((s → F₂) × (StageEquatorDart s → F₁)) :=
  let X := (E → F₂) × (E → F₁ × F₁)
  let Lₛ : X →L[ℝ] (E → F₂) :=
    ContinuousLinearMap.fst ℝ (E → F₂) (E → F₁ × F₁)
  let Lcircle : X →L[ℝ] (E → F₁ × F₁) :=
    ContinuousLinearMap.snd ℝ (E → F₂) (E → F₁ × F₁)
  let Rₛ : X →L[ℝ] (s → F₂) := ContinuousLinearMap.pi fun j : s ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E ↦ F₂) j.val).comp Lₛ
  let Rcircle : X →L[ℝ] (StageEquatorDart s → F₁) :=
    ContinuousLinearMap.pi fun d : StageEquatorDart s ↦
      let B : (F₁ × F₁) →L[ℝ] F₁ :=
        if d.val.2 then ContinuousLinearMap.snd ℝ F₁ F₁ else ContinuousLinearMap.fst ℝ F₁ F₁
      (B.comp (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : E ↦ F₁ × F₁) d.val.1)).comp Lcircle
  Rₛ.prod Rcircle

/-- Assemble actual intrinsic factor evaluations into the original stage
brane atlas, on the kernel of the same finite-product sliced operator. -/
def graphStagePiNativeEvaluation
    (s : Finset E) (P : E → ℂ → Submodule ℝ (F₂ × F₂))
    (e : E) (he : e ∉ s) (σ : W(P e) →L[ℝ] (ℝ × ℝ))
    (A : ∀ j, W(P j) →L[ℝ] Lp (F₂ × F₂) p μ)
    (U : ∀ j, Set W(P j)) (m : ∀ j, W(P j) → ℂ → UnitSphere × UnitSphere)
    (eA : GraphDiscNativeEvaluation (X := σ.ker) ((𝓡 1).prod (𝓡 1))
      (fun z : Circle × Circle ↦ (equatorBraneParam z.1, equatorBraneParam z.2))
      (Subtype.val ⁻¹' U e) (fun x z ↦ m e x.val z) ((A e).comp σ.ker.subtypeL))
    (eIS : ∀ j : {j : E // j ≠ e}, j.val ∈ s →
      GraphDiscNativeEvaluation (𝓡 2) (fun z : UnitSphere ↦ (z, -z))
        (U j.val) (m j.val) (A j.val))
    (eIC : ∀ j : {j : E // j ≠ e}, j.val ∉ s →
      GraphDiscNativeEvaluation ((𝓡 1).prod (𝓡 1))
        (fun z : Circle × Circle ↦ (equatorBraneParam z.1, equatorBraneParam z.2))
        (U j.val) (m j.val) (A j.val)) :
    GraphDiscNativeEvaluation (X := (graphDiscPiSlice P e σ).ker) (nativeStageModel s) (nativeStageParam s) Set.univ
      (fun x : (graphDiscPiSlice P e σ).ker ↦ fun z ↦
        (graphStageRegroupDiffeomorph (E := E)).symm
          (fun j ↦ m j (graphDiscPiDomainEquiv P x.val j) z))
      ((graphDiscPiDerivative P A).comp (graphDiscPiSlice P e σ).ker.subtypeL) := by
  let G := graphDiscPiSliceEquiv P e σ
  let inactive (j : s) : {j : E // j ≠ e} := ⟨j.val, fun h ↦ he (h ▸ j.property)⟩
  let UI (j : {j : E // j ≠ e}) : Set W(P j.val) :=
    if h : j.val ∈ s then (eIS j h).region else (eIC j h).region
  let yS (j : s) : UnitSphere := (eIS (inactive j) j.property).centre
  let yC (j : {j : E // j ∉ s}) : Circle × Circle :=
    if h : j.val = e then eA.centre else (eIC ⟨j.val, h⟩ j.property).centre
  let y : NativeStageCarrier s :=
    (yS, fun d ↦ if d.val.2 then (yC ⟨d.val.1, d.property⟩).2
      else (yC ⟨d.val.1, d.property⟩).1)
  let ES (j : {j : E // j ≠ e}) : W(P j.val) → F₂ :=
    if h : j.val ∈ s then (eIS j h).evaluation else fun _ ↦ 0
  let EC (j : {j : E // j ≠ e}) : W(P j.val) → F₁ × F₁ :=
    if h : j.val ∈ s then fun _ ↦ 0 else (eIC j h).evaluation
  let LS (j : {j : E // j ≠ e}) : W(P j.val) →L[ℝ] F₂ :=
    if h : j.val ∈ s then (eIS j h).derivative else 0
  let LC (j : {j : E // j ≠ e}) : W(P j.val) →L[ℝ] F₁ × F₁ :=
    if h : j.val ∈ s then 0 else (eIC j h).derivative
  let evalS := graphDiscPiMarkedEvaluation P e σ (fun _ ↦ (0 : F₂)) ES
  let evalC := graphDiscPiMarkedEvaluation P e σ eA.evaluation EC
  let DS := graphDiscPiMarkedEvaluationDerivative P e σ (0 : σ.ker →L[ℝ] F₂) LS
  let DC := graphDiscPiMarkedEvaluationDerivative P e σ eA.derivative LC
  let R := graphStageNativeEvaluationRead s
  let X := (graphDiscPiSlice P e σ).ker
  let eval : X → ((s → F₂) × (StageEquatorDart s → F₁)) :=
    fun x ↦ R (evalS x, evalC x)
  let D : X →L[ℝ] ((s → F₂) × (StageEquatorDart s → F₁)) := R.comp (DS.prod DC)
  have hS : HasFDerivAt evalS DS 0 := by
    apply graphDiscPiMarkedEvaluation_hasFDerivAt
    · exact hasFDerivAt_const (𝕜 := ℝ) (0 : F₂) (0 : σ.ker)
    · intro j
      by_cases hj : j.val ∈ s
      · simpa only [ES, LS, dite_eq_left hj] using (eIS j hj).hasFDerivAt_zero
      · simpa only [ES, LS, dite_eq_right hj] using
          (hasFDerivAt_const (𝕜 := ℝ) (0 : F₂) (0 : W(P j.val)))
  have hC : HasFDerivAt evalC DC 0 := by
    apply graphDiscPiMarkedEvaluation_hasFDerivAt
    · exact eA.hasFDerivAt_zero
    · intro j
      by_cases hj : j.val ∈ s
      · simpa only [EC, LC, dite_eq_left hj] using
          (hasFDerivAt_const (𝕜 := ℝ) (0 : F₁ × F₁) (0 : W(P j.val)))
      · simpa only [EC, LC, dite_eq_right hj] using (eIC j hj).hasFDerivAt_zero
  have hEvalS0 : evalS 0 = 0 := by
    funext j
    by_cases hj : j = e
    · simp only [evalS, graphDiscPiMarkedEvaluation, dite_eq_left hj, Pi.zero_apply]
    · by_cases hs : j ∈ s
      · simpa only [evalS, graphDiscPiMarkedEvaluation, dite_eq_right hj, map_zero,
          Prod.snd_zero, Pi.zero_apply, ES, dite_eq_left hs] using (eIS ⟨j, hj⟩ hs).evaluation_zero
      · simp only [evalS, graphDiscPiMarkedEvaluation, dite_eq_right hj, ES, dite_eq_right hs,
          Pi.zero_apply]
  have hEvalC0 : evalC 0 = 0 := by
    funext j
    by_cases hj : j = e
    · simpa only [evalC, graphDiscPiMarkedEvaluation, dite_eq_left hj, map_zero,
        Prod.fst_zero, Pi.zero_apply] using eA.evaluation_zero
    · by_cases hs : j ∈ s
      · simp only [evalC, graphDiscPiMarkedEvaluation, dite_eq_right hj, EC, dite_eq_left hs,
          Pi.zero_apply]
      · simpa only [evalC, graphDiscPiMarkedEvaluation, dite_eq_right hj, map_zero,
          Prod.snd_zero, Pi.zero_apply, EC, dite_eq_right hs] using (eIC ⟨j, hj⟩ hs).evaluation_zero
  have hyC (j : {j : E // j ∉ s}) :
      (equatorBraneParam (yC j).1, equatorBraneParam (yC j).2) = m j.val 0 1 := by
    by_cases hj : j.val = e
    · subst e
      simpa only [yC, dite_eq_left rfl, Submodule.coe_zero] using eA.centre_map
    · simpa only [yC, dite_eq_right hj] using (eIC ⟨j.val, hj⟩ j.property).centre_map
  have hPair : HasFDerivAt (fun x : X ↦ (evalS x, evalC x)) (DS.prod DC) (0 : X) :=
    HasFDerivAt.prodMk (𝕜 := ℝ) (E := X) (F := E → F₂) (G := E → F₁ × F₁) hS hC
  have hD : HasFDerivAt eval D (0 : X) := by
    exact ContinuousLinearMap.comp_hasFDerivAt (𝕜 := ℝ) (E := X)
      (F := (E → F₂) × (E → F₁ × F₁))
      (G := (s → F₂) × (StageEquatorDart s → F₁))
      (f := fun x : X ↦ (evalS x, evalC x)) (f' := DS.prod DC) (x := (0 : X)) R hPair
  refine {
    region := G ⁻¹' (eA.region ×ˢ Set.pi Set.univ UI)
    open_region := (eA.open_region.prod
      (isOpen_set_pi finite_univ (fun j _ ↦ ?_))).preimage G.continuous
    zero_mem := ?_
    region_subset := fun _ _ ↦ Set.mem_univ _
    centre := y
    centre_map := ?_
    evaluation := eval
    evaluation_zero := by change R (evalS 0, evalC 0) = 0; rw [hEvalS0, hEvalC0]; exact R.map_zero
    lift := ?_
    derivative := D
    hasFDerivAt_zero := hD
    kernel_onto := ?_ }
  · by_cases hj : j.val ∈ s
    · simpa only [UI, dite_eq_left hj] using (eIS j hj).open_region
    · simpa only [UI, dite_eq_right hj] using (eIC j hj).open_region
  · change G 0 ∈ eA.region ×ˢ Set.pi Set.univ UI
    rw [G.map_zero]
    refine ⟨eA.zero_mem, fun j _ ↦ ?_⟩
    by_cases hj : j.val ∈ s
    · simpa only [UI, dite_eq_left hj, Prod.snd_zero, Pi.zero_apply] using (eIS j hj).zero_mem
    · simpa only [UI, dite_eq_right hj, Prod.snd_zero, Pi.zero_apply] using (eIC j hj).zero_mem
  · funext ⟨j, b⟩
    by_cases hj : j ∈ s
    · have h := (eIS (inactive ⟨j, hj⟩) hj).centre_map
      cases b
      · simpa only [y, yS, nativeStageParam, dite_eq_left hj, Bool.false_eq_true, ite_false,
          stageRegroupInverse_apply, Submodule.coe_zero, map_zero, Pi.zero_apply] using
          congrArg Prod.fst h
      · simpa only [y, yS, nativeStageParam, dite_eq_left hj, ite_true,
          stageRegroupInverse_apply, Submodule.coe_zero, map_zero, Pi.zero_apply] using
          congrArg Prod.snd h
    · have h := hyC ⟨j, hj⟩
      cases b
      · simpa only [y, nativeStageParam, dite_eq_right hj, Bool.false_eq_true, ite_false,
          stageRegroupInverse_apply, Submodule.coe_zero, map_zero, Pi.zero_apply] using
          congrArg Prod.fst h
      · simpa only [y, nativeStageParam, dite_eq_right hj, ite_true,
          stageRegroupInverse_apply, Submodule.coe_zero, map_zero, Pi.zero_apply] using
          congrArg Prod.snd h
  · intro x hx
    have hSx (j : s) : ∃ z : UnitSphere,
        (z, -z) = m j.val (graphDiscPiDomainEquiv P x.val j.val) 1 ∧
        z ∈ (extChartAt (𝓡 2) (yS j)).source ∧
        evalS x j.val = extChartAt (𝓡 2) (yS j) z - extChartAt (𝓡 2) (yS j) (yS j) := by
      have hj : j.val ≠ e := (inactive j).property
      have hu : (G x).2 (inactive j) ∈ (eIS (inactive j) j.property).region := by
        simpa only [UI, inactive, dite_eq_left j.property] using hx.2 (inactive j) (Set.mem_univ _)
      obtain ⟨z, hz, hs, hv⟩ := (eIS (inactive j) j.property).lift ((G x).2 (inactive j)) hu
      refine ⟨z, hz, hs, ?_⟩
      simpa only [evalS, graphDiscPiMarkedEvaluation, dite_eq_right hj, ES,
        dite_eq_left j.property, yS, inactive, G] using hv
    have hCx (j : {j : E // j ∉ s}) : ∃ z : Circle × Circle,
        (equatorBraneParam z.1, equatorBraneParam z.2) =
          m j.val (graphDiscPiDomainEquiv P x.val j.val) 1 ∧
        z ∈ (extChartAt ((𝓡 1).prod (𝓡 1)) (yC j)).source ∧
        evalC x j.val = extChartAt ((𝓡 1).prod (𝓡 1)) (yC j) z -
          extChartAt ((𝓡 1).prod (𝓡 1)) (yC j) (yC j) := by
      by_cases hj : j.val = e
      · subst e
        obtain ⟨z, hz, hs, hv⟩ := eA.lift (G x).1 hx.1
        exact ⟨z, hz, by simpa only [yC, dite_eq_left rfl] using hs,
          by simpa [evalC, graphDiscPiMarkedEvaluation, yC, G] using hv⟩
      · have hu : (G x).2 ⟨j.val, hj⟩ ∈ (eIC ⟨j.val, hj⟩ j.property).region := by
          simpa only [UI, dite_eq_right j.property] using hx.2 ⟨j.val, hj⟩ (Set.mem_univ _)
        obtain ⟨z, hz, hs, hv⟩ := (eIC ⟨j.val, hj⟩ j.property).lift ((G x).2 ⟨j.val, hj⟩) hu
        exact ⟨z, hz, by simpa only [yC, dite_eq_right hj] using hs,
          by simpa only [evalC, graphDiscPiMarkedEvaluation, dite_eq_right hj, EC,
            dite_eq_right j.property, yC] using hv⟩
    choose zS hzS hsS hvS using hSx
    choose zC hzC hsC hvC using hCx
    let z : NativeStageCarrier s :=
      (zS, fun d ↦ if d.val.2 then (zC ⟨d.val.1, d.property⟩).2
        else (zC ⟨d.val.1, d.property⟩).1)
    refine ⟨z, ?_, ?_, ?_⟩
    · funext ⟨j, b⟩
      by_cases hj : j ∈ s
      · have h := hzS ⟨j, hj⟩
        cases b
        · simpa only [z, nativeStageParam, dite_eq_left hj, Bool.false_eq_true, ite_false,
            stageRegroupInverse_apply] using congrArg Prod.fst h
        · simpa only [z, nativeStageParam, dite_eq_left hj, ite_true,
            stageRegroupInverse_apply] using congrArg Prod.snd h
      · have h := hzC ⟨j, hj⟩
        cases b
        · simpa only [z, nativeStageParam, dite_eq_right hj, Bool.false_eq_true, ite_false,
            stageRegroupInverse_apply] using congrArg Prod.fst h
        · simpa only [z, nativeStageParam, dite_eq_right hj, ite_true,
            stageRegroupInverse_apply] using congrArg Prod.snd h
    · rw [nativeStageModel, extChartAt_prod, PartialEquiv.prod_source]
      refine ⟨(graphDiscPi_extChartAt_source yS zS).2 hsS,
        (graphDiscPi_extChartAt_source y.2 z.2).2 ?_⟩
      intro d
      have h := hsC ⟨d.val.1, d.property⟩
      rw [extChartAt_prod, PartialEquiv.prod_source] at h
      cases hb : d.val.2
      · simpa only [y, z, hb, Bool.false_eq_true, ite_false] using h.1
      · simpa only [y, z, hb, ite_true] using h.2
    · rw [nativeStageModel, extChartAt_prod_apply, extChartAt_prod_apply]
      apply Prod.ext
      · funext j
        exact hvS j
      · funext d
        have h := hvC ⟨d.val.1, d.property⟩
        rw [extChartAt_prod_apply, extChartAt_prod_apply] at h
        cases hb : d.val.2
        · simpa only [eval, R, graphStageNativeEvaluationRead, y, z, hb,
            ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
            ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
            Bool.false_eq_true, ite_false, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
            graphDiscPi_extChartAt_apply] using congrArg Prod.fst h
        · simpa only [eval, R, graphStageNativeEvaluationRead, y, z, hb,
            ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
            ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
            ite_true, Prod.snd_sub, Pi.sub_apply,
            graphDiscPi_extChartAt_apply] using congrArg Prod.snd h
  · intro v
    obtain ⟨xA, hxA, hvA⟩ := eA.kernel_onto (v.2 ⟨(e, false), he⟩, v.2 ⟨(e, true), he⟩)
    have hi (j : {j : E // j ≠ e}) : ∃ x : W(P j.val), A j.val x = 0 ∧
        (∀ h : j.val ∈ s, (eIS j h).derivative x = v.1 ⟨j.val, h⟩) ∧
        (∀ h : j.val ∉ s, (eIC j h).derivative x =
          (v.2 ⟨(j.val, false), h⟩, v.2 ⟨(j.val, true), h⟩)) := by
      by_cases hj : j.val ∈ s
      · obtain ⟨x, hx, hv⟩ := (eIS j hj).kernel_onto (v.1 ⟨j.val, hj⟩)
        exact ⟨x, hx, fun _ ↦ hv, fun h ↦ False.elim (h hj)⟩
      · obtain ⟨x, hx, hv⟩ := (eIC j hj).kernel_onto
          (v.2 ⟨(j.val, false), hj⟩, v.2 ⟨(j.val, true), hj⟩)
        exact ⟨x, hx, fun h ↦ False.elim (hj h), fun _ ↦ hv⟩
    choose xI hxI hvIS hvIC using hi
    let x := G.symm (xA, xI)
    have hG : G x = (xA, xI) := G.apply_symm_apply _
    refine ⟨x, (graphDiscPiDerivative_eq_zero P A x.val).2 ?_, ?_⟩
    · intro j
      by_cases hj : j = e
      · subst j
        rw [← graphDiscPiSliceEquiv_active P e σ x]
        change A e (G x).1.val = 0
        rw [hG]
        exact hxA
      · rw [← graphDiscPiSliceEquiv_inactive P e σ x ⟨j, hj⟩]
        change A j ((G x).2 ⟨j, hj⟩) = 0
        rw [hG]
        exact hxI ⟨j, hj⟩
    · have hDS (j : s) : DS x j.val = v.1 j := by
        have hj := (inactive j).property
        dsimp only [DS]
        unfold graphDiscPiMarkedEvaluationDerivative
        rw [ContinuousLinearMap.pi_apply, dite_eq_right hj]
        change LS ⟨j.val, hj⟩ ((G x).2 ⟨j.val, hj⟩) = _
        rw [hG]
        simpa only [LS, dite_eq_left j.property] using hvIS ⟨j.val, hj⟩ j.property
      have hDC (j : {j : E // j ∉ s}) : DC x j.val =
          (v.2 ⟨(j.val, false), j.property⟩, v.2 ⟨(j.val, true), j.property⟩) := by
        by_cases hj : j.val = e
        · subst e
          dsimp only [DC]
          unfold graphDiscPiMarkedEvaluationDerivative
          rw [ContinuousLinearMap.pi_apply, dite_eq_left rfl]
          change eA.derivative ((G x).1) = _
          rw [hG]
          exact hvA
        · dsimp only [DC]
          unfold graphDiscPiMarkedEvaluationDerivative
          rw [ContinuousLinearMap.pi_apply, dite_eq_right hj]
          change LC ⟨j.val, hj⟩ ((G x).2 ⟨j.val, hj⟩) = _
          rw [hG]
          simpa only [LC, dite_eq_right j.property] using hvIC ⟨j.val, hj⟩ j.property
      apply Prod.ext
      · funext j
        exact hDS j
      · funext d
        rcases d with ⟨⟨j, b⟩, hj⟩
        have h := hDC ⟨j, hj⟩
        cases b
        · simpa only [D, R, graphStageNativeEvaluationRead,
            ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
            ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
            Bool.false_eq_true, ite_false] using congrArg Prod.fst h
        · simpa only [D, R, graphStageNativeEvaluationRead,
            ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
            ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
            ite_true] using congrArg Prod.snd h

end JainFirst.NativeInterface.V2
