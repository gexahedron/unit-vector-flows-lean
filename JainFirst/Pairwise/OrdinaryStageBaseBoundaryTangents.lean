module

public import JainFirst.Pairwise.OrdinaryStageBaseEndTraces
public import JainFirst.Pairwise.GraphVertexEndReadEquiv
public import JainFirst.Pairwise.MixedStageSpatialPlanes
import all JainFirst.Floer.V4.PairExistence.ChordEndRealization
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.TrineLabelManifolds
import all JainFirst.Pairwise.TrineArcLabels
import all TauCeti.Geometry.Manifold.RegularValue.Level

/-! The two original empty-stage curved tangent planes read exactly as
products of the local brane tangents, in both directions. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.OrdinaryStageBase

open Floer Floer.V4 GraphCoefficients TrineAmbient TrineReindex NativeInterface.V2
open JainFirst.Unconditional.PSS

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "U₂" => EuclideanSpace ℝ (Fin 2)
local notation "W" => (Dart E → U₂)
local notation "Z" => (U₂ × (U₂ × U₂))
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ Iₜ)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "IU" => nativeStageModel (∅ : Finset E)
local notation "B" => trineArcBrane
local notation "e" => JainFirst.Unconditional.PSS.vertexDartEquiv G φ
local notation "READ" => vertexEndReadEquiv G φ

private theorem eq_of_vertexEndRead_eq (x y : W)
    (h : ∀ v, vertexEndRead G φ v x = vertexEndRead G φ v y) : x = y := by
  apply (READ).injective
  funext v
  simpa only [vertexEndReadEquiv_apply] using h v

private theorem lowerTuple_at_vertex (a : V → TrineLevel) (v : V) :
    toTuple (blockRestrict e v (vertexBraneParam G φ a)) = (B false).embedding (a v) := by
  change toTuple (fun i ↦ vertexBraneParam G φ a (e ⟨v,i⟩)) = (a v).val
  exact (congrArg toTuple (funext fun i ↦ vertexBraneParam_apply G φ a v i)).trans
    (toTuple_toPi _)

/-- Every vector in the lower product tangent, and only such a vector,
is tangent to the original graph vertex brane. -/
theorem baseLower_tangentAt_iff (a : V → TrineLevel) (w : W) :
    (graphBranes G φ Floer.V2.Label.vertex).TangentAt (vertexBraneParam G φ a) w ↔
      ∀ v, (B false).TangentAt (toTuple (blockRestrict e v (vertexBraneParam G φ a)))
        (vertexEndRead G φ v w) := by
  have hGraph : (graphBranes G φ Floer.V2.Label.vertex).TangentAt (vertexBraneParam G φ a) w ↔
      w ∈ (mfderiv Iᵥ Iₛ (vertexBraneParam G φ) a).range :=
    tangentAt_iff_mem_tangent (graphBranes G φ Floer.V2.Label.vertex)
      (injective_vertexBraneParam G φ) a rfl w
  have ht (v : V) : (B false).TangentAt (toTuple (blockRestrict e v (vertexBraneParam G φ a)))
      (vertexEndRead G φ v w) ↔ vertexEndRead G φ v w ∈
        (mfderiv Iₜ I₃ (Subtype.val : TrineLevel → TrineProduct) (a v)).range :=
    tangentAt_iff_mem_tangent (B false)
      (trineArcBrane_isSmoothEmbedding false).isEmbedding.injective (a v)
      (lowerTuple_at_vertex G φ a v).symm _
  rw [hGraph]
  simp only [ht]
  constructor
  · rintro ⟨u,rfl⟩ v
    exact ⟨u v, base_vertex_trace_mfderiv_tuple G φ a v u⟩
  · intro h
    choose u hu using h
    refine ⟨u,eq_of_vertexEndRead_eq G φ _ _ (fun v ↦ ?_)⟩
    exact (base_vertex_trace_mfderiv_tuple G φ a v u).symm.trans (hu v)

include G φ in
private theorem finrank_stage_empty :
    Module.finrank ℝ ((↑(∅ : Finset E) → U₂) ×
      (StageEquatorDart (∅ : Finset E) → EuclideanSpace ℝ (Fin 1))) =
      Module.finrank ℝ (V → Fin 3 → ℝ) := by
  have hm := nativeStage_half_dimension (∅ : Finset E)
  have hc : Fintype.card (Dart E) = Fintype.card V * 3 :=
    (Fintype.card_congr (e).symm).trans (by simp [Fintype.card_sigma])
  have hA : Module.finrank ℝ W = Fintype.card (Dart E) * 2 := by
    simp [Module.finrank_pi_fintype]
  have hB : Module.finrank ℝ (V → Fin 3 → ℝ) = Fintype.card V * 3 := by
    simp [Module.finrank_pi_fintype]
  rw [hA, hc] at hm
  omega

/-- At the original, literal empty upper stage, all the local tangent
conditions are sufficient as well as necessary. Sufficiency uses equality
of dimensions of the two specific embedded tangent ranges. -/
theorem baseUpper_tangentAt_iff (b : NativeStageCarrier (∅ : Finset E)) (w : W) :
    (nativeStageBrane (∅ : Finset E)).TangentAt (nativeStageParam ∅ b) w ↔
      ∀ v, (B true).TangentAt (toTuple (blockRestrict e v (nativeStageParam ∅ b)))
        (vertexEndRead G φ v w) := by
  let j := nativeStageParam (∅ : Finset E)
  let d : TangentSpace IU b →L[ℝ] W := mfderiv IU Iₛ j b
  let H (v : V) : (Fin 3 → ℝ) →L[ℝ] Z := mfderiv (B true).model I₃ (B true).embedding (baseStageTrineUpper G φ b v)
  let D : (V → Fin 3 → ℝ) →ₗ[ℝ] (V → Z) := LinearMap.piMap (fun v ↦ (H v).toLinearMap)
  let C := (READ).symm.toLinearMap.comp D
  have hD (x : V → Fin 3 → ℝ) (v : V) : D x v = H v (x v) := rfl
  have hCapp (x : V → Fin 3 → ℝ) : C x = (READ).symm (D x) := rfl
  have hC : Injective C := (READ).symm.injective.comp (by
    intro x y he
    funext v
    exact ((trineArcBrane_isSmoothEmbedding true).isImmersion.mfderiv_injective (by simp)
      (baseStageTrineUpper G φ b v)) (congrFun he v))
  have hGraph : (nativeStageBrane (∅ : Finset E)).TangentAt (j b) w ↔ w ∈ d.range :=
    tangentAt_iff_mem_tangent (nativeStageBrane (∅ : Finset E))
      (injective_nativeStageParam ∅) b rfl w
  have ht (v : V) : (B true).TangentAt (toTuple (blockRestrict e v (j b)))
      (vertexEndRead G φ v w) ↔ vertexEndRead G φ v w ∈ (H v).range :=
    tangentAt_iff_mem_tangent (B true)
      (trineArcBrane_isSmoothEmbedding true).isEmbedding.injective (baseStageTrineUpper G φ b v)
      rfl _
  have hread (u : TangentSpace IU b) (v : V) : H v
      (mfderiv IU (B true).model (fun q ↦ baseStageTrineUpper G φ q v) b u) =
      vertexEndRead G φ v (d u) := base_stage_trace_mfderiv_tuple G φ b v u
  have hle : d.range ≤ C.range := by
    rintro y ⟨u,rfl⟩
    refine ⟨fun v ↦ mfderiv IU (B true).model (fun q ↦ baseStageTrineUpper G φ q v) b u, ?_⟩
    apply (READ).injective
    change (READ) ((READ).symm _) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    funext v
    rw [hD, vertexEndReadEquiv_apply]
    exact hread u v
  have hd : Injective d :=
    (nativeStageParam_isLagrangianEmbedding (∅ : Finset E)).isImmersion.mfderiv_injective (by simp) b
  have hRank : Module.finrank ℝ C.range = Module.finrank ℝ d.range := by
    rw [LinearMap.finrank_range_of_inj hC, LinearMap.finrank_range_of_inj hd]
    exact (finrank_stage_empty G φ).symm
  have hEq := Submodule.eq_of_le_of_finrank_le hle hRank.le
  change (nativeStageBrane (∅ : Finset E)).TangentAt (j b) w ↔ _
  refine hGraph.trans ((Iff.of_eq (congrArg (fun Q : Submodule ℝ W ↦ w ∈ Q) hEq)).trans ?_)
  refine (Iff.trans ?_ (forall_congr' ht).symm)
  constructor
  · rintro ⟨u,rfl⟩ v
    refine ⟨u v,?_⟩
    rw [hCapp, ← vertexEndReadEquiv_apply, ContinuousLinearEquiv.apply_symm_apply, hD]
    rfl

  · intro h
    choose u hu using h
    refine ⟨u,?_⟩
    apply (READ).injective
    change (READ) ((READ).symm (D u)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    funext v
    rw [hD, vertexEndReadEquiv_apply]
    exact hu v

/-- The two original empty-stage boundary branes have exactly the local
curved tangent conditions at every point of their support. -/
theorem baseStage_tangentAt_iff (side : Bool) (x : Dart E → UnitSphere)
    (hx : x ∈ (mixedStageBoundaryBrane G φ (∅ : Finset E) side).support) (w : W) :
    (mixedStageBoundaryBrane G φ (∅ : Finset E) side).TangentAt x w ↔
      ∀ v, (B side).TangentAt (toTuple (blockRestrict e v x)) (vertexEndRead G φ v w) := by
  cases side
  · obtain ⟨a,rfl⟩ : x ∈ range (vertexBraneParam G φ) := hx
    exact baseLower_tangentAt_iff G φ a w
  · obtain ⟨b,rfl⟩ : x ∈ range (nativeStageParam (∅ : Finset E)) := hx
    exact baseUpper_tangentAt_iff G φ b w

/-- Testing the local physical supports also detects membership in the
original graph brane. -/
theorem baseStage_support_of_local (side : Bool) (x : Dart E → UnitSphere)
    (h : ∀ v, toTuple (blockRestrict e v x) ∈ (B side).support) :
    x ∈ (mixedStageBoundaryBrane G φ (∅ : Finset E) side).support := by
  cases side
  · change x ∈ (graphBranes G φ Floer.V2.Label.vertex).support
    rw [graphBranes_support]
    change x ∈ G.vertexConstraint
    apply (mem_vertexConstraint_iff G φ x).mpr
    intro v
    have hv := h v
    rw [trineArcBrane_support] at hv
    change toTuple (blockRestrict e v x) ∈ globalTrine at hv
    rw [globalTrine_eq_nativeLabels, toTuple_mem_nativeLabels] at hv
    exact hv
  · change x ∈ (nativeStageBrane (∅ : Finset E)).support
    rw [nativeStageBrane_support]
    have hD (d : Dart E) : (x d : Vec3) 2 = 0 := by
      obtain ⟨⟨v,i⟩,rfl⟩ := (e).surjective d
      have hv := h v
      rw [trineArcBrane_support] at hv
      change toTuple (blockRestrict e v x) ∈ globalEquators at hv
      rw [globalEquators_eq_nativeLabels, toTuple_mem_nativeLabels] at hv
      exact hv i
    intro k
    simp only [Finset.notMem_empty, ite_false]
    exact fun d ↦ hD (k,d)

end JainFirst.Pairwise.OrdinaryStageBase

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseLower_tangentAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseLower_tangentAt_iff

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseUpper_tangentAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseUpper_tangentAt_iff

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStage_tangentAt_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStage_tangentAt_iff

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStage_support_of_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStage_support_of_local
