module

public import JainFirst.Pairwise.StageBraneGeometry
public import JainFirst.Floer.V4.PairExistence.GraphBraneRotationLift
import all JainFirst.Floer.V4.PairExistence.GraphAxisRotation
import all JainFirst.Floer.V4.PairExistence.GraphBraneRotationLift
import all JainFirst.Pairwise.StageBraneGeometry

/-!
# Rotation lifts of the actual intermediate-stage boundary tangents

The same literal ambient rotation used by the original graph strip chart
works at intermediate stages. Active antidiagonal factors use equal axes
on both darts, while inactive equators use their normal axes. These two
claims are read from the derivative of the native stage embedding.
-/

public noncomputable section

open Function Manifold Matrix Set TauCeti WithLp
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E : Type} [Fintype E] [DecidableEq E]

local notation "Dt" => Dart E
local notation "Mₛ" => (Dt → UnitSphere)
local notation "Iₛ" => sphereProductModel Dt
local notation "R³" => (Fin 3 → ℝ)
local notation "Raw" => (Dt → R³)

/-- The diagonal axis on an active pair and the normal axis on each remaining
circle are expressed as the same polynomial cross-product lift of the tangent. -/
def mixedStageBoundaryAxes (x w : Raw) : Raw := fun d ↦ x d ⨯₃ w d

/-- A stage axis preserves every literal factor. -/
def MixedStageBoundaryAxesCompatible (stage : Finset E) (a : Raw) : Prop :=
  ∀ e, if e ∈ stage then a (e, true) = a (e, false)
    else ∀ b : Bool, a (e, b) 0 = 0 ∧ a (e, b) 1 = 0

/-- Exponentiating any such axis stays on the actual intermediate-stage support. -/
theorem graphAxisRotation_mem_edgeStage (stage : Finset E) (a : Raw)
    (ha : MixedStageBoundaryAxesCompatible stage a) (t : ℝ) (x : Mₛ)
    (hx : x ∈ edgeStage stage) : graphAxisRotation a t x ∈ edgeStage stage := by
  intro e
  have hA := ha e
  have hX := hx e
  by_cases he : e ∈ stage
  · rw [ite_eq_left he] at hA hX ⊢
    apply ofLp_injective (p := 2)
    rw [ofLp_neg, graphAxisRotation_coordinates, graphAxisRotation_coordinates,
      hA, hX, ofLp_neg, mulVec_neg]
  · rw [ite_eq_right he] at hA hX ⊢
    intro b
    rw [graphAxisRotation_coordinate_two a t x (e, b) (hA b).1 (hA b).2]
    exact hX b

omit [Fintype E] in
private theorem mixedStage_rawActive (stage : Finset E) (e : E) (he : e ∈ stage)
    (p : NativeStageCarrier stage) :
    ofLp (nativeStageParam stage p (e, true) : Vec3) =
      -ofLp (nativeStageParam stage p (e, false) : Vec3) := by
  have h := (range_nativeStageParam stage ▸ mem_range_self p : nativeStageParam stage p ∈ edgeStage stage) e
  rw [ite_eq_left he] at h
  rw [h, ofLp_neg]

omit [Fintype E] in
private theorem mixedStage_rawInactive (stage : Finset E) (d : Dt) (hd : d.1 ∉ stage)
    (p : NativeStageCarrier stage) : (ofLp (nativeStageParam stage p d : Vec3)) 2 = 0 := by
  have h := (range_nativeStageParam stage ▸ mem_range_self p : nativeStageParam stage p ∈ edgeStage stage) d.1
  rw [ite_eq_right hd] at h
  exact h d.2

private theorem mixedStage_velocityActive (stage : Finset E) (e : E) (he : e ∈ stage)
    (p : NativeStageCarrier stage) (v : TangentSpace (nativeStageModel stage) p) :
    let x := nativeStageParam stage p
    let w := mfderiv (nativeStageModel stage) Iₛ (nativeStageParam stage) p v
    dartRawTangent x w (e, true) = -dartRawTangent x w (e, false) := by
  let I' := nativeStageModel stage
  let f (d : Dt) (q : NativeStageCarrier stage) := ofLp (nativeStageParam stage q d : Vec3)
  let N : R³ →L[ℝ] R³ := -(ContinuousLinearMap.id ℝ R³)
  have hmono := contMDiff_nativeStageParam stage
  have hfalse : ContMDiff I' 𝓘(ℝ, R³) ∞ (f (e, false)) :=
    contMDiff_unitSphere_raw.comp ((contMDiff_apply (i := (e, false))).comp hmono)
  have heq : f (e, true) = N ∘ f (e, false) := funext (mixedStage_rawActive stage e he)
  dsimp only
  rw [dartRawTangent_mfderiv _ _ (hmono.mdifferentiableAt (by simp)),
    dartRawTangent_mfderiv _ _ (hmono.mdifferentiableAt (by simp))]
  change mvfderiv I' (f (e, true)) p v = -mvfderiv I' (f (e, false)) p v
  rw [heq, mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply,
    mfderiv_comp p N.differentiableAt.mdifferentiableAt (hfalse.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  rfl

private theorem mixedStage_velocityInactive (stage : Finset E) (d : Dt) (hd : d.1 ∉ stage)
    (p : NativeStageCarrier stage) (v : TangentSpace (nativeStageModel stage) p) :
    let x := nativeStageParam stage p
    let w := mfderiv (nativeStageModel stage) Iₛ (nativeStageParam stage) p v
    dartRawTangent x w d 2 = 0 := by
  let I' := nativeStageModel stage
  let f (q : NativeStageCarrier stage) := ofLp (nativeStageParam stage q d : Vec3)
  let L : R³ →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have hmono := contMDiff_nativeStageParam stage
  have hf : ContMDiff I' 𝓘(ℝ, R³) ∞ f :=
    contMDiff_unitSphere_raw.comp ((contMDiff_apply (i := d)).comp hmono)
  have heq : L ∘ f = fun _ ↦ (0 : ℝ) := funext (mixedStage_rawInactive stage d hd)
  have hD := mfderiv_comp p L.differentiableAt.mdifferentiableAt (hf.mdifferentiableAt (by simp))
  rw [heq, mfderiv_const, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hD
  dsimp only
  rw [dartRawTangent_mfderiv _ _ (hmono.mdifferentiableAt (by simp)), mvfderiv_apply_eq_mfderiv_apply]
  exact (DFunLike.congr_fun hD v).symm

/-- The actual raw tangent of the intermediate-stage embedding supplies a
compatible axis for every factor, including at the poles of active spheres. -/
theorem mixedStageBoundaryAxes_compatible (stage : Finset E) (p : NativeStageCarrier stage)
    (v : TangentSpace (nativeStageModel stage) p) :
    let x := nativeStageParam stage p
    let w := mfderiv (nativeStageModel stage) Iₛ (nativeStageParam stage) p v
    MixedStageBoundaryAxesCompatible stage
      (mixedStageBoundaryAxes (fun d ↦ ofLp (x d : Vec3)) (dartRawTangent x w)) := by
  let x := nativeStageParam stage p
  let w := mfderiv (nativeStageModel stage) Iₛ (nativeStageParam stage) p v
  change MixedStageBoundaryAxesCompatible stage
    (mixedStageBoundaryAxes (fun d ↦ ofLp (x d : Vec3)) (dartRawTangent x w))
  intro e
  by_cases he : e ∈ stage
  · rw [ite_eq_left he]
    change ofLp (x (e, true) : Vec3) ⨯₃ dartRawTangent x w (e, true) =
      ofLp (x (e, false) : Vec3) ⨯₃ dartRawTangent x w (e, false)
    rw [mixedStage_rawActive stage e he p, mixedStage_velocityActive stage e he p v]
    simp [x, w]
  · rw [ite_eq_right he]
    intro b
    let d : Dt := (e, b)
    have hx := mixedStage_rawInactive stage d he p
    have hw := mixedStage_velocityInactive stage d he p v
    constructor
    · change ofLp (x d : Vec3) 1 * dartRawTangent x w d 2 -
        ofLp (x d : Vec3) 2 * dartRawTangent x w d 1 = 0
      rw [hx, hw, mul_zero, zero_mul, sub_zero]
    · change ofLp (x d : Vec3) 2 * dartRawTangent x w d 0 -
        ofLp (x d : Vec3) 0 * dartRawTangent x w d 2 = 0
      rw [hx, hw, mul_zero, zero_mul, sub_zero]

/-- The exact nonlinear rotation of a tangent in the literal stage stays in
that same stage. The tangent comes from the actual embedded brane. -/
theorem mixedStageBoundaryAxes_tangentAt (stage : Finset E) (x : Mₛ)
    (v : TangentSpace Iₛ x) (h : (nativeStageBrane stage).TangentAt x v) (t : ℝ) :
    graphAxisRotation (mixedStageBoundaryAxes (fun d ↦ ofLp (x d : Vec3)) (dartRawTangent x v)) t x ∈
      edgeStage stage := by
  obtain ⟨p, hp, hv⟩ := h
  subst x
  change v ∈ (mfderiv (nativeStageModel stage) Iₛ (nativeStageParam stage) p).range.map
    (LinearMap.id : (Dt → EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (Dt → EuclideanSpace ℝ (Fin 2))) at hv
  rw [Submodule.map_id] at hv
  obtain ⟨w, rfl⟩ := hv
  apply graphAxisRotation_mem_edgeStage stage _ (mixedStageBoundaryAxes_compatible stage p w)
  exact range_nativeStageParam stage ▸ mem_range_self p

end JainFirst.Pairwise
