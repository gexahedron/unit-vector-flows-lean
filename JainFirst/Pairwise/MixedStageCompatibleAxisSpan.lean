module

public import JainFirst.Pairwise.MixedStageBoundaryRotation
public import JainFirst.Floer.V4.PairExistence.GraphCompatibleAxisSpan
import all JainFirst.Floer.V4.PairExistence.GraphCompatibleAxisSpan
import all JainFirst.Pairwise.MixedStageBoundaryRotation
import all JainFirst.Floer.V4.PairExistence.TrineRotationAxisLift
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.StageBraneGeometry

/-!
# Fixed compatible rotation axes span the literal intermediate-stage tangent

The active antidiagonal factors use the same axis on both darts. Each
inactive equator uses its fixed normal axis. Both directions of the tangent
characterization are for the embedded intermediate-stage support.
-/

public noncomputable section

open Function Manifold Set TauCeti WithLp
open scoped ContDiff Manifold Matrix Topology

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {E : Type} [Fintype E] [DecidableEq E]

local notation "D" => Dart E
local notation "Raw" => (D → Fin 3 → ℝ)
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "σ" => sphereProductForm D
local notation "dι" => mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D)

/-- The constant finite-dimensional space of stage-compatible axes. -/
def mixedStageCompatibleAxisModule (stage : Finset E) : Submodule ℝ Raw where
  carrier := {a | MixedStageBoundaryAxesCompatible stage a}
  zero_mem' := by
    change MixedStageBoundaryAxesCompatible stage 0
    intro e
    split <;> simp
  add_mem' := by
    intro a b ha hb
    change MixedStageBoundaryAxesCompatible stage (a + b)
    intro e
    have ha' := ha e
    have hb' := hb e
    by_cases he : e ∈ stage
    · rw [ite_eq_left he] at ha' hb' ⊢
      exact congrArg₂ (· + ·) ha' hb'
    · rw [ite_eq_right he] at ha' hb' ⊢
      intro k
      exact ⟨by simp [Pi.add_apply, (ha' k).1, (hb' k).1],
        by simp [Pi.add_apply, (ha' k).2, (hb' k).2]⟩
  smul_mem' := by
    intro c a ha
    change MixedStageBoundaryAxesCompatible stage (c • a)
    intro e
    have ha' := ha e
    by_cases he : e ∈ stage
    · rw [ite_eq_left he] at ha' ⊢
      exact congrArg (c • ·) ha'
    · rw [ite_eq_right he] at ha' ⊢
      intro k
      exact ⟨by simp [Pi.smul_apply, (ha' k).1], by simp [Pi.smul_apply, (ha' k).2]⟩

/-- Genuine geometric rotations in any stage-compatible axis give literal
embedded tangent vectors, for the actual intermediate stage. -/
theorem hamiltonianVectorField_mem_mixedStageTangentAt_of_axis
    (stage : Finset E) (x : P) (hx : x ∈ (nativeStageBrane stage).support)
    (a : Raw) (ha : MixedStageBoundaryAxesCompatible stage a) :
    (nativeStageBrane stage).TangentAt x
      ((σ).hamiltonianVectorField (sphereProductHeight (fun d ↦ toLp 2 (a d))) x) := by
  let L : BraneData Iₛ P := nativeStageBrane stage
  have hL := nativeStageBrane_valid stage
  let : IsManifold L.model ∞ L.carrier := hL.1
  let : L.model.Boundaryless := by
    change (nativeStageModel stage).Boundaryless
    infer_instance
  let f : ℝ → P := fun t ↦ graphAxisRotation a t x
  have hD := graphAxisRotation_deriv_zero a x
  have hx' : x ∈ edgeStage stage := nativeStageBrane_support stage ▸ hx
  have hf : ContMDiff 𝓘(ℝ) Iₛ ∞ f := graphAxisRotation_time_smooth (E := E) a x
  have hsup : ∀ᶠ t in 𝓝 (0 : ℝ), f t ∈ L.support :=
    Filter.Eventually.of_forall fun t ↦ (nativeStageBrane_support stage).symm ▸
      graphAxisRotation_mem_edgeStage stage a ha t x hx'
  have hT := tangentAt_of_curve L hL.2.1.isSmoothEmbedding f x hx hD.1 hf.contMDiffAt hsup
  exact (congrArg (fun w : Fibre ↦ L.TangentAt x w) hD.2).mp hT

/-- Constant stage-compatible axes exhaust all actual native tangent
vectors in physical coordinates. -/
theorem mixedStageTangentAt_iff_exists_compatible_axis
    (stage : Finset E) (x : P) (hx : x ∈ (nativeStageBrane stage).support)
    (v : TangentSpace Iₛ x) :
    (nativeStageBrane stage).TangentAt x v ↔ ∃ a : mixedStageCompatibleAxisModule stage,
      graphAxisAmbientVelocity (sphereProductInclusion D x) a = dι x v := by
  constructor
  · intro hv
    let a := mixedStageBoundaryAxes (fun d ↦ ofLp (x d : Vec3)) (dartRawTangent x v)
    have ha : MixedStageBoundaryAxesCompatible stage a := by
      obtain ⟨p, hp, h⟩ := hv
      subst x
      change v ∈ (mfderiv (nativeStageModel stage) Iₛ (nativeStageParam stage) p).range.map
        (LinearMap.id : Fibre →ₗ[ℝ] Fibre) at h
      rw [Submodule.map_id] at h
      obtain ⟨w, rfl⟩ := h
      exact mixedStageBoundaryAxes_compatible stage p w
    refine ⟨⟨a, ha⟩, ?_⟩
    funext d
    apply ofLp_injective (p := 2)
    rw [sphereProductInclusion_mfderiv_apply]
    change ofLp (toLp 2 (a d ⨯₃ ofLp (x d : Vec3))) = dartRawTangent x v d
    rw [ofLp_toLp]
    simpa only [a, sphereRotationAxis, zero_smul, add_zero, mixedStageBoundaryAxes] using
      sphereRotationAxis_cross (ofLp (x d : Vec3)) (dartRawTangent x v d) 0
        (unitSphere_dotProduct_self (x d)) (sphereRawTangent_dotProduct (x d) (v d))
  · rintro ⟨a, ha⟩
    let v₀ := (σ).hamiltonianVectorField (sphereProductHeight (fun d ↦ toLp 2 (a.val d))) x
    have hav : dι x v₀ = dι x v := by
      rw [← ha, graphAxisAmbientVelocity_eq_heightField, spatialAmbientHeightField_eq]
    let L : Fibre →L[ℝ] Ambient := dι x
    have hn (w : Fibre) : ‖L w‖ = ‖w‖ := norm_mvfderiv_sphereProductInclusion D x w
    have hi := (AddMonoidHomClass.isometry_of_norm L hn).injective
    have he : (show Fibre from v₀) = (show Fibre from v) := hi hav
    exact he ▸ hamiltonianVectorField_mem_mixedStageTangentAt_of_axis stage x hx _ a.property

end JainFirst.Pairwise
