module

public import JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Actual manifold fibre derivatives from compact ambient coordinates

The ordinary ambient vertical derivative is the differential of the
sphere inclusion composed with the actual vertical manifold derivative.
The round norm identity transfers the compact-family estimates to the
native model and gives an exact inverse frame.
-/

public noncomputable section

open Function Manifold Metric Module Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {D Z Q : Type} [Fintype D] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [TopologicalSpace Q]

local notation "P" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel D

/-- The ambient derivative represents the actual manifold derivative
in the isometric physical inclusion. -/
theorem roundProduct_fiberDerivative_eq (F : Z × Fibre → (D → Vec3))
    (z : Z) (f : Fibre → P) (v : Fibre) (hF : DifferentiableAt ℝ F (z, v))
    (hf : MDifferentiableAt 𝓘(ℝ, Fibre) Iₛ f v)
    (he : (fun a ↦ F (z, a)) = sphereProductInclusion D ∘ f) (w : Fibre) :
    fiberDerivative F (z, v) w = mvfderiv Iₛ (sphereProductInclusion D) (f v)
        (mfderiv 𝓘(ℝ, Fibre) Iₛ f v w) := by
  have h₁ := hasFDerivAt_fiberDerivative F hF
  change HasFDerivAt (fun a : Fibre ↦ F (z, a)) (fiberDerivative F (z, v)) v at h₁
  rw [he] at h₁
  have h₂ := ((sphereProductInclusion_contMDiff D).mdifferentiableAt (by simp) (x := f v))
  have h := (h₂.hasMFDerivAt.comp v hf.hasMFDerivAt).hasFDerivAt
  exact DFunLike.congr_fun (h₁.unique h) w

/-- One compact set of physical features gives the uniform native radius,
actual inverse differential, and both native model norm bounds. -/
theorem exists_compact_roundProduct_fiberChart [CompactSpace Q]
    (feature : C(Q, Z)) (F : Z × Fibre → (D → Vec3)) (hF : ContDiff ℝ ∞ F)
    (tube : Q × Fibre → P)
    (hf : ∀ q : Q, ContMDiff 𝓘(ℝ, Fibre) Iₛ ∞ (fun v : Fibre ↦ tube (q, v)))
    (he : ∀ q, (fun a ↦ F (feature q, a)) =
      sphereProductInclusion D ∘ (fun a ↦ tube (q, a)))
    (hi : ∀ q, Injective (fiberDerivative F (feature q, 0))) :
    ∃ (r C : ℝ), 0 < r ∧ 0 < C ∧
      (∀ q, InjOn (fun v : Fibre ↦ tube (q, v)) (ball 0 r)) ∧
      ∃ e : ∀ q v, v ∈ ball (0 : Fibre) r → Fibre ≃L[ℝ] TangentSpace Iₛ (tube (q, v)),
        (∀ q v (hv : v ∈ ball 0 r), (e q v hv).toContinuousLinearMap =
          mfderiv 𝓘(ℝ, Fibre) Iₛ (fun a ↦ tube (q, a)) v) ∧
        ∀ q v (hv : v ∈ ball 0 r) (w : Fibre),
          ‖tangentSpaceCastModel Iₛ (tube (q, v)) (e q v hv w)‖ ≤ C * ‖w‖ ∧
          ‖w‖ ≤ C * ‖tangentSpaceCastModel Iₛ (tube (q, v)) (e q v hv w)‖ := by
  obtain ⟨r, hr, C, hC, hquant⟩ := exists_compact_fiberDerivative_radius F
    (isCompact_range feature.continuous) hF (by rintro _ ⟨q, rfl⟩; exact hi q)
  have hq (q : Q) : feature q ∈ range feature := mem_range_self q
  have hnorm (q : Q) (v w : Fibre) :
      ‖fiberDerivative F (feature q, v) w‖ =
        ‖tangentSpaceCastModel Iₛ (tube (q, v))
          (mfderiv 𝓘(ℝ, Fibre) Iₛ (fun a ↦ tube (q, a)) v w)‖ := by
    rw [roundProduct_fiberDerivative_eq F (feature q) _ v
      (hF.differentiable (by simp) _) ((hf q).mdifferentiableAt (by simp)) (he q)]
    exact norm_mvfderiv_sphereProductInclusion D _ _
  refine ⟨r, C, hr, hC, ?_, ?_⟩
  · intro q v hv w hw h
    exact (hquant (feature q) (hq q)).1 hv hw
      ((congrFun (he q) v).trans ((congrArg (sphereProductInclusion D) h).trans
        (congrFun (he q) w).symm))
  let L (q : Q) (v : Fibre) : Fibre →L[ℝ] Fibre :=
    (tangentSpaceCastModel Iₛ (tube (q, v))).toContinuousLinearMap.comp
      (mfderiv 𝓘(ℝ, Fibre) Iₛ (fun a ↦ tube (q, a)) v)
  have hL (q : Q) (v : Fibre) (hv : v ∈ ball 0 r) : Injective (L q v) := by
    apply (LinearMap.ker_eq_bot).1
    apply bot_unique
    intro w hw
    have hw' : L q v w = 0 := hw
    have h := ((hquant (feature q) (hq q)).2 v hv w).2
    rw [hnorm] at h
    change ‖w‖ ≤ C * ‖L q v w‖ at h
    rw [hw', norm_zero, mul_zero] at h
    exact (Submodule.mem_bot ℝ).2 (norm_le_zero_iff.mp h)
  let e₀ (q : Q) (v : Fibre) (hv : v ∈ ball 0 r) : Fibre ≃L[ℝ] Fibre :=
    (LinearEquiv.ofBijective (L q v).toLinearMap
      ⟨hL q v hv, LinearMap.injective_iff_surjective.1 (hL q v hv)⟩).toContinuousLinearEquiv
  let e (q : Q) (v : Fibre) (hv : v ∈ ball 0 r) : Fibre ≃L[ℝ] TangentSpace Iₛ (tube (q, v)) :=
    (e₀ q v hv).trans (tangentSpaceCastModel Iₛ (tube (q, v))).symm
  have heD (q : Q) (v : Fibre) (hv : v ∈ ball 0 r) :
      (e q v hv).toContinuousLinearMap = mfderiv 𝓘(ℝ, Fibre) Iₛ (fun a ↦ tube (q, a)) v := by
    ext w
    change (tangentSpaceCastModel Iₛ (tube (q, v))).symm
      ((tangentSpaceCastModel Iₛ (tube (q, v))) (mfderiv 𝓘(ℝ, Fibre) Iₛ (fun a ↦ tube (q, a)) v w)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    rfl
  refine ⟨e, heD, fun q v hv w ↦ ?_⟩
  have h := (hquant (feature q) (hq q)).2 v hv w
  rw [hnorm] at h
  have hh := DFunLike.congr_fun (heD q v hv) w
  change e q v hv w = mfderiv 𝓘(ℝ, Fibre) Iₛ (fun a ↦ tube (q, a)) v w at hh
  rw [hh]
  exact h

end JainFirst.Floer.V4
