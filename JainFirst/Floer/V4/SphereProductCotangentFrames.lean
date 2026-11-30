module

public import JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic

/-! A continuous ambient reader gives the actual intrinsic adjoint covector
field by pullback along the smooth sphere-product inclusion. -/

open Bundle Set TauCeti
open scoped ContDiff Manifold

public noncomputable section

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false

variable (D : Type) [Fintype D]

local notation "Raw" => (D → Vec3)
local notation "M" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Iᵣ" => 𝓘(ℝ,Raw)
local notation "Dual" => (Raw →L[ℝ] ℝ)
local notation "I꜀" => (ModelWithCorners.prod Iᵣ 𝓘(ℝ,Dual))

private theorem continuous_ambientCotangentPair :
    Continuous (fun q : Raw × Dual ↦ (⟨q.1,q.2⟩ : CotangentBundle Iᵣ Raw)) := by
  apply continuous_iff_continuousAt.2
  intro q
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuousAt_fst,?_⟩
  have hInv (x : Raw) :
      (trivializationAt Raw (TangentSpace Iᵣ) q.1).symmL ℝ x = ContinuousLinearMap.id ℝ Raw :=
    (TangentBundle.symmL_model_space (𝕜 := ℝ) q.1 x).trans ContinuousLinearMap.one_def
  simp only [CotangentBundle.trivializationAt_mk_snd,hInv,ContinuousLinearMap.comp_id]
  exact continuousAt_snd

/-- The ambient cotangent pullback of a source covector is continuous
jointly with the genuine sphere-product point. -/
theorem continuous_sphereProduct_pullbackCotangent :
    Continuous (fun q : M × Dual ↦
      (⟨q.1,q.2.comp (mfderiv Iₛ Iᵣ (sphereProductInclusion D) q.1)⟩ :
        CotangentBundle Iₛ M)) := by
  let A (q : M × Dual) : CotangentBundle Iᵣ Raw := ⟨sphereProductInclusion D q.1,q.2⟩
  have hAc : Continuous A := (continuous_ambientCotangentPair D).comp
    (((sphereProductInclusion_contMDiff D).continuous.comp continuous_fst).prodMk continuous_snd)
  have hA : ContMDiff (ModelWithCorners.prod Iₛ 𝓘(ℝ,Dual)) I꜀ 0 A := contMDiff_zero_iff.mpr hAc
  have h := CotangentBundle.contMDiff_mk_comp_mfderiv (g := (Prod.fst : M × Dual → M))
    (f := sphereProductInclusion D) (fun _ ↦ rfl) hA contMDiff_fst
    (sphereProductInclusion_contMDiff D) (by simp : (0 : ℕ∞ω) + 1 ≤ ∞)
  exact h.continuous

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The actual native frame identifies a continuous weighted cokernel field
with a continuous section of the intrinsic cotangent bundle. -/
theorem continuousOn_sphereProduct_of_ambientFrame
    {U : Set ℂ} (u : ℂ → M) (hu : ContinuousOn u U)
    (frame : ∀ z, TangentSpace Iₛ (u z) ≃L[ℝ] B)
    (R : ℂ → Raw →L[ℝ] B) (hR : ContinuousOn R U)
    (hRead : ∀ z ∈ U, ∀ v : TangentSpace Iₛ (u z),
      R z (mfderiv Iₛ Iᵣ (sphereProductInclusion D) (u z) v) = frame z v)
    (η : ℂ → B →L[ℝ] ℝ) (hη : ContinuousOn η U) :
    ContinuousOn (fun z ↦
      (⟨u z,(η z).comp (frame z).toContinuousLinearMap⟩ : CotangentBundle Iₛ M)) U := by
  refine ((continuous_sphereProduct_pullbackCotangent D).comp_continuousOn
    (hu.prodMk (hη.clm_comp hR))).congr ?_
  intro z hz
  change (⟨u z,(η z).comp (frame z).toContinuousLinearMap⟩ : CotangentBundle Iₛ M) =
    ⟨u z,((η z).comp (R z)).comp (mfderiv Iₛ Iᵣ (sphereProductInclusion D) (u z))⟩
  refine CotangentBundle.ext (by rfl) ?_
  intro v
  exact congrArg (η z) (hRead z hz v).symm

end JainFirst.Floer.V4

