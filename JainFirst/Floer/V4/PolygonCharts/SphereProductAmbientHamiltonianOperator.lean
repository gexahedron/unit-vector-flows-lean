module

public import JainFirst.Floer.V4.PolygonCharts.SphereProductAmbientSharp

/-! A smooth linear family of Hamiltonians yields a smooth bounded family
of their genuine ambient sphere-product vector fields. -/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 1950000

variable (D : Type) [Fintype D]
  {Z Y : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

local notation "Raw" => (D → Vec3)
local notation "P" => (D → UnitSphere)
local notation "Iₐ" => 𝓘(ℝ, Raw)
local notation "Iₛ" => sphereProductModel D
local notation "Form" => sphereProductForm D

/-- Differentiate the actual Hamiltonian coefficients in the ambient target
variable only, then restrict the resulting covectors to the true tangent. -/
def sphereProductAmbientHamiltonianOperator (H : Z × Raw → Y →L[ℝ] ℝ)
    (q : Z × Raw) : Y →L[ℝ] Raw :=
  (sphereProductAmbientSharp D q.2).comp
    (((fderiv ℝ H q).comp (ContinuousLinearMap.inr ℝ Z Raw)).flip)

/-- Operator-norm smoothness of the genuine fields uses smoothness in the
geometric features, with any normed linear parameter space. -/
theorem contDiffOn_sphereProductAmbientHamiltonianOperator
    {H : Z × Raw → Y →L[ℝ] ℝ} {U : Set (Z × Raw)} (hU : IsOpen U)
    (hH : ContDiffOn ℝ ∞ H U) (hRaw : MapsTo Prod.snd U (sphereProductAmbientOpen D : Set Raw)) :
    ContDiffOn ℝ ∞ (sphereProductAmbientHamiltonianOperator D H) U := by
  let B := (ContinuousLinearMap.flipₗᵢ ℝ Raw Y ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  have hSharp := (contDiffOn_sphereProductAmbientSharp D).comp contDiffOn_snd hRaw
  have hD : ContDiffOn ℝ ∞ (fun q ↦ (fderiv ℝ H q).comp (ContinuousLinearMap.inr ℝ Z Raw)) U :=
    (hH.fderiv_of_isOpen (m := ∞) hU (by simp)).clm_comp contDiffOn_const
  exact hSharp.clm_comp (B.contDiff.comp_contDiffOn hD)

/-- The intrinsic vector field on each actual target point is exactly the
ambient operator value of the represented Hamiltonian. -/
theorem sphereProductAmbientHamiltonianOperator_eq
    (H : Z × Raw → Y →L[ℝ] ℝ) (a : Z) (x : P) (r : Y)
    (hH : DifferentiableAt ℝ H (a, sphereProductInclusion D x))
    {f : P → ℝ} (hf : ∀ y : P, H (a, sphereProductInclusion D y) r = f y) :
    sphereProductAmbientHamiltonianOperator D H (a, sphereProductInclusion D x) r =
      mfderiv Iₛ Iₐ (sphereProductInclusion D) x ((Form).hamiltonianVectorField f x) := by
  let w := sphereProductInclusion D x
  let F : Raw → ℝ := fun y ↦ H (a,y) r
  have hInr : HasFDerivAt (fun y : Raw ↦ (a,y)) (ContinuousLinearMap.inr ℝ Z Raw) w :=
    (hasFDerivAt_const a w).prodMk (hasFDerivAt_id w)
  have hF := (ContinuousLinearMap.apply ℝ ℝ r).hasFDerivAt.comp w (hH.hasFDerivAt.comp w hInr)
  have hd : fderiv ℝ F w = ((fderiv ℝ H (a,w)).comp (ContinuousLinearMap.inr ℝ Z Raw)).flip r :=
    hF.fderiv
  have hn : sphereProductInclusion D (sphereProductNormalize D w) = w := by
    rw [show w = sphereProductInclusion D x from rfl, sphereProductNormalize_inclusion]
  have hDiff : DifferentiableAt ℝ F (sphereProductInclusion D (sphereProductNormalize D w)) :=
    hn.symm ▸ hF.differentiableAt
  have h := sphereProductAmbientSharp_apply_fderiv D w F hDiff
  dsimp only at h
  have hFun : F ∘ sphereProductInclusion D = f := funext hf
  rw [hn, hd, hFun] at h
  have hx : sphereProductNormalize D w = x := sphereProductNormalize_inclusion D x
  change (sphereProductAmbientSharp D w)
    (((fderiv ℝ H (a,w)).comp (ContinuousLinearMap.inr ℝ Z Raw)).flip r) = _
  exact h.trans (congrArg (fun (y : P) ↦ (mfderiv Iₛ Iₐ (sphereProductInclusion D) y
    ((Form).hamiltonianVectorField f y) : Raw)) hx)

end JainFirst.Floer.V4
