module

public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients
public import JainFirst.Floer.V4.PairExistence.SpatialStripTube
public import JainFirst.Floer.V4.PairExistence.CompactRoundProductFiber

/-!
# Gram readback on the same existing mixed-stage spatial tube

The existing tube's native plane index remains fixed. Only its supplied
compact-tube equality is used; there is no reconstruction of a boundary
condition or of the selected tube.
-/

public noncomputable section

open scoped Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 3800000

variable {V E : Type} [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)
  (T : StripProductTransport (u.straightened axes))

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "χ" => mixedStageCompatibleCoreSpatialFeatureMap G axes u T
local notation "F" => mixedStageCompatibleCoreSpatialAmbient G φ axes u
local notation "dom" => mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u
local notation "dι" => (mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D))

/-- The original Gram inverse reads the native frame of the supplied tube on
its actual fibre ball. The plane index is not changed by the readback. -/
theorem mixedStageCompatibleCoreSpatialRead_eq_existingTube
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube Iₛ (M := D → UnitSphere) δ planes)
    (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes u T)
    (w : Point) (x : Fibre) (hx : x ∈ Metric.ball 0 S.radius)
    (hq : (χ w, x) ∈ dom) (v : TangentSpace Iₛ (S.tube (w, x))) :
    mixedStageCompatibleCoreSpatialRead G φ axes u (χ w, x)
      (dι (S.tube (w, x)) v) = S.tube_frame w x hx v := by
  let q : ChordInterval × ChordInterval := (stripParameter w.1, chordParameter w.2)
  let z : RoundGraphSpatialFeature E := χ w
  let f : Fibre → (D → UnitSphere) := fun a ↦ S.tube (w, a)
  let g : Fibre → (D → UnitSphere) :=
    fun a ↦ mixedStageCompatibleCoreSpatialCompactTube G φ axes u T (q, a)
  have hPoint (a : Fibre) : f a = g a :=
    (S.compactTube_pullback w a).symm.trans (congrFun hTube (q, a))
  have hS : f = g := funext hPoint
  have hMc : MDifferentiableAt 𝓘(ℝ, Fibre) Iₛ g x :=
    (contMDiff_mixedStageCompatibleCoreSpatialCompactTube_fiber G φ axes u T q).mdifferentiableAt
      (by simp)
  have hM : MDifferentiableAt 𝓘(ℝ, Fibre) Iₛ f x := hS.symm ▸ hMc
  have he : (fun a : Fibre ↦ F (z, a)) = sphereProductInclusion D ∘ f := by
    funext a
    have hAmbient : F (z, a) = sphereProductInclusion D (g a) :=
      congrFun (mixedStageCompatibleCoreSpatialAmbient_eq_compactTube G φ axes u T q) a
    exact hAmbient.trans (congrArg (sphereProductInclusion D) (hPoint a).symm)
  have hF : DifferentiableAt ℝ F (z, x) :=
    (contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes u).differentiable (by simp) (z, x)
  let e : TangentSpace Iₛ (S.tube (w, x)) ≃L[ℝ] Fibre := S.tube_frame w x hx
  let a₀ : Fibre := e v
  have hChain : fiberDerivative F (z, x) a₀ =
      dι (S.tube (w, x)) (mfderiv 𝓘(ℝ, Fibre) Iₛ f x a₀) :=
    roundProduct_fiberDerivative_eq F z f x hF hM he a₀
  have hMf : mfderiv 𝓘(ℝ, Fibre) Iₛ f x a₀ = e.symm a₀ :=
    (S.tube_frame_symm w x hx a₀).symm
  have hInv : e.symm a₀ = v := e.symm_apply_apply v
  have hv : fiberDerivative F (z, x) a₀ = dι (S.tube (w, x)) v :=
    hChain.trans (congrArg (fun y : TangentSpace Iₛ (S.tube (w, x)) ↦
      dι (S.tube (w, x)) y) (hMf.trans hInv))
  have hGram : mixedStageCompatibleCoreSpatialRead G φ axes u (z, x)
      (fiberDerivative F (z, x) a₀) = a₀ :=
    mixedStageCompatibleCoreSpatialRead_apply G φ axes u (z, x) hq a₀
  exact (congrArg (fun y : Ambient ↦ mixedStageCompatibleCoreSpatialRead G φ axes u (z, x) y)
    hv.symm).trans hGram

end JainFirst.Pairwise

/-- info: 'JainFirst.Pairwise.mixedStageCompatibleCoreSpatialRead_eq_existingTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.mixedStageCompatibleCoreSpatialRead_eq_existingTube
