module

public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientIdentification
public import JainFirst.Native.StripAnalysis.StripLongitudinalJet
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientIdentification
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Native.BlockF2ClosedCore
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-! The inverse displacement derivative in the literal original mixed-stage tube.
No surrogate datum or end-chord replacement is used. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.NativeSelectedStageShift

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 135000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {A : StripData (sphereProductForm (Dart E))} {stage : Finset E}
  {input output : mixedStageChord G A stage} (u v : Strip A input output)
  (T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened axes)) {δ : ℝ}

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ι" => sphereProductInclusion D
local notation "feat" => mixedStageCompatibleCoreSpatialFeatures G axes (MixedStageCompatibleCoreMap.ofStrip G u) T
local notation "χ" => mixedStageCompatibleCoreSpatialFeatureMap G axes (MixedStageCompatibleCoreMap.ofStrip G u) T
local notation "ds" => ((1, 0) : Point)
local instance nativeSelectedStageRecoveryVelocityExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (S : SpatialStripTube (sphereProductModel (Dart E)) (M := (Dart E → UnitSphere)) δ
  (mixedStageCompatibleCoreSpatialPlanes G φ axes (MixedStageCompatibleCoreMap.ofStrip G u) T))
  (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes (MixedStageCompatibleCoreMap.ofStrip G u) T)

include hTube in
/-- The derivative of the same inverse displacement at a represented
state is the literal native frame on its physical longitudinal velocity. -/
theorem mixedStageRecovery_velocity_eq_frame
    (b : StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ axes (MixedStageCompatibleCoreMap.ofStrip G u) T) 4) (hb : b ∈ S.region) (hMap : S.map b = v.map)
    {ρ : ℝ} (U : Set Features) (hU : IsOpen U) (hFeat : range feat ⊆ U)
    (Q : Features × Ambient → Fibre) (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Ambient) ρ))
    (hRecover : ∀ (p : Square) (y : P), ‖ι y - ι (u.map p)‖ < ρ →
      let x := Q (feat p, ι y - ι (u.map p))
      x ∈ ball (0 : Fibre) S.radius ∧ mixedStageCompatibleCoreSpatialCompactTube G φ axes (MixedStageCompatibleCoreMap.ofStrip G u) T (p, x) = y)
    {z : Point} (hz : z ∈ openStrip) (hNear : ‖ι (stripMap v.map z) - ι (stripMap u.map z)‖ < ρ) :
    fderiv ℝ Q (χ z, ι (stripMap v.map z) - ι (stripMap u.map z))
      (0, stripLongitudinal (ι ∘ stripMap v.map) z) =
    (S.frame b z : Fibre ≃L[ℝ] Fibre) (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap v.map) z ds) := by
  have hc : z ∈ closedStrip := Ioo_subset_Icc_self hz
  let x := S.value b ⟨z, hc⟩
  have hx : x ∈ ball (0 : Fibre) S.radius := S.value_ball hb _
  let p : Square := (stripParameter z.1, chordParameter z.2)
  let v₀ := stripMap v.map
  let y := ι (v₀ z)
  let centre := ι (stripMap u.map z)
  let A := mixedStageCompatibleCoreSpatialAmbient G φ axes (MixedStageCompatibleCoreMap.ofStrip G u)
  let f := fun a : Fibre ↦ A (feat p, a)
  let τ := fun a : Fibre ↦ S.tube (z, a)
  let q := fun a : Ambient ↦ Q (feat p, a - centre)
  have hxMap : τ x = v₀ z := (S.stripMap_eq_tube hb hc).symm.trans
    (congrArg (fun m : C(Square, P) ↦ stripMap m z) hMap)
  have hfMap (a : Fibre) : f a = ι (τ a) := mixedStageCompatibleCoreSpatialAmbient_eq_tube G φ axes (MixedStageCompatibleCoreMap.ofStrip G u) T S hTube z a
  have hfx : f x = y := (hfMap x).trans (congrArg ι hxMap)
  let Df : Fibre →L[ℝ] Ambient := fiberDerivative A (feat p, x)
  have hf : HasFDerivAt f Df x := hasFDerivAt_fiberDerivative A
    ((contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes (MixedStageCompatibleCoreMap.ofStrip G u)).differentiable (by simp) (feat p, x))
  have hNear' : ‖f x - centre‖ < ρ := by rw [hfx]; exact hNear
  let J := {a : Ambient | ‖a - centre‖ < ρ}
  have hJ : IsOpen J := isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
  have hNearF : ∀ᶠ a in 𝓝 x, f a ∈ J := hf.continuousAt (hJ.mem_nhds hNear')
  have hBall : ∀ᶠ a in 𝓝 x, a ∈ ball (0 : Fibre) S.radius := isOpen_ball.mem_nhds hx
  have hInv : q ∘ f =ᶠ[𝓝 x] (id : Fibre → Fibre) := by
    filter_upwards [hNearF, hBall] with a ha haBall
    have hd : ‖ι (τ a) - ι (u.map p)‖ < ρ := by
      rw [← hfMap a]
      exact ha
    obtain ⟨hqBall, hq⟩ := hRecover p (τ a) hd
    have hq' : τ (q (ι (τ a))) = τ a := by
      change S.tube (z, q (ι (τ a))) = τ a
      rwa [← S.compactTube_pullback, hTube]
    change q (f a) = a
    rw [hfMap a]
    exact S.tube_injective z hqBall haBall hq'
  let Dq : Ambient →L[ℝ] Fibre :=
    (fderiv ℝ Q (feat p, y - centre)).comp (ContinuousLinearMap.inr ℝ Features Ambient)
  have hQdom : (feat p, y - centre) ∈ U ×ˢ ball (0 : Ambient) ρ :=
    ⟨hFeat (mem_range_self p), mem_ball_zero_iff.2 hNear⟩
  have hArg : HasFDerivAt (fun a : Ambient ↦ (feat p, a - centre))
      (ContinuousLinearMap.inr ℝ Features Ambient) y :=
    (hasFDerivAt_const (feat p) y).prodMk ((hasFDerivAt_id y).sub_const centre)
  have hqD : HasFDerivAt q Dq y :=
    ((hQ.contDiffAt ((hU.prod isOpen_ball).mem_nhds hQdom)).differentiableAt (by simp)).hasFDerivAt.comp y hArg
  have hqDf : HasFDerivAt q Dq (f x) := hfx.symm ▸ hqD
  have hId : Dq.comp Df = ContinuousLinearMap.id ℝ Fibre :=
    (hqDf.comp x hf).unique ((hasFDerivAt_id x).congr_of_eventuallyEq hInv)
  let dι (s : P) : Fibre →L[ℝ] Ambient := mfderiv Iₛ 𝓘(ℝ, Ambient) ι s
  let dv : Point →L[ℝ] Fibre := mfderiv 𝓘(ℝ, Point) Iₛ v₀ z
  let a : Fibre := dv ds
  let ξ := (S.frame b z : Fibre ≃L[ℝ] Fibre) a
  let e₀ : Fibre ≃L[ℝ] Fibre := S.tube_frame z x hx
  have hFrame : ξ = e₀ a := congrArg (fun e : Fibre ≃L[ℝ] Fibre ↦ e a) (S.frame_eq_tubeFrame hb hc)
  have hιD := (sphereProductInclusion_contMDiff D).mdifferentiableAt (by simp) (x := v₀ z)
  have hvD := (v.smooth.contMDiffAt (stripClosed_mem_nhds hz)).mdifferentiableAt (by simp)
  have hAmb : HasFDerivAt (ι ∘ v₀) ((dι (v₀ z)).comp dv) z :=
    (hιD.hasMFDerivAt.comp z hvD.hasMFDerivAt).hasFDerivAt
  have hLong : stripLongitudinal (ι ∘ v₀) z = dι (v₀ z) a := by
    rw [stripLongitudinal, fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz), hAmb.fderiv]
    rfl
  have hVert : Df ξ = stripLongitudinal (ι ∘ v₀) z := calc
    _ = dι (τ x) (e₀.symm ξ) := mixedStageCompatibleCoreSpatialVertical_eq_tube G φ axes (MixedStageCompatibleCoreMap.ofStrip G u) T S hTube z x hx ξ
    _ = dι (τ x) a := (congrArg (fun e : Fibre ↦ dι (τ x) (e₀.symm e)) hFrame).trans
      (congrArg (fun e : Fibre ↦ dι (τ x) e) (e₀.symm_apply_apply a))
    _ = dι (v₀ z) a := congrArg (fun s : P ↦ dι s a) hxMap
    _ = _ := hLong.symm
  change Dq (stripLongitudinal (ι ∘ v₀) z) = ξ
  rw [← hVert]
  exact congrArg (fun L : Fibre →L[ℝ] Fibre ↦ L ξ) hId

end JainFirst.Pairwise.NativeSelectedStageShift

