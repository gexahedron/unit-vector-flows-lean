module

public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients
public import JainFirst.Pairwise.MixedStageCompatibleAxisSpan
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscUniformMidpointFeatures
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients

/-! Original trace planes described by the same finite-coordinate operator
on a fixed compatible-axis space. This makes the rank argument usable for
annular feature convergence in the actual native W, not a proxy trace. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Module Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 NativeInterface.V2 _root_.JainFirst.Pairwise

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)

local notation "D" => Dart E
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Ambient" => D → Vec3
local notation "Features" => RoundGraphSpatialFeature E
local notation "Dom" => mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u

/-- The same two constant axis spaces already used in the exact native
trace theorem. -/
abbrev nativeDiscNeckAxisSpace {stage : Finset E} (side : Bool) : Submodule ℝ (D → Fin 3 → ℝ) :=
  if side then mixedStageCompatibleAxisModule stage else graphCompatibleAxisModule G φ .vertex

/-- The published native trace map, as a function of its finite feature
before substituting the actual physical edge point. -/
def nativeDiscNeckFeatureTrace (side : Bool) (q : Features) :
    (nativeDiscNeckAxisSpace G φ (stage := stage) side) →L[ℝ] Fibre :=
  ((mixedStageCompatibleCoreSpatialRead G φ axes u (q,0)).toLinearMap.comp
    ((graphAxisAmbientVelocity (mixedStageCompatibleCoreSpatialAmbient G φ axes u (q,0))).comp
      (nativeDiscNeckAxisSpace G φ (stage := stage) side).subtype)).toContinuousLinearMap

omit [Fintype V] in
theorem continuousOn_nativeDiscNeckFeatureTrace (side : Bool) :
    ContinuousOn (nativeDiscNeckFeatureTrace G φ axes u side)
      {q : Features | (q,(0 : Fibre)) ∈ Dom} := by
  let S : Set Features := {q | (q,(0 : Fibre)) ∈ Dom}
  have hQ : Continuous (fun q : Features ↦ (q,(0 : Fibre))) := continuous_id.prodMk continuous_const
  have hRead : ContinuousOn (fun q : Features ↦
      mixedStageCompatibleCoreSpatialRead G φ axes u (q,(0 : Fibre))) S :=
    (contDiffOn_mixedStageCompatibleCoreSpatialRead G φ axes u).continuousOn.comp
      hQ.continuousOn (fun _ h ↦ h)
  let Ax := nativeDiscNeckAxisSpace G φ (stage := stage) side
  let V (x : Ambient) : Ax →L[ℝ] Ambient :=
    ((graphAxisAmbientVelocity x).comp Ax.subtype).toContinuousLinearMap
  have hV (x : Ambient) (a : Ax) :
      V x a = spatialAmbientHeightField D (fun d ↦ toLp 2 (a.val d)) x :=
    graphAxisAmbientVelocity_eq_heightField x a.val
  let L : Ambient →ₗ[ℝ] (Ax →L[ℝ] Ambient) :=
    { toFun := V
      map_add' := by
        intro x y
        apply ContinuousLinearMap.ext
        intro a
        simp only [add_apply,hV,map_add]
      map_smul' := by
        intro c x
        apply ContinuousLinearMap.ext
        intro a
        simp only [RingHom.id_apply,_root_.smul_apply,hV,map_smul] }
  have hContV : Continuous V :=
    LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ)
      (E := Ambient) (F' := Ax →L[ℝ] Ambient) L
  have hVel : Continuous (fun q : Features ↦
      V (mixedStageCompatibleCoreSpatialAmbient G φ axes u (q,0))) :=
    hContV.comp ((contDiff_mixedStageCompatibleCoreSpatialAmbient G φ axes u).continuous.comp hQ)
  apply (hRead.clm_comp hVel.continuousOn).congr
  intro q _
  apply ContinuousLinearMap.ext
  intro a
  rfl

omit [Fintype V] in
theorem nativeDiscNeckFeatureTrace_eq_of_midpoint (side : Bool)
    (w : MixedStageCompatibleCoreMap G stage)
    (hmid : u.straightened axes (stripTransportMidpoint,stripTransportMidpoint) =
      w.straightened axes (stripTransportMidpoint,stripTransportMidpoint)) :
    nativeDiscNeckFeatureTrace G φ axes u side = nativeDiscNeckFeatureTrace G φ axes w side := by
  have hA := nativeDiscSpatialAmbient_eq_of_midpoint G φ axes u (w := w) hmid
  funext z
  unfold nativeDiscNeckFeatureTrace mixedStageCompatibleCoreSpatialRead
  rw [hA]

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.continuousOn_nativeDiscNeckFeatureTrace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.continuousOn_nativeDiscNeckFeatureTrace
