module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscUniformMidpointFibre
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscCompactFibreBiLipschitz
public import JainFirst.Floer.V4.PairExistence.SpatialStripTube
import TauCeti.Geometry.Manifold.Instances.Stiefel.SpecialOrthogonal

/-! Literal fibre readback over the exact full compact native midpoint
family. The fixed common midpoint is the original one of the face,
not a new auxiliary disc representative. -/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise NativeInterface.V2

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 1700000

variable {V E : Type} [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {s : Finset E} (u : MixedStageCompatibleCoreMap G s)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "o" => (stripTransportMidpoint, stripTransportMidpoint)
local notation "ι" => sphereProductInclusion D

theorem exists_nativeDiscMidpoint_physical_tube_biLipschitz :
    ∃ r > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (w : MixedStageCompatibleCoreMap G s),
      u.straightened axes o = w.straightened axes o →
      ∀ (T : StripProductTransport (w.straightened axes)),
      ∀ (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ Fibre) (S : SpatialStripTube Iₛ (M := D → UnitSphere) δ planes),
        S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes w T →
        ∀ (z : ℝ × ℝ), ∀ v ∈ ball (0 : Fibre) r, ∀ v' ∈ ball (0 : Fibre) r,
          ‖ι (S.tube (z,v')) - ι (S.tube (z,v))‖ ≤ C * ‖v'-v‖ ∧
          ‖v'-v‖ ≤ C * ‖ι (S.tube (z,v')) - ι (S.tube (z,v))‖ := by
  let : CompactSpace (stiefel (EuclideanSpace ℝ (Fin 3)) 2) :=
    isCompact_iff_compactSpace.1 (isCompact_stiefel (EuclideanSpace ℝ (Fin 3)) 2)
  let : CompactSpace SO₃ := ⟨by
    let e := stiefelTwoHomeomorphSpecialOrthogonalGroup
    simpa only [image_univ,e.surjective.range_eq] using isCompact_univ.image e.continuous⟩
  let : CompactSpace ChordInterval := isCompact_iff_compactSpace.1 isCompact_Icc
  let p := u.straightened axes o
  let K := range (nativeDiscMidpointFeatures p)
  let F := nativeDiscSpatialAmbient G φ axes p
  have hK : IsCompact K := isCompact_range (nativeDiscMidpointFeatures p).continuous
  have hF := contDiff_nativeDiscSpatialAmbient G φ axes p
  obtain ⟨r,hr,C,hC,hLip⟩ := exists_compact_fiber_ambient_biLipschitz F hK hF (by
    rintro _ ⟨q,rfl⟩
    exact nativeDiscMidpointFibre_derivative_zero_injective G φ axes p q)
  refine ⟨r,hr,C,hC,?_⟩
  intro w hMid T δ planes S hTube z v hv v' hv'
  let q := (stripParameter z.1,chordParameter z.2)
  let x := mixedStageCompatibleCoreSpatialFeatureMap G axes w T z
  have hEq := nativeDiscMidpointFeatures_actual G axes w T q
  rw [← hMid] at hEq
  have hx : x ∈ K := ⟨(q.2,T.rotations q),hEq⟩
  have hF' : F = mixedStageCompatibleCoreSpatialAmbient G φ axes w := by
    change nativeDiscSpatialAmbient G φ axes (u.straightened axes o) = _
    rw [hMid,nativeDiscSpatialAmbient_actual G φ axes w]
  have hRead (b : Fibre) : F (x,b) = ι (S.tube (z,b)) := by
    rw [hF']
    have h := congrFun (mixedStageCompatibleCoreSpatialAmbient_eq_compactTube G φ axes w T q) b
    simpa only [x,q,mixedStageCompatibleCoreSpatialFeatureMap,Function.comp_apply,
      ← hTube,S.compactTube_pullback] using h
  simpa only [hRead] using hLip x hx v hv v' hv'

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_nativeDiscMidpoint_physical_tube_biLipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_nativeDiscMidpoint_physical_tube_biLipschitz

end JainFirst.Unconditional.DiscNonlinear
