module

public import JainFirst.Unconditional.DiscScaleFrames.OrdinaryFeatures
public import JainFirst.Unconditional.DiscScaleFrames.OrdinaryProjectionSmooth
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTraceSpan
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFacePositiveScaleTraceProjection
public import Mathlib.Analysis.Calculus.Deriv.Prod
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTraceSpan
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients
import all Mathlib.Basic.Real.Basic

/-!
# Joint positive-scale projectors of the original ordinary boundary planes

The fixed native axis module spans each genuine boundary plane, including
proper and empty stages. The finite-feature readout uses one fixed midpoint.
Orthogonal projection is performed in the canonical Hilbert readout and
conjugated back to the original native model fibre.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Module Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.DiscScaleFrames

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise DiscNonlinear
open OrdinaryStage

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 160000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}
  {stage : Finset E} {x : mixedStageChord G (P.data stage) stage} {upper : Bool}
  {b : OrdinaryFaceFibre G φ P stage x upper}
  (R : RetainedOrdinaryDiscActualTransport b) (node : ℝ)
  (ε₀ : ℝ) (hε₀ : 0 < ε₀)

local notation "D" => Dart E
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Ambient" => D → Vec3
local notation "Hilbert" => PiLp 2 (fun _ : D ↦ EuclideanSpace ℝ (Fin 2))
local notation "Endo" => Fibre →L[ℝ] Fibre
local notation "Aₛ" => retainedNativeDiscAxes G φ axes εL stage
local notation "m₀" => ordinaryDiscFaceCore b node hε₀
local notation "F₀" => mixedStageCompatibleCoreSpatialAmbient G φ Aₛ m₀
local notation "e" => roundGraphSpatialFibreHilbert (E := E)
local notation "time" j:max => mixedStageCompatibleCoreSpatialTraceTime j

/-- The literal fixed axis module used by the original native boundary
trace. This transparent name keeps the imported private implementation
out of the exported scale-family signatures. -/
def ordinaryTraceAxisModule (j : Bool) : Submodule ℝ (D → Fin 3 → ℝ) :=
  if j then mixedStageCompatibleAxisModule stage else graphCompatibleAxisModule G φ .vertex

local notation "Axis" j:max => ordinaryTraceAxisModule (G := G) (φ := φ) (stage := stage) j

/-- The actual native finite-generator readout, with its original centre,
transport and boundary time. Its formula is the original trace linear map. -/
def ordinaryNativeTraceLinear (axes' : D → Vec3)
    (u : MixedStageCompatibleCoreMap G stage)
    (T : StripProductTransport (u.straightened axes')) (j : Bool) (s : ℝ) :
    Axis j →ₗ[ℝ] Fibre :=
  let a := (mixedStageCompatibleCoreSpatialFeatureMap G axes' u T (s,time j), (0 : Fibre))
  (mixedStageCompatibleCoreSpatialRead G φ axes' u a).toLinearMap.comp
    ((graphAxisAmbientVelocity (mixedStageCompatibleCoreSpatialAmbient G φ axes' u a)).comp
      (Axis j).subtype)

private theorem ordinary_closedStrip_edge (j : Bool) (s : ℝ) :
    (s,time j) ∈ Floer.closedStrip := by
  cases j <;> simp [Floer.closedStrip, mixedStageCompatibleCoreSpatialTraceTime]

/-- The native finite axis generator evaluated through the fixed reference
ambient readout at the original scale-dependent features. -/
def ordinaryPositiveScaleTraceLinear (j : Bool) (p : ℝ × ℝ) :
    Axis j →ₗ[ℝ] Fibre :=
  let a := (jointPositiveScaleOrdinaryFeatures R node (p.1,p.2,time j), (0 : Fibre))
  (mixedStageCompatibleCoreSpatialRead G φ Aₛ m₀ a).toLinearMap.comp
    ((graphAxisAmbientVelocity (F₀ a)).comp (Axis j).subtype)

theorem ordinaryPositiveScaleTraceLinear_eq_actual
    (hH : (P.data stage).hamiltonian = (mixedStageRoundData Aₛ).hamiltonian)
    (j : Bool) (ε : ℝ) (hε : 0 < ε) (s : ℝ) :
    ordinaryPositiveScaleTraceLinear R node ε₀ hε₀ j (ε,s) =
      ordinaryNativeTraceLinear (G := G) (φ := φ) Aₛ (ordinaryDiscFaceCore b node hε)
        (R.transport node ε hε) j s := by
  unfold ordinaryPositiveScaleTraceLinear ordinaryNativeTraceLinear
  rw [jointPositiveScaleOrdinaryFeatures_eq_actual R node hH ε hε _
    (ordinary_closedStrip_edge j s)]
  simp only [mixedStageCompatibleCoreSpatialRead,
    ordinaryPositiveScale_ambient_eq (b := b) node hH ε₀ hε₀ ε hε]

/-- The fixed Hilbert readout of the actual finite-generator range. -/
def ordinaryPositiveScaleHilbertPlane (j : Bool) (p : ℝ × ℝ) : Submodule ℝ Hilbert :=
  (ordinaryPositiveScaleTraceLinear R node ε₀ hε₀ j p).range.map (e).toLinearMap

theorem ordinaryPositiveScaleHilbertPlane_eq_actual
    (hH : (P.data stage).hamiltonian = (mixedStageRoundData Aₛ).hamiltonian)
    (j : Bool) (ε : ℝ) (hε : 0 < ε) (s : ℝ) :
    ordinaryPositiveScaleHilbertPlane R node ε₀ hε₀ j (ε,s) =
      (mixedStageCompatibleCoreSpatialPlanes G φ Aₛ (ordinaryDiscFaceCore b node hε)
        (R.transport node ε hε) j s).map (e).toLinearMap := by
  unfold ordinaryPositiveScaleHilbertPlane
  rw [ordinaryPositiveScaleTraceLinear_eq_actual R node ε₀ hε₀ hH j ε hε s]
  have hr : (ordinaryNativeTraceLinear (G := G) (φ := φ) Aₛ
      (ordinaryDiscFaceCore b node hε) (R.transport node ε hε) j s).range =
        mixedStageCompatibleCoreSpatialPlanes G φ Aₛ (ordinaryDiscFaceCore b node hε)
          (R.transport node ε hε) j s := by
    change (mixedStageCompatibleCoreSpatialTraceLinear G φ Aₛ
      (ordinaryDiscFaceCore b node hε) (R.transport node ε hε) j s).range = _
    exact mixedStageCompatibleCoreSpatialTraceLinear_range G φ Aₛ
      (ordinaryDiscFaceCore b node hε) (R.transport node ε hε) j s
  rw [hr]

theorem contDiffOn_ordinaryPositiveScaleTraceVector
    (hH : (P.data stage).hamiltonian = (mixedStageRoundData Aₛ).hamiltonian)
    (j : Bool) (v : Axis j) :
    ContDiffOn ℝ ∞ (fun p ↦ ordinaryPositiveScaleTraceLinear R node ε₀ hε₀ j p v)
      positiveScaleEdge := by
  let i (p : ℝ × ℝ) : ℝ × (ℝ × ℝ) := (p.1,p.2,time j)
  have hi : ContDiff ℝ ∞ i := by fun_prop
  have hI : MapsTo i positiveScaleEdge positiveScaleClosedStrip :=
    fun p hp ↦ ⟨hp.1, ordinary_closedStrip_edge j p.2⟩
  let a (p : ℝ × ℝ) := (jointPositiveScaleOrdinaryFeatures R node (i p), (0 : Fibre))
  have ha : ContDiffOn ℝ ∞ a positiveScaleEdge :=
    ((contDiffOn_jointPositiveScaleOrdinaryFeatures R node).comp hi.contDiffOn hI).prodMk
      contDiffOn_const
  have hM : MapsTo a positiveScaleEdge
      (mixedStageCompatibleCoreSpatialCoefficientDomain G φ Aₛ m₀) := by
    intro p hp
    have hMid := (ordinaryDiscFace_straightened_transport_midpoint b hH node hε₀).trans
      (ordinaryDiscFace_straightened_transport_midpoint b hH node hp.1).symm
    rw [nativeDiscSpatialCoefficientDomain_eq_of_midpoint G φ Aₛ m₀
      (ordinaryDiscFaceCore b node hp.1) hMid]
    dsimp only [a, i]
    rw [jointPositiveScaleOrdinaryFeatures_eq_actual R node hH p.1 hp.1 _
      (ordinary_closedStrip_edge j p.2)]
    exact mixedStageCompatibleCoreSpatialEdgeFeature_mem_domain G φ Aₛ
      (ordinaryDiscFaceCore b node hp.1) (R.transport node p.1 hp.1) j p.2
  have hRead := (contDiffOn_mixedStageCompatibleCoreSpatialRead G φ Aₛ m₀).comp ha hM
  let c : Ambient := fun d ↦ toLp 2 (v.val d)
  have hVal : ContDiffOn ℝ ∞ (fun p ↦ spatialAmbientHeightField D c (F₀ (a p)))
      positiveScaleEdge :=
    (spatialAmbientHeightField D c).contDiff.comp_contDiffOn
      ((contDiff_mixedStageCompatibleCoreSpatialAmbient G φ Aₛ m₀).comp_contDiffOn ha)
  refine (hRead.clm_apply hVal).congr ?_
  intro p hp
  change mixedStageCompatibleCoreSpatialRead G φ Aₛ m₀ (a p)
      (graphAxisAmbientVelocity (F₀ (a p)) v.val) =
    mixedStageCompatibleCoreSpatialRead G φ Aₛ m₀ (a p)
      (spatialAmbientHeightField D c (F₀ (a p)))
  rw [graphAxisAmbientVelocity_eq_heightField]

theorem contDiffOn_ordinaryPositiveScaleHilbertProjection
    (hH : (P.data stage).hamiltonian = (mixedStageRoundData Aₛ).hamiltonian)
    (j : Bool) :
    ContDiffOn ℝ ∞ (fun p ↦ (ordinaryPositiveScaleHilbertPlane R node ε₀ hε₀ j p).starProjection)
      positiveScaleEdge := by
  classical
  let A := Axis j
  let basis := Module.finBasis ℝ A
  let Q := ordinaryPositiveScaleHilbertPlane R node ε₀ hε₀ j
  let q (p : ℝ × ℝ) (k : Fin (finrank ℝ A)) :=
    e (ordinaryPositiveScaleTraceLinear R node ε₀ hε₀ j p (basis k))
  have hRank (p : ℝ × ℝ) (hp : p ∈ positiveScaleEdge) :
      finrank ℝ (Q p) = finrank ℝ (mixedStageBoundaryBrane G φ stage j).modelSpace := by
    rw [show Q p = _ from ordinaryPositiveScaleHilbertPlane_eq_actual
      R node ε₀ hε₀ hH j p.1 hp.1 p.2]
    rw [← (Submodule.equivMapOfInjective (e).toLinearMap (e).injective _).finrank_eq]
    exact mixedStageCompatibleCoreSpatialPlanes_finrank G φ Aₛ
      (ordinaryDiscFaceCore b node hp.1) (R.transport node p.1 hp.1) j p.2
  apply contDiffOn_starProjection_of_spanning isOpen_positiveScaleEdge Q hRank q
  · intro k
    exact (e).contDiff.comp_contDiffOn
      (contDiffOn_ordinaryPositiveScaleTraceVector R node ε₀ hε₀ hH j (basis k))
  · intro p hp
    let L := (e).toLinearMap.comp (ordinaryPositiveScaleTraceLinear R node ε₀ hε₀ j p)
    have h := congrArg (Submodule.map L) basis.span_eq
    rw [Submodule.map_span, ← Set.range_comp', Submodule.map_top] at h
    change Submodule.span ℝ (range (q p)) = _ at h
    exact h.trans (LinearMap.range_comp _ _)

/-- Conjugate the canonical Hilbert projector back to the original native
sup-norm model, retaining its exact range. -/
def ordinaryPositiveScaleProjection (j : Bool) (p : ℝ × ℝ) : Endo :=
  (e).symm.toContinuousLinearMap.comp
    ((ordinaryPositiveScaleHilbertPlane R node ε₀ hε₀ j p).starProjection.comp (e).toContinuousLinearMap)

theorem contDiffOn_ordinaryPositiveScaleProjection
    (hH : (P.data stage).hamiltonian = (mixedStageRoundData Aₛ).hamiltonian)
    (j : Bool) :
    ContDiffOn ℝ ∞ (ordinaryPositiveScaleProjection R node ε₀ hε₀ j) positiveScaleEdge :=
  contDiffOn_const.clm_comp
    ((contDiffOn_ordinaryPositiveScaleHilbertProjection R node ε₀ hε₀ hH j).clm_comp contDiffOn_const)

theorem ordinaryPositiveScaleProjection_fixed_iff
    (hH : (P.data stage).hamiltonian = (mixedStageRoundData Aₛ).hamiltonian)
    (ε : ℝ) (hε : 0 < ε) (j : Bool) (s : ℝ) (v : Fibre) :
    ordinaryPositiveScaleProjection R node ε₀ hε₀ j (ε,s) v = v ↔
      v ∈ mixedStageCompatibleCoreSpatialPlanes G φ Aₛ (ordinaryDiscFaceCore b node hε)
        (R.transport node ε hε) j s := by
  let U := ordinaryPositiveScaleHilbertPlane R node ε₀ hε₀ j (ε,s)
  have hU := ordinaryPositiveScaleHilbertPlane_eq_actual R node ε₀ hε₀ hH j ε hε s
  change U = _ at hU
  change (e).symm (U.starProjection (e v)) = v ↔ _
  constructor
  · intro hv
    have hEq : U.starProjection (e v) = e v :=
      ((e).apply_symm_apply _).symm.trans (congrArg e hv)
    have hm : e v ∈ U := Submodule.starProjection_eq_self_iff.mp hEq
    rw [hU] at hm
    obtain ⟨w, hw, hew⟩ := hm
    rwa [(e).injective hew] at hw
  · intro hv
    have hm : e v ∈ U := by
      rw [hU]
      exact ⟨v,hv,rfl⟩
    rw [Submodule.starProjection_eq_self_iff.mpr hm, (e).symm_apply_apply]

theorem ordinaryPositiveScaleProjection_idempotent
    (j : Bool) (p : ℝ × ℝ) :
    let proj := ordinaryPositiveScaleProjection R node ε₀ hε₀ j p
    proj * proj = proj := by
  let U := ordinaryPositiveScaleHilbertPlane R node ε₀ hε₀ j p
  apply ContinuousLinearMap.ext
  intro v
  change (e).symm (U.starProjection (e ((e).symm (U.starProjection (e v))))) =
    (e).symm (U.starProjection (e v))
  rw [(e).apply_symm_apply,
    Submodule.starProjection_eq_self_iff.mpr (U.starProjection_apply_mem (e v))]

/-- Outside the original insertion support, all positive scales have the
same original boundary projector. -/
theorem ordinaryPositiveScaleProjection_eq_exterior
    (j : Bool) (ε η s t : ℝ) (hs : 1/4 ≤ |s-node|) (ht : 1/4 ≤ |t-node|) :
    ordinaryPositiveScaleProjection R node ε₀ hε₀ j (ε,s) =
      ordinaryPositiveScaleProjection R node ε₀ hε₀ j (η,t) := by
  have hL : ordinaryPositiveScaleTraceLinear R node ε₀ hε₀ j (ε,s) =
      ordinaryPositiveScaleTraceLinear R node ε₀ hε₀ j (η,t) := by
    unfold ordinaryPositiveScaleTraceLinear
    rw [jointPositiveScaleOrdinaryFeatures_eq_exterior R node ε _ hs,
      jointPositiveScaleOrdinaryFeatures_eq_exterior R node η _ ht]
  have hPlane : ordinaryPositiveScaleHilbertPlane R node ε₀ hε₀ j (ε,s) =
      ordinaryPositiveScaleHilbertPlane R node ε₀ hε₀ j (η,t) :=
    congrArg (fun L : Axis j →ₗ[ℝ] Fibre ↦ L.range.map (e).toLinearMap) hL
  exact congrArg (fun U : Submodule ℝ Hilbert ↦
    (e).symm.toContinuousLinearMap.comp (U.starProjection.comp (e).toContinuousLinearMap)) hPlane

/-- The true longitudinal derivative with scale held fixed. -/
def ordinaryPositiveScaleProjectionDs (j : Bool) (p : ℝ × ℝ) : Endo :=
  fderiv ℝ (ordinaryPositiveScaleProjection R node ε₀ hε₀ j) p (0,1)

theorem contDiffOn_ordinaryPositiveScaleProjectionDs
    (hH : (P.data stage).hamiltonian = (mixedStageRoundData Aₛ).hamiltonian)
    (j : Bool) :
    ContDiffOn ℝ ∞ (ordinaryPositiveScaleProjectionDs R node ε₀ hε₀ j) positiveScaleEdge :=
  ((contDiffOn_ordinaryPositiveScaleProjection R node ε₀ hε₀ hH j).fderiv_of_isOpen
    isOpen_positiveScaleEdge (by simp)).clm_apply contDiffOn_const

theorem ordinaryPositiveScaleProjectionDs_eq_deriv
    (hH : (P.data stage).hamiltonian = (mixedStageRoundData Aₛ).hamiltonian)
    (ε : ℝ) (hε : 0 < ε) (j : Bool) (s : ℝ) :
    ordinaryPositiveScaleProjectionDs R node ε₀ hε₀ j (ε,s) =
      deriv (fun t : ℝ ↦ ordinaryPositiveScaleProjection R node ε₀ hε₀ j (ε,t)) s := by
  have hp : (ε,s) ∈ positiveScaleEdge := ⟨hε,mem_univ s⟩
  have hP := (contDiffOn_ordinaryPositiveScaleProjection R node ε₀ hε₀ hH j).contDiffAt
    (isOpen_positiveScaleEdge.mem_nhds hp)
  have hi : HasDerivAt (fun t : ℝ ↦ (ε,t)) (0,1) s :=
    (hasDerivAt_const s ε).prodMk (hasDerivAt_id s)
  exact ((hP.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hi).deriv.symm

theorem ordinaryPositiveScaleProjectionDs_eq_zero_exterior
    (hH : (P.data stage).hamiltonian = (mixedStageRoundData Aₛ).hamiltonian)
    (ε : ℝ) (hε : 0 < ε) (j : Bool) (s : ℝ) (hs : 1/4 < |s-node|) :
    ordinaryPositiveScaleProjectionDs R node ε₀ hε₀ j (ε,s) = 0 := by
  rw [ordinaryPositiveScaleProjectionDs_eq_deriv R node ε₀ hε₀ hH ε hε j s]
  have hOpen : IsOpen {t : ℝ | 1/4 < |t-node|} :=
    isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
  have h : (fun t : ℝ ↦ ordinaryPositiveScaleProjection R node ε₀ hε₀ j (ε,t))
      =ᶠ[𝓝 s] (fun _ ↦ ordinaryPositiveScaleProjection R node ε₀ hε₀ j (ε,s)) := by
    filter_upwards [hOpen.mem_nhds hs] with t ht
    exact ordinaryPositiveScaleProjection_eq_exterior R node ε₀ hε₀ j ε ε t s ht.le hs.le
  rw [h.deriv_eq, deriv_const]

end JainFirst.Unconditional.DiscScaleFrames
