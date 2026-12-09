module

public import JainFirst.Floer.V4.PairExistence.RoundGraphChordReadout
public import JainFirst.Floer.V4.PairExistence.SpatialChordFibreSplice
public import JainFirst.Floer.V4.PairExistence.RoundGraphNativeChartTransition
public import JainFirst.Floer.V4.PairExistence.RoundGraphRotationFrameField
public import JainFirst.Floer.V4.PairExistence.StripSphereTransport
import all JainFirst.Floer.V4.PairExistence.RoundGraphStripSpatialFormula
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition
import all JainFirst.Floer.V4.PairExistence.StationaryAdaptedSymplecticPlanes
import all JainFirst.Analysis.SpatialChartMixedDifferential

/-! At either compact chord end the finite-feature chart derivative is
the limit of the actual physical fibre derivatives on the cylindrical end. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open JainFirst.Analysis
open scoped ContDiff Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 150000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}

local notation "D" => Dart E
local notation "SphereProduct" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel D
local notation "Raw" => (D → Fin 3 → ℝ)
local notation "Rotation" => (D → Matrix (Fin 3) (Fin 3) ℝ)
local notation "Features" => (ℝ × (Raw × Rotation))
local notation "Input" => (Features × Fibre)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "Adapted" => PartialDiffeomorph Iₛ 𝓘(ℝ,Fibre) SphereProduct Fibre ∞
local notation "side" b => (ite (b = true) chordFinish chordStart)
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)

variable (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

local notation "w" => heightGraphStripStraightenedMap G X Y φ u
local notation "a" => roundGraphSpatialFeatures G φ u T
local notation "k" => roundGraphRotationChartParameter G φ u T

theorem roundGraphChordReadoutPoint_features_zero
    (A : StripData (I := Iₛ) (sphereProductForm D))
    (hA : A.hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian) (q : Square) :
    roundGraphChordReadoutPoint G φ u A (a q,0) = w q := by
  rw [roundGraphChordReadoutPoint_features,roundGraphSpatialCompactTube_zero,
    heightGraphStripStraightenedMap_apply]
  unfold chordFlow chordVectorField
  rw [hA]

theorem roundGraphChordReadoutDomain_features_zero
    (A : StripData (I := Iₛ) (sphereProductForm D))
    (hA : A.hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
    (ψ : Adapted) (q : Square) (hψ : w q ∈ ψ.source) :
    (a q,0) ∈ roundGraphChordReadoutDomain G φ u A ψ := by
  refine ⟨?_,?_⟩
  · change roundGraphSpatialAmbient G φ u (a q,0) ∈ sphereProductAmbientOpen D
    have h := congrFun (roundGraphSpatialAmbient_eq_compactTube G φ u T q) (0 : Fibre)
    change roundGraphSpatialAmbient G φ u (a q,0) =
      sphereProductInclusion D (roundGraphSpatialCompactTube G φ u T (q,0)) at h
    rw [h]
    exact sphereProductInclusion_mem_ambientOpen D _
  · change roundGraphChordReadoutPoint G φ u A (a q,0) ∈ ψ.source
    rw [roundGraphChordReadoutPoint_features_zero G φ u T A hA]
    exact hψ

/-- The geometric zero-fibre Jacobian agrees with the compact feature
reading on the entire closed strip, including its two nonlinear side traces. -/
theorem roundGraphChordReadout_derivative_eq_rotation
    (A : StripData (I := Iₛ) (sphereProductForm D))
    (hA : A.hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
    (ψ : Adapted) {δ : ℝ}
    (S : SpatialStripTube Iₛ (M := SphereProduct) δ (roundGraphSpatialPlanes G φ u T))
    (hS : S.compactTube = roundGraphSpatialCompactTube G φ u T)
    {z : Point} (hz : z ∈ closedStrip)
    (hψ : w (stripParameter z.1,chordParameter z.2) ∈ ψ.source) :
    fiberDerivative (roundGraphChordReadout G φ u A ψ)
        (a (stripParameter z.1,chordParameter z.2),0) =
      roundGraphRotationChartTransition G φ u ψ (k (stripParameter z.1,chordParameter z.2)) := by
  let q : Square := (stripParameter z.1,chordParameter z.2)
  let U := S.undoHamiltonian A (hσ).isNondegenerate
  obtain ⟨hU,hFrame⟩ := roundGraph_undoHamiltonian_centre_frame G φ u T S A hA hS hz
  have hψ₀ : U.tube (z,0) ∈ ψ.source := hU.symm ▸ hψ
  have hD := U.hasFDerivAt_coordinateTube_fibre ψ hz (mem_ball_self U.radius_pos) hψ₀
  have hD₀ := roundGraphChordReadoutDomain_features_zero G φ u T A hA ψ q hψ
  have hO := isOpen_roundGraphChordReadoutDomain G φ u A ψ
  have hEval := hasFDerivAt_fiberDerivative (roundGraphChordReadout G φ u A ψ)
    (((contDiffOn_roundGraphChordReadout G φ u A ψ _ hD₀).contDiffAt (hO.mem_nhds hD₀)).differentiableAt (by simp))
  have hEq : (fun x ↦ roundGraphChordReadout G φ u A ψ (a q,x)) = fun x ↦ U.coordinateTube ψ (z,x) :=
    funext fun x ↦ roundGraphChordReadout_eq_actual G φ u T A ψ S hS z x
  rw [hEq] at hEval
  have hCL := hEval.fderiv.symm.trans hD.fderiv
  rw [hCL]
  apply ContinuousLinearMap.ext
  intro x
  change partialChartFrame ψ (U.tube (z,0)) hψ₀
      ((U.tube_frame z 0 (mem_ball_self U.radius_pos)).symm x) = _
  erw [hFrame x,partialChartFrame_eq_of_eq ψ hψ₀ hψ hU]
  exact (roundGraphRotationChartTransition_eq G φ u T ψ q hψ x).symm

/-- Compactifying the longitudinal coordinate preserves the actual
computed fibre derivative at the limiting chord point. -/
theorem roundGraphChordReadout_derivative_at_end
    (A : StripData (I := Iₛ) (sphereProductForm D))
    (hA : A.hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
    (ψ : Adapted) {δ : ℝ}
    (S : SpatialStripTube Iₛ (M := SphereProduct) δ (roundGraphSpatialPlanes G φ u T))
    (hS : S.compactTube = roundGraphSpatialCompactTube G φ u T)
    (positive : Bool) (t : ChordInterval) (hψ : w (side positive,t) ∈ ψ.source) :
    fiberDerivative (roundGraphChordReadout G φ u A ψ) (a (side positive,t),0) =
      roundGraphRotationChartTransition G φ u ψ (k (side positive,t)) := by
  let q₀ : Square := (side positive,t)
  let q (s : ℝ) : Square := (stripParameter s,t)
  have hqs : Tendsto stripParameter (tail positive) (𝓝 (side positive)) := by
    cases positive
    · exact stripParameter_tendsto_atBot
    · exact stripParameter_tendsto_atTop
  have hq : Tendsto q (tail positive) (𝓝 q₀) := hqs.prodMk_nhds tendsto_const_nhds
  let F := roundGraphChordReadout G φ u A ψ
  let O := roundGraphChordReadoutDomain G φ u A ψ
  have hO := isOpen_roundGraphChordReadoutDomain G φ u A ψ
  have hqO : (a q₀,0) ∈ O := roundGraphChordReadoutDomain_features_zero G φ u T A hA ψ q₀ hψ
  have hD := (((contDiffOn_roundGraphChordReadout G φ u A ψ) _ hqO).contDiffAt
    (hO.mem_nhds hqO)).continuousAt_fderiv (by simp)
  have hFD : ContinuousAt (fiberDerivative F) (a q₀,0) := by
    unfold fiberDerivative
    exact hD.clm_comp continuousAt_const
  have hFQ : Tendsto (fun s ↦ (a (q s),(0 : Fibre))) (tail positive) (𝓝 (a q₀,0)) :=
    (((a).continuous.continuousAt.tendsto).comp hq).prodMk_nhds tendsto_const_nhds
  have h₀ := hFD.tendsto.comp hFQ
  have hk : Continuous k := continuous_snd.comp (a).continuous
  have h₁ := ((contDiffAt_roundGraphRotationChartTransition G φ u T ψ q₀ hψ).continuousAt.tendsto).comp
    (hk.continuousAt.tendsto.comp hq)
  have hNear : ∀ᶠ s in tail positive, w (q s) ∈ ψ.source :=
    (((w).continuous.continuousAt.tendsto).comp hq).eventually (ψ.open_source.mem_nhds hψ)
  let : NeBot (tail positive) := by
    cases positive
    · change NeBot (atBot : Filter ℝ)
      infer_instance
    · change NeBot (atTop : Filter ℝ)
      infer_instance
  apply tendsto_nhds_unique_of_eventuallyEq h₀ h₁
  filter_upwards [hNear] with s hs
  have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
  have hz : (s,(t : ℝ)) ∈ closedStrip := t.property
  have hs' : w (stripParameter s,chordParameter (t : ℝ)) ∈ ψ.source := by rw [ht]; exact hs
  simpa only [q,ht,Function.comp_apply] using
    roundGraphChordReadout_derivative_eq_rotation G φ u T A hA ψ S hS hz hs'

/-- A single constant linear coordinate normalizes the entire limiting
component fibre. The certified sphere rotations are constant on that
chord, so there is no time-dependent frame choice on the overlap. -/
theorem exists_roundGraphChordReadout_end_alignment
    (A : StripData (I := Iₛ) (sphereProductForm D))
    (hA : A.hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
    (ψ : Adapted) {δ : ℝ}
    (S : SpatialStripTube Iₛ (M := SphereProduct) δ (roundGraphSpatialPlanes G φ u T))
    (hS : S.compactTube = roundGraphSpatialCompactTube G φ u T)
    (positive : Bool) (c : SphereProduct) (hc : c ∈ ψ.source)
    (hCentre : ∀ t, w (side positive,t) = c)
    (hRot : ∀ t, T.matrixMap (side positive,t) =
      T.matrixMap (side positive,stripTransportMidpoint)) :
    ∃ e : Fibre ≃L[ℝ] Fibre, ∀ t : ChordInterval,
      (a (side positive,t),0) ∈ roundGraphChordReadoutDomain G φ u A ψ ∧
      fiberDerivative (roundGraphChordReadout G φ u A ψ) (a (side positive,t),0) =
        e.symm.toContinuousLinearMap := by
  let q₀ : Square := (side positive,stripTransportMidpoint)
  have hψ (t : ChordInterval) : w (side positive,t) ∈ ψ.source := by rw [hCentre]; exact hc
  let K := (T.tangentFromModel q₀).trans (partialChartFrame ψ (w q₀) (hψ _))
  refine ⟨K.symm,fun t ↦ ⟨roundGraphChordReadoutDomain_features_zero G φ u T A hA ψ _ (hψ t),?_⟩⟩
  rw [roundGraphChordReadout_derivative_at_end G φ u T A hA ψ S hS positive t (hψ t)]
  have hParam : k (side positive,t) = k q₀ := by
    unfold roundGraphRotationChartParameter
    exact Prod.ext (by rw [hCentre t,hCentre stripTransportMidpoint]) (hRot t)
  rw [hParam]
  apply ContinuousLinearMap.ext
  intro v
  exact roundGraphRotationChartTransition_eq G φ u T ψ q₀ (hψ _) v

end JainFirst.Floer.V4
