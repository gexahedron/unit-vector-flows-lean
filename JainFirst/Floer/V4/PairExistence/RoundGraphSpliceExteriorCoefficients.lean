module

public import JainFirst.Floer.V4.PairExistence.SpatialStripShiftFrameCovariance
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialNonlinearStructure
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientIdentification
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficients
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain
import all JainFirst.NativeInterface.Data

/-! The outer finite coefficient models are the original graph formulas
conjugated by the fixed actual component fibre frames. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 3600000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}

local notation "D" => Dart E
local notation "Mₛ" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "σ" => sphereProductForm D

variable (u : HeightGraphStripMap G X Y)
  (A : StripData (I := Iₛ) σ) (e : Fibre ≃L[ℝ] Fibre)

@[expose] def roundGraphSpliceExteriorPrincipal (p : Jets × Fibre) : Fibre →L[ℝ] Fibre := by
  let ζ : Jets × Fibre := (p.1,e p.2)
  let J : Fibre →L[ℝ] Fibre := roundGraphSpatialPrincipal G φ u A.complexStructure ζ
  exact e.symm.toContinuousLinearMap.comp (J.comp e.toContinuousLinearMap)

@[expose] def roundGraphSpliceExteriorResidual (p : Jets × Fibre) : Fibre := by
  let ζ : Jets × Fibre := (p.1,e p.2)
  let f : Fibre := roundGraphSpatialZerothResidual G φ u A.complexStructure ζ
  exact e.symm f

theorem contDiffOn_roundGraphSpliceExteriorCoefficients {U : Set Jets} {r r' : ℝ}
    (hG : ContDiffOn ℝ ∞ (roundGraphSpatialPrincipal G φ u A.complexStructure) (U ×ˢ ball 0 r))
    (hF : ContDiffOn ℝ ∞ (roundGraphSpatialZerothResidual G φ u A.complexStructure) (U ×ˢ ball 0 r))
    (he : MapsTo e (ball 0 r') (ball 0 r)) :
    ContDiffOn ℝ ∞ (roundGraphSpliceExteriorPrincipal G φ u A e) (U ×ˢ ball 0 r') ∧
      ContDiffOn ℝ ∞ (roundGraphSpliceExteriorResidual G φ u A e) (U ×ˢ ball 0 r') := by
  let f (p : Jets × Fibre) : Jets × Fibre := (p.1,e p.2)
  have hf : ContDiff ℝ ∞ f := contDiff_fst.prodMk (e.contDiff.comp contDiff_snd)
  have hSub : MapsTo f (U ×ˢ ball 0 r') (U ×ˢ ball 0 r) := fun p hp ↦ ⟨hp.1,he hp.2⟩
  exact ⟨contDiffOn_const.clm_comp ((hG.comp hf.contDiffOn hSub).clm_comp contDiffOn_const),
    e.symm.contDiff.comp_contDiffOn (hF.comp hf.contDiffOn hSub)⟩

/-- At every active exterior point, the assembled coefficient equals the
literal geometric coefficient of the whole tube at the same displacement. -/
theorem roundGraphSpliceExteriorCoefficients_eq_pair
    (R : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))
    {δ : ℝ} {P : Bool → ℝ → Submodule ℝ Fibre}
    (T : SpatialStripTube Iₛ (M := Mₛ) δ P)
    (S : SpatialStripTube Iₛ (M := Mₛ) δ (roundGraphSpatialPlanes G φ u R))
    (hS : S.compactTube = roundGraphSpatialCompactTube G φ u R)
    (hHeight : chordVectorField A =
      fun _ ↦ (σ).hamiltonianVectorField (sphereProductHeight (roundGraphHeightAxes G φ X Y)))
    (a : ℝ) {z : Point} (hz : z ∈ openStrip) {x : Fibre}
    (hx : x ∈ ball 0 T.radius) (hs : e x ∈ ball 0 S.radius)
    (hEq : T.tube =ᶠ[𝓝 (z,x)] fun p ↦ S.tube (p.1+(a,0),e p.2))
    (b : Jets) (hb : b = roundGraphSpatialJetAt G φ u R (z+(a,0))) :
    roundGraphSpliceExteriorPrincipal G φ u A e (b,x) = T.pairPrincipalInFrame A z x ∧
      roundGraphSpliceExteriorResidual G φ u A e (b,x) = T.pairZerothResidualInFrame A z x := by
  have hZ : z+(a,0) ∈ openStrip := by
    change (z+(a,0)).2 ∈ Ioo (0 : ℝ) 1
    rwa [Prod.snd_add,add_zero]
  have hc := roundGraphSpatialCoefficientDomain_mem_of_tube G φ u R S hS (z+(a,0)) (e x) hs
  have hG := roundGraphSpatialPrincipal_eq_pair G φ u R S hS A (z+(a,0)) (Ioo_subset_Icc_self hZ) (e x) hs hc
  have hF := roundGraphSpatialZerothResidual_eq_pair G φ u R S hS A hHeight (z+(a,0)) hZ (e x) hs hc
  have he := S.pairCoefficients_horizontalShift T e a A hz hx hs hEq
  refine ⟨?_,?_⟩
  · rw [roundGraphSpliceExteriorPrincipal,hb,hG]
    exact he.1.symm
  · rw [roundGraphSpliceExteriorResidual,hb,hF]
    exact he.2.symm

end JainFirst.Floer.V4
