module

public import JainFirst.Unconditional.DiscFiniteEnergy.OrdinaryCentre
public import JainFirst.Unconditional.DiscFiniteEnergy.OrdinaryGeometry
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscOrdinaryExactBackground
public import JainFirst.NativePairedCompletedZeroEnergyReadout
public import JainFirst.Analysis.DirectionalDerivativeLpEqOn
public import JainFirst.Floer.V4.PairExistence.SphereProductStripFiniteEnergy
import all JainFirst.Floer.StripCore
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Native.BlockF2ClosedCore

/-! Finite original energy for every smooth physical solution in the same
retained ordinary face tube. The positive original weighted first jet gives
unweighted L² displacement and velocity. Subtracting the literal centre
before differentiating the finite ambient readout avoids integrating a
constant background error over the infinite strip. All ordinary stages,
including the empty stage, use their unchanged original datum and reader. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscFiniteEnergy

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue DiscNonlinear
open OrdinaryStage SelectedWeight TrineFace JainFirst.Pairwise JainFirst.Analysis
open JainFirst.NativePairedCompletedZero
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL}
  {δ : ℝ}

local notation "Point" => (ℝ × ℝ)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "ν" => ((volume : Measure Point).restrict Floer.openStrip)
local notation "ds" => ((1,0) : Point)

/-- Positive original weight controls the actual longitudinal velocity of
the physical map in the supplied original face tube. Smoothness is asked
only of that physical map, never of an independent coordinate. -/
theorem ordinary_native_longitudinal_memLp_two
    {s : Finset E} {x : mixedStageChord G (P.data s) s} {side : Bool}
    (b : OrdinaryFaceFibre G φ P s x side) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    (readAxes : Dart E → Vec3)
    (hH : (P.data s).hamiltonian = (mixedStageRoundData readAxes).hamiltonian)
    (T : StripProductTransport ((ordinaryDiscFaceCore b node hε).straightened readAxes))
    {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube Iₛ (M := Dart E → UnitSphere) δ planes)
    (hplanes : planes = mixedStageCompatibleCoreSpatialPlanes G φ readAxes
      (ordinaryDiscFaceCore b node hε) T)
    (hTube : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ readAxes
      (ordinaryDiscFaceCore b node hε) T)
    (hMap : S.map 0 = ordinaryPreglue b node hε) (hδ : 0 < δ)
    (v : StripW1p δ planes 4) (hv : v ∈ S.region)
    (hs : ContMDiffOn 𝓘(ℝ,Point) Iₛ ∞ (stripMap (S.map v)) Floer.closedStrip) :
    MemLp (fun z ↦ fderiv ℝ
      (sphereProductInclusion (Dart E) ∘ stripMap (S.map v)) z ds) 2 ν := by
  let m := ordinaryDiscFaceCore b node hε
  let χ := mixedStageCompatibleCoreSpatialFeatureMap G readAxes m T
  let Λ := mixedStageCompatibleCoreSpatialAmbient G φ readAxes m
  let ξ : Point → Fibre := S.fullBoundedValue v
  let K := range (mixedStageCompatibleCoreSpatialFeatures G readAxes m T)
  have ho : IsOpen (Floer.openStrip : Set Point) := isOpen_Ioo.preimage continuous_snd
  have hN (z : Point) (hz : z ∈ Floer.openStrip) : Floer.closedStrip ∈ 𝓝 z :=
    stripClosed_mem_nhds hz
  have hξ := ordinary_tube_value_smooth_of_physicalSmooth G φ readAxes m T
    S hplanes hTube v hv hs
  have hχ := contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G readAxes m T
  have hK : IsCompact K :=
    isCompact_range (mixedStageCompatibleCoreSpatialFeatures G readAxes m T).continuous
  have hχK : MapsTo χ Floer.openStrip K := fun z _ ↦
    ⟨(stripParameter z.1,chordParameter z.2),rfl⟩
  obtain ⟨bg,_,hJet⟩ := exists_ordinaryDisc_native_background hH b node hε T
  have hBg (z : Point) (hz : z ∈ Floer.openStrip) : ‖fderiv ℝ χ z ds‖ ≤ ‖bg‖ := by
    rw [← fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)]
    have hj : (bg z).2.1 = fderivWithin ℝ χ Floer.closedStrip z ds :=
      congrArg (fun a : RoundGraphSpatialJetFeatures E ↦ a.2.1)
        (hJet z (Ioo_subset_Icc_self hz))
    rw [← hj]
    exact (norm_fst_le (bg z).2).trans
      ((norm_snd_le (bg z)).trans (bg.norm_coe_le_norm z))
  have hCentreEq : EqOn
      (sphereProductInclusion (Dart E) ∘ stripMap (ordinaryPreglue b node hε))
      (fun z ↦ Λ (χ z,(0 : Fibre))) Floer.closedStrip := by
    have h := ordinary_tube_ambient_readback G φ readAxes m T S hplanes hTube
      0 S.zero_mem_region
    simpa only [hMap,map_zero,FunLike.coe_zero,Pi.zero_apply] using h
  have hCentre : MemLp (fun z ↦ fderiv ℝ (fun q ↦ Λ (χ q,(0 : Fibre))) z ds) 2 ν :=
    memLp_fderiv_apply_of_eqOn_neighbourhood ho.measurableSet hN hCentreEq ds
      (ordinary_preglue_longitudinal_memLp_two b node hε)
  obtain ⟨hξL2,hξsL2⟩ := completed_value_and_velocity_memLp_two S hδ v hξ
  have hRead := memLp_reference_subtracted_velocity_two Λ
    (contDiff_mixedStageCompatibleCoreSpatialAmbient G φ readAxes m) χ ξ ho
    ((hχ.of_le (by simp)).mono (fun _ hz ↦ Ioo_subset_Icc_self hz))
    ((hξ.of_le (by simp)).mono (fun _ hz ↦ Ioo_subset_Icc_self hz)) hK hχK
    (norm_nonneg (S.fullBoundedValue v)) (norm_nonneg bg)
    (fun z _ ↦ (S.fullBoundedValue v).norm_coe_le_norm z) hBg hCentre hξL2 hξsL2
  exact memLp_fderiv_apply_of_eqOn_neighbourhood ho.measurableSet hN
    (ordinary_tube_ambient_readback G φ readAxes m T S hplanes hTube v hv).symm ds hRead

/-- The measured source is the original source transported by its fixed
conformal equivalence; the L² assertion is about the literal physical map
and original strip volume. -/
theorem ordinary_measured_longitudinal_memLp_two
    (W : RetainedJointOriginalDiscW P δ) (hw : StageWeight G φ P δ)
    (s : Finset E) (c : RetainedOrdinaryDiscCarrier P s)
    (node ε : ℝ) (hε : 0 < ε)
    (d : FaceConformalW1p c.2.1 node ε δ (W.ordinaryMeasured s c node ε hε).native.chart.planes)
    (hd : d ∈ (W.ordinaryMeasured s c node ε hε).region)
    (hsmooth : ContMDiffOn 𝓘(ℝ,Point) Iₛ ∞
      (stripMap ((W.ordinaryMeasured s c node ε hε).map d)) Floer.closedStrip) :
    MemLp (fun z ↦ fderiv ℝ
      (sphereProductInclusion (Dart E) ∘ stripMap ((W.ordinaryMeasured s c node ε hε).map d)) z ds)
      2 ν := by
  let Q := W.ordinaryMeasured s c node ε hε
  let v := Q.sourceEquiv.symm d
  let T := ((W.ordinary s).frames c).transport node ε hε
  let A := retainedNativeDiscAxes G φ axes εL s
  have hP : Q.native.chart.planes = mixedStageCompatibleCoreSpatialPlanes G φ A
      (ordinaryDiscFaceCore c.2.2 node hε) T :=
    ((W.ordinary s).rows c node ε hε).property.2.1
  have hTube : Q.native.tube.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ A
      (ordinaryDiscFaceCore c.2.2 node hε) T :=
    ((W.ordinary s).rows c node ε hε).property.2.2.1
  have hv : v ∈ Q.native.tube.region := by
    rw [Q.native.region_eq]
    exact hd
  have hMap : Q.native.tube.map 0 = ordinaryPreglue c.2.2 node hε :=
    (congrFun Q.native.map_eq 0).trans Q.native.centre_eq
  have hActual : Q.native.tube.map v = Q.map d := congrFun Q.native.map_eq v
  have hs : ContMDiffOn 𝓘(ℝ,Point) Iₛ ∞
      (stripMap (Q.native.tube.map v)) Floer.closedStrip := by
    rw [hActual]
    exact hsmooth
  have h := ordinary_native_longitudinal_memLp_two c.2.2 node hε A
    (retainedNativeDiscAxes_hamiltonian hw c.1) T Q.native.tube hP hTube hMap hw.1 v hv hs
  rw [hActual] at h
  exact h

/-- Finite original energy for every supplied regional physical solution
of every original ordinary disc face, including the empty stage. The only
recovery hypotheses are physical smoothness and the original equation. -/
theorem ordinary_measured_finiteEnergy
    (W : RetainedJointOriginalDiscW P δ) (hw : StageWeight G φ P δ)
    (s : Finset E) (c : RetainedOrdinaryDiscCarrier P s)
    (node ε : ℝ) (hε : 0 < ε)
    (d : FaceConformalW1p c.2.1 node ε δ (W.ordinaryMeasured s c node ε hε).native.chart.planes)
    (hd : d ∈ (W.ordinaryMeasured s c node ε hε).region)
    (hsmooth : ContMDiffOn 𝓘(ℝ,Point) Iₛ ∞
      (stripMap ((W.ordinaryMeasured s c node ε hε).map d)) Floer.closedStrip)
    (hEq : ∀ z ∈ Floer.openStrip,
      stripResidual (P.data s) ((W.ordinaryMeasured s c node ε hε).map d) z = 0) :
    IntegrableOn (stripDensity (P.data s) ((W.ordinaryMeasured s c node ε hε).map d)) Floer.openStrip := by
  exact sphereProduct_stripFiniteEnergy_of_longitudinal_memLp (Dart E) (P.data s)
    ((W.ordinaryMeasured s c node ε hε).map d) hsmooth hEq
    (ordinary_measured_longitudinal_memLp_two W hw s c node ε hε d hd hsmooth)

end JainFirst.Unconditional.DiscFiniteEnergy
