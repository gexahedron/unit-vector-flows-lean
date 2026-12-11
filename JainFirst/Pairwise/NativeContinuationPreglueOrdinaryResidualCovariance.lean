module

public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryAmbientJet
public import JainFirst.Native.BlockF2FibreFieldTransport
import all JainFirst.Analysis.RegionalReadoutJets
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import all JainFirst.Floer.StripDomain
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain

/-!
# Residual-aware covariance at the same actual recovered ordinary state

UNCOMPILED RESEARCH SOURCE. The physical source equality is local.
The original ordinary chart, the actual preglue tube and their original
radii are retained. Both reader derivatives act on the actual residual;
neither a zero equation nor an equality of whole ambient readers is used.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationPreglueResidual
open JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy
open JainFirst.Unconditional.StageGluing.BaseCorrection.Onto
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField stripFibreJetField_apply)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E F : Type} [Fintype V] [Fintype E] [DecidableEq E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "σ" => sphereProductForm D
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ι" => sphereProductInclusion D
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u

local instance residualCovarianceProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

-- Spell the original model in the ambient variable declaration. Local
-- notation captures section binders and is unsuitable at this command boundary.
variable {P : Floer.StripData
    (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
    (sphereProductForm (Dart E))}
  {stage : Finset E} {i o : mixedStageChord G P stage} (u : Floer.Strip P i o) {δ : ℝ}
  {K : ContinuationData
    (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
    (sphereProductForm (Dart E))}
  {lower upper : ChordInterval → Set (Dart E → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval →
    BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {input output : C(ChordInterval, Dart E → UnitSphere)}
  (A : FixedCoefficients (cobordismFixedBoundary_sphereProductInclusion (Dart E)) F)
  (C : CompletedPhysicalSection G φ axes u δ)
  {centre : C(ChordInterval × ChordInterval, Dart E → UnitSphere)}
  (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)

/-- The preglue reader derivative in the common-metric ambient calculus,
at its actual centre and its actual full zero displacement jet. -/
def preglueAmbientReaderCorrection (z : Point) : Fibre →L[ℝ] Fibre :=
  tubeReaderResidualCoefficient (roundSpatialAmbientStructure D P.complexStructure)
    (fun q : ℝ × Ambient ↦ spatialAmbientHeightField D axes q.2)
    (W.tube.ambientShift ι 0) z (0, 0, 0)

/-- The ordinary reader derivative at the literal recovered coordinate
and its full first jet in the original translated physical tube. -/
def ordinaryOffCentreAmbientReaderCorrection
    (shift : ℝ) (ξ : Point → Fibre) (z : Point) : Fibre →L[ℝ] Fibre :=
  tubeReaderResidualCoefficient (roundSpatialAmbientStructure D P.complexStructure)
    (fun q : ℝ × Ambient ↦ spatialAmbientHeightField D axes q.2)
    (C.tube.ambientShift ι shift) z (pointJet ξ z)

omit [DecidableEq E] in
/-- The actual physical preglue vertical derivative agrees with its
finite readout throughout the unchanged original fibre ball. -/
theorem preglueAmbientVertical_eq_readout
    {z : Point} (hz : z ∈ openStrip) {x : Fibre}
    (hx : x ∈ ball (0 : Fibre) W.tube.radius) :
    vertical (W.tube.ambientShift ι 0) z x =
      fiberDerivative A.readout (stripMap W.features z, x) := by
  have hRead : ∀ q ∈ Floer.closedStrip, ∀ v ∈ ball (0 : Fibre) W.tube.radius,
      A.readout (stripMap W.features q, v) = incl (W.tube.tube (q, v)) := by
    intro q hq v hv
    exact W.readout_tube q hq v (by simpa only [W.tube_radius] using hv)
  have hInclFun : (incl : Pt → Ambient) = ι := by
    rw [cobordismFixedBoundary_sphereProductInclusion, SmoothEmbedding.coe_ofIsSmoothEmbedding]
  have hPairZero : ((0 : ℝ), (0 : ℝ)) = (0 : Point) := rfl
  apply ContinuousLinearMap.ext
  intro v
  have hVertical := W.tube.vertical_ambientShift ι
    (sphereProductInclusion_contMDiff D) 0 hz hx v
  change vertical (W.tube.ambientShift ι 0) z x v =
    (mfderiv Iₛ 𝓘(ℝ, Ambient) (ι : Pt → Ambient)
      (W.tube.tube (z + (0, 0), x)) : Fibre →L[ℝ] Ambient)
        ((W.tube.tube_frame (z + (0, 0)) x hx).symm v) at hVertical
  rw [hPairZero, add_zero] at hVertical
  have h := readout_vertical_tube_frame
    (X := Fibre) (M := Pt) (I := Iₛ) (Amb := Ambient) (F := F)
    W.tube incl (stripMap W.features) A.readout A.readout_smooth hRead
    (Ioo_subset_Icc_self hz) hx ((W.tube.tube_frame z x hx).symm v)
  change fiberDerivative A.readout (stripMap W.features z, x)
      (W.tube.tube_frame z x hx ((W.tube.tube_frame z x hx).symm v)) =
    (mfderiv Iₛ 𝓘(ℝ, Ambient) (incl : Pt → Ambient)
      (W.tube.tube (z, x)) : Fibre →L[ℝ] Ambient)
        ((W.tube.tube_frame z x hx).symm v) at h
  rw [hInclFun] at h
  exact hVertical.trans (h.symm.trans
    (congrArg (fiberDerivative A.readout (stripMap W.features z, x))
      ((W.tube.tube_frame z x hx).apply_symm_apply v)))

/-- The ordinary vertical derivative is the original finite derivative
at the same feature and same fibre coordinate. -/
theorem ordinaryAmbientVertical_eq_readout
    (shift : ℝ) {z : Point} (hz : z ∈ openStrip) {x : Fibre}
    (hx : x ∈ ball (0 : Fibre) C.tube.radius) :
    vertical (C.tube.ambientShift ι shift) z x =
      fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ axes (core u))
        (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
          (z + (shift, 0)), x) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [C.tube.vertical_ambientShift ι (sphereProductInclusion_contMDiff D) shift hz hx]
  exact (mixedStageCompatibleCoreSpatialVertical_eq_tube G φ axes (core u) C.frame
    C.tube C.compactTube_eq (z + (shift, 0)) x hx v).symm

/-- Both actual finite fields are locally smooth at every recovered point
of the original ordinary ball. This uses no small replacement radius. -/
theorem actualOffCentreReadout_contDiffAt
    (shift : ℝ) (ξ : Point → Fibre) {z : Point} (hz : z ∈ openStrip)
    (hξ : ContDiffAt ℝ ∞ ξ z) (hx : ξ z ∈ ball (0 : Fibre) C.tube.radius) :
    ContDiffAt ℝ ∞ (ordinaryOffCentreToPreglueReadout G φ axes u A C W shift ξ) z ∧
      ContDiffAt ℝ ∞ (preglueToOrdinaryOffCentreReadout G φ axes u A C W shift ξ) z := by
  let χ := mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
  let V₀ := fun q : Point ↦ fiberDerivative A.readout (stripMap W.features q, (0 : Fibre))
  have hShift (q : Point) (hq : q ∈ Floer.closedStrip) : q + (shift, 0) ∈ Floer.closedStrip := by
    change (q + (shift, 0)).2 ∈ Icc (0 : ℝ) 1
    change q.2 ∈ Icc (0 : ℝ) 1 at hq
    simpa only [Prod.snd_add, add_zero] using hq
  have hχShift : ContDiffOn ℝ ∞ (fun q ↦ χ (q + (shift, 0))) Floer.closedStrip :=
    (contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame).comp
      (contDiff_id.add contDiff_const).contDiffOn hShift
  have hPair : ContDiffAt ℝ ∞ (fun q ↦ (χ (q + (shift, 0)), ξ q)) z :=
    (hχShift.contDiffAt (stripClosed_mem_nhds hz)).prodMk hξ
  have hV₀ : ContDiffAt ℝ ∞ V₀ z :=
    (RegionalReadoutJets.contDiff_readout_fiberDerivative A.readout_smooth).contDiffAt.comp z
      ((W.features_smooth.contDiffAt (stripClosed_mem_nhds hz)).prodMk contDiffAt_const)
  have hinj : Injective (V₀ z) :=
    A.readout_injective _ (W.features_mem (stripParameter z.1, chordParameter z.2))
  have hReader₀ : ContDiffAt ℝ ∞
      (fun q ↦ cobordismFixedBoundary_smoothLeftInverse (V₀ q)) z :=
    (contDiffOn_cobordismFixedBoundary_smoothLeftInverse.contDiffAt
      (isOpen_injective_frames.mem_nhds hinj)).comp z hV₀
  have hDomain := mem_coefficientDomain_of_tube G φ axes (core u) C.frame
    C.tube C.compactTube_eq (z + (shift, 0)) (ξ z) hx
  have hReader₁ : ContDiffAt ℝ ∞
      (fun q ↦ mixedStageCompatibleCoreSpatialRead G φ axes (core u)
        (χ (q + (shift, 0)), ξ q)) z :=
    ((contDiffOn_mixedStageCompatibleCoreSpatialRead G φ axes (core u)).contDiffAt
      ((isOpen_mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes (core u)).mem_nhds
        hDomain)).comp z hPair
  exact ⟨hReader₀.clm_comp
    ((contDiff_mixedStageCompatibleCoreSpatialVertical G φ axes (core u)).contDiffAt.comp z hPair),
    hReader₁.clm_comp hV₀⟩

/-- The two actual finite fields carry ambient physical variations in
both directions. This uses equality only at the displayed physical point. -/
theorem actualOffCentreAmbientVertical_compatibility
    (shift : ℝ) (ξ : Point → Fibre) {z : Point} (hz : z ∈ openStrip)
    (hx : ξ z ∈ ball (0 : Fibre) C.tube.radius)
    (hPoint : C.tube.tube (z + (shift, 0), ξ z) = stripMap centre z)
    (v : Fibre) :
    vertical (C.tube.ambientShift ι shift) z (ξ z)
        (preglueToOrdinaryOffCentreReadout G φ axes u A C W shift ξ z v) =
      vertical (W.tube.ambientShift ι 0) z 0 v ∧
    vertical (W.tube.ambientShift ι 0) z 0
        (ordinaryOffCentreToPreglueReadout G φ axes u A C W shift ξ z v) =
      vertical (C.tube.ambientShift ι shift) z (ξ z) v := by
  let M := ordinaryOffCentreToPreglueReadout G φ axes u A C W shift ξ
  let N := preglueToOrdinaryOffCentreReadout G φ axes u A C W shift ξ
  have hzC : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
  have hV₀ := preglueAmbientVertical_eq_readout A W hz (mem_ball_self W.tube.radius_pos)
  have hV₁ := ordinaryAmbientVertical_eq_readout G φ axes u C shift hz hx
  obtain ⟨hM, hN⟩ := ordinaryOffCentreReadout_eq_frames G φ axes u A C W shift ξ hzC hx hPoint
  have hReverse (a : Fibre) :
      vertical (C.tube.ambientShift ι shift) z (ξ z) (N z a) =
        vertical (W.tube.ambientShift ι 0) z 0 a := by
    let FO : Fibre ≃L[ℝ] Fibre := C.tube.tube_frame (z + (shift, 0)) (ξ z) hx
    let FP : Fibre ≃L[ℝ] Fibre := W.tube.frame 0 z
    let DIncl : Pt → Fibre →L[ℝ] Ambient := fun p ↦
      mfderiv Iₛ 𝓘(ℝ, Ambient) (incl : Pt → Ambient) p
    have hInclFun : (incl : Pt → Ambient) = ι := by
      rw [cobordismFixedBoundary_sphereProductInclusion, SmoothEmbedding.coe_ofIsSmoothEmbedding]
    have hDIncl (p : Pt) :
        DIncl p = (mfderiv Iₛ 𝓘(ℝ, Ambient) (ι : Pt → Ambient) p :
          Fibre →L[ℝ] Ambient) := by
      change (mfderiv Iₛ 𝓘(ℝ, Ambient) (incl : Pt → Ambient) p :
        Fibre →L[ℝ] Ambient) =
          (mfderiv Iₛ 𝓘(ℝ, Ambient) (ι : Pt → Ambient) p : Fibre →L[ℝ] Ambient)
      rw [hInclFun]
    have hPointD : DIncl (C.tube.tube (z + (shift, 0), ξ z)) =
        DIncl (stripMap centre z) := congrArg DIncl hPoint
    have hCentre (w : Fibre) :
        fiberDerivative A.readout (stripMap W.features z, (0 : Fibre)) (FP w) =
          DIncl (stripMap centre z) w := by
      change ((fderiv ℝ A.readout (stripMap W.features z, (0 : Fibre))).comp
          (ContinuousLinearMap.inr ℝ F Fibre)) (W.tube.frame 0 z w) =
        (mfderiv Iₛ 𝓘(ℝ, Ambient) (incl : Pt → Ambient)
          (stripMap centre z) : Fibre →L[ℝ] Ambient) w
      exact readout_vertical_centre_frame
        (X := Fibre) (M := Pt) (I := Iₛ) (Amb := Ambient) (F := F)
        («incl» := incl) (A := A) W hzC w
    have hN0 : N z = FO.toContinuousLinearMap.comp FP.symm.toContinuousLinearMap := hN
    rw [hV₁, hV₀, hN0]
    change fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ axes (core u))
        (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
          (z + (shift, 0)), ξ z) (FO (FP.symm a)) =
      fiberDerivative A.readout (stripMap W.features z, 0) a
    calc
      _ = DIncl (C.tube.tube (z + (shift, 0), ξ z))
          (FO.symm (FO (FP.symm a))) := by
        rw [hDIncl]
        exact mixedStageCompatibleCoreSpatialVertical_eq_tube G φ axes (core u)
          C.frame C.tube C.compactTube_eq (z + (shift, 0)) (ξ z) hx (FO (FP.symm a))
      _ = DIncl (C.tube.tube (z + (shift, 0), ξ z)) (FP.symm a) :=
        congrArg (DIncl (C.tube.tube (z + (shift, 0), ξ z)))
          (FO.symm_apply_apply (FP.symm a))
      _ = DIncl (stripMap centre z) (FP.symm a) :=
        congrArg (fun L : Fibre →L[ℝ] Ambient ↦ L (FP.symm a)) hPointD
      _ = fiberDerivative A.readout (stripMap W.features z, 0) (FP (FP.symm a)) :=
        (hCentre (FP.symm a)).symm
      _ = _ := congrArg (fiberDerivative A.readout (stripMap W.features z, 0))
        (FP.apply_symm_apply a)
  refine ⟨hReverse v, ?_⟩
  have hInv := (ordinaryOffCentreReadout_inverse G φ axes u A C W shift ξ hzC hx hPoint v).1
  calc
    _ = vertical (C.tube.ambientShift ι shift) z (ξ z) (N z (M z v)) :=
      (hReverse (M z v)).symm
    _ = _ := congrArg (vertical (C.tube.ambientShift ι shift) z (ξ z)) hInv

omit [DecidableEq E] in
private theorem pointJet_clm_apply
    {N : Point → Fibre →L[ℝ] Fibre} {η : Point → Fibre} {z : Point}
    (hN : DifferentiableAt ℝ N z) (hη : DifferentiableAt ℝ η z) :
    pointJet (fun q ↦ N q (η q)) z = stripFibreJetField N z (pointJet η z) := by
  have hD := (hN.hasFDerivAt.clm_apply hη.hasFDerivAt).fderiv
  simp only [pointJet, stripFibreJetField_apply, hD, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]

/-- The full literal coefficient covariance at the original recovered
state. The local physical source germ is exactly the certificate supplied
by actual splice recovery. The two reader terms are displayed with their
correct signs, and the original hH and continuation plateau are explicit. -/
theorem actualOffCentreFirstJet_covariance_with_residual
    (hH : P.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    {S : Set ℝ} (hExact : K.ExactOnStripData P S)
    (shift : ℝ) (ξ : Point → Fibre) {z : Point} (hz : z ∈ openStrip) (hzS : z.1 ∈ S)
    (hξ : ContDiffAt ℝ ∞ ξ z) (hx : ξ z ∈ ball (0 : Fibre) C.tube.radius)
    (hGerm : (fun q ↦ C.tube.tube (q + (shift, 0), ξ q)) =ᶠ[𝓝 z] stripMap centre)
    (j : Fibre × Fibre × Fibre) :
    spatialCoefficientFirstJet A.principal A.zeroth (W.background z) 0 0 j =
      ordinaryOffCentreToPreglueReadout G φ axes u A C W shift ξ z
        (ordinaryFiniteFirstJet G φ axes u C (z + (shift, 0)) (ξ z)
          (fderiv ℝ ξ z (0, 1))
          (stripFibreJetField (preglueToOrdinaryOffCentreReadout G φ axes u A C W shift ξ) z j)) +
      preglueAmbientReaderCorrection axes A (P := P) W z j.1 -
      ordinaryOffCentreToPreglueReadout G φ axes u A C W shift ξ z
        (ordinaryOffCentreAmbientReaderCorrection G φ axes u C shift ξ z
          (preglueToOrdinaryOffCentreReadout G φ axes u A C W shift ξ z j.1)) := by
  let τ₀ := W.tube.ambientShift ι 0
  let τ₁ := C.tube.ambientShift ι shift
  let Jt := roundSpatialAmbientStructure D P.complexStructure
  let X := fun q : ℝ × Ambient ↦ spatialAmbientHeightField D axes q.2
  let M := ordinaryOffCentreToPreglueReadout G φ axes u A C W shift ξ
  let N := preglueToOrdinaryOffCentreReadout G φ axes u A C W shift ξ
  let η (q : Point) := j.1 + (q.1 - z.1) • j.2.1 + (q.2 - z.2) • j.2.2
  have hη : ContDiff ℝ ∞ η :=
    (contDiff_const.add ((contDiff_fst.sub contDiff_const).smul contDiff_const)).add
      ((contDiff_snd.sub contDiff_const).smul contDiff_const)
  have hFst : HasFDerivAt (fun q : Point ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    hasFDerivAt_fst
  have hSnd : HasFDerivAt (fun q : Point ↦ q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd
  have hηD : HasFDerivAt η
      (0 + (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight j.2.1 +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight j.2.2) z := by
    simpa only [η, Pi.add_def] using
      (((hasFDerivAt_const j.1 z).add
        ((hFst.sub_const z.1).smul_const j.2.1)).add
          ((hSnd.sub_const z.2).smul_const j.2.2))
  have hηJet : pointJet η z = j := by
    change (η z, fderiv ℝ η z (1, 0), fderiv ℝ η z (0, 1)) = j
    rw [hηD.fderiv]
    change
      (j.1 + (z.1 - z.1) • j.2.1 + (z.2 - z.2) • j.2.2,
        (0 : Fibre) + (1 : ℝ) • j.2.1 + (0 : ℝ) • j.2.2,
        (0 : Fibre) + (0 : ℝ) • j.2.1 + (1 : ℝ) • j.2.2) = j
    simp only [sub_self, zero_smul, one_smul, zero_add, add_zero]
  obtain ⟨hM, hN⟩ := actualOffCentreReadout_contDiffAt G φ axes u A C W shift ξ hz hξ hx
  have hη₂ : ContDiffAt ℝ ∞ (fun q ↦ N q (η q)) z := hN.clm_apply hη.contDiffAt
  have hη₂Jet : pointJet (fun q ↦ N q (η q)) z = stripFibreJetField N z j := by
    rw [pointJet_clm_apply (hN.differentiableAt (by simp))
      (hη.differentiable (by simp) z), hηJet]
  have h0 : (0 : Fibre) ∈ ball (0 : Fibre) W.tube.radius := mem_ball_self W.tube.radius_pos
  have hτ₀ : ContDiffAt ℝ ∞ τ₀ (z, (0 : Fibre)) :=
    W.tube.contDiffAt_ambientShift ι (sphereProductInclusion_contMDiff D) 0 hz h0
  have hτ₁ : ContDiffAt ℝ ∞ τ₁ (z, ξ z) :=
    C.tube.contDiffAt_ambientShift ι (sphereProductInclusion_contMDiff D) shift hz hx
  have hV₀ := preglueAmbientVertical_eq_readout A W hz h0
  have hV₁ := ordinaryAmbientVertical_eq_readout G φ axes u C shift hz hx
  have hinj₀ : Injective (vertical τ₀ z 0) := by
    rw [hV₀]
    exact A.readout_injective _ (W.features_mem (stripParameter z.1, chordParameter z.2))
  have hinj₁ : Injective (vertical τ₁ z (ξ z)) := by
    rw [hV₁]
    have hDomain := mem_coefficientDomain_of_tube G φ axes (core u) C.frame
      C.tube C.compactTube_eq (z + (shift, 0)) (ξ z) hx
    change Injective (fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ axes (core u))
      (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
        (z + (shift, 0)), ξ z)) ∧ _ at hDomain
    exact hDomain.1
  have hPoint := hGerm.self_of_nhds
  have hCompatible := actualOffCentreAmbientVertical_compatibility G φ axes u A C W
    shift ξ hz hx hPoint
  have hrange : LinearMap.range (vertical τ₀ z 0 : Fibre →ₗ[ℝ] Ambient) =
      LinearMap.range (vertical τ₁ z (ξ z) : Fibre →ₗ[ℝ] Ambient) := by
    ext a
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨N z v, (hCompatible v).1⟩
    · rintro ⟨v, rfl⟩
      exact ⟨M z v, (hCompatible v).2⟩
  have hCentre (q : Point) (hq : q ∈ Floer.closedStrip) :
      W.tube.tube (q, 0) = stripMap centre q := by
    simpa [W.centre_map] using (W.tube.stripMap_eq_tube W.tube.zero_mem_region hq).symm
  have hPairZero : ((0 : ℝ), (0 : ℝ)) = (0 : Point) := rfl
  have hmap : (fun q ↦ τ₀ (q, (0 : Fibre))) =ᶠ[𝓝 z] fun q ↦ τ₁ (q, ξ q) := by
    filter_upwards [stripClosed_mem_nhds hz, hGerm] with q hq hqMap
    simp only [τ₀, τ₁, SpatialStripTube.ambientShift, hPairZero, add_zero, hCentre q hq, hqMap]
  have hBall : ∀ᶠ q in 𝓝 z, ξ q ∈ ball (0 : Fibre) C.tube.radius :=
    hξ.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hx)
  have hvar : (fun q ↦ vertical τ₀ q 0 (η q)) =ᶠ[𝓝 z]
      fun q ↦ vertical τ₁ q (ξ q) (N q (η q)) := by
    filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hz, hBall, hGerm]
      with q hq hqBall hqMap
    exact (actualOffCentreAmbientVertical_compatibility G φ axes u A C W
      shift ξ hq hqBall hqMap (η q)).1.symm
  obtain ⟨hJ₀, hX₀⟩ := ordinaryAmbientData_contDiffAt axes (P := P) z.2
    (W.tube.tube (z, 0))
  obtain ⟨hJ₁, hX₁⟩ := ordinaryAmbientData_contDiffAt axes (P := P) z.2
    (C.tube.tube (z + (shift, 0), ξ z))
  have hJ₀' : ContDiffAt ℝ ∞ Jt (z.2, τ₀ (z, 0)) := by
    simpa only [Jt, τ₀, SpatialStripTube.ambientShift, hPairZero, add_zero] using hJ₀
  have hX₀' : ContDiffAt ℝ ∞ X (z.2, τ₀ (z, 0)) := by
    simpa only [X, τ₀, SpatialStripTube.ambientShift, hPairZero, add_zero] using hX₀
  have hD₀ := ((contDiffAt_tubeResidualH (Jt := Jt) (X := X)
    (hτ₀.of_le (by simp)) (hJ₀'.of_le (by simp)) (hX₀'.of_le (by simp)) hinj₀
    ((0 : Fibre), (0 : Fibre))).differentiableAt (by norm_num)).hasFDerivAt
  have hD₁ := ((contDiffAt_tubeResidualH (Jt := Jt) (X := X)
    (hτ₁.of_le (by simp)) (hJ₁.of_le (by simp)) (hX₁.of_le (by simp)) hinj₁
    (fderiv ℝ ξ z (1, 0), fderiv ℝ ξ z (0, 1))).differentiableAt (by norm_num)).hasFDerivAt
  have hZeroJet : pointJet (fun _ : Point ↦ (0 : Fibre)) z = (0, 0, 0) := by
    simp [pointJet]
  have hD₀' : HasFDerivAt (tubeResidualH Jt X τ₀ z)
      (fderiv ℝ (tubeResidualH Jt X τ₀ z) (0, 0, 0))
      (pointJet (fun _ : Point ↦ (0 : Fibre)) z) := by
    rw [hZeroJet]
    exact hD₀
  have h := tubeResidualH_derivative_conjugate_with_residual
    (hτ₀.of_le (by simp)) (hτ₁.of_le (by simp))
    (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : Point ↦ (0 : Fibre)) z)
    (hξ.of_le (by simp)) (hη.contDiffAt.of_le (by simp)) (hη₂.of_le (by simp))
    (hJ₀'.differentiableAt (by simp)) (hX₀'.differentiableAt (by simp))
    hinj₀ hinj₁ hrange hmap hvar hD₀' hD₁
  have hRead (v : Fibre) :
      cobordismFixedBoundary_smoothLeftInverse (vertical τ₀ z 0)
        (vertical τ₁ z (ξ z) v) = M z v := by
    rw [hV₀, hV₁]
    rfl
  rw [hZeroJet, hηJet, hη₂Jet] at h
  simp only [η, sub_self, zero_smul, add_zero] at h
  rw [preglueAmbientFirstJet_eq_finite axes A W hH hExact hz hzS 0 0 0
      (mem_ball_self A.radius_pos),
    ordinaryAmbientFirstJet_eq_finite G φ axes u C hH shift hz
      (ξ z) (fderiv ℝ ξ z (1, 0)) (fderiv ℝ ξ z (0, 1)) hx] at h
  simpa only [preglueAmbientReaderCorrection, ordinaryOffCentreAmbientReaderCorrection,
    hRead, M, N, τ₀, τ₁, Jt, X] using h

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
