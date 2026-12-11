module

public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryResidualCovariance
public import JainFirst.Pairwise.NativeContinuationPreglueReadoutResidualBound
import all JainFirst.Analysis.RegionalReadoutJets
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain

/-!
# The two actual reader corrections are controlled by the physical residual

UNCOMPILED RESEARCH SOURCE. Compact constants are chosen before every
preglue member, source shift and recovered coordinate. The estimation
radius is inside the unchanged original ordinary tube; no witness is
reselected. The actual nonzero continuation residual is retained.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingSlicedInverse
open JainFirst.Unconditional.ContinuationPreglueResidual
open JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy
open JainFirst.Unconditional.StageGluing.BaseCorrection.Onto
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "σ" => sphereProductForm D
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ι" => sphereProductInclusion D
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u

variable {P : Floer.StripData
    (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
    (sphereProductForm (Dart E))} {δ : ℝ}

omit [DecidableEq E] in
/-- At zero displacement the full ambient residual lies in the actual
vertical tangent image. This is a consequence of the original geometric
Hamiltonian equation's formula, without assuming its value is zero. -/
private theorem heightTubeAmbientResidual_zero_eq_vertical
    {P : Floer.StripData
      (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
      (sphereProductForm (Dart E))}
    (hH : P.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube Iₛ (M := Pt) δ planes)
    {z : Point} (hz : z ∈ openStrip) :
    tubeAmbientResidualH (roundSpatialAmbientStructure D P.complexStructure)
        (fun q : ℝ × Ambient ↦ spatialAmbientHeightField D axes q.2)
        (S.ambientShift ι 0) z (0, 0, 0) =
      vertical (S.ambientShift ι 0) z 0 (S.pairZerothResidualInFrame P z 0) := by
  have h0 : (0 : Fibre) ∈ ball 0 S.radius := mem_ball_self S.radius_pos
  let y := S.tube (z, 0)
  let B : Fibre ≃L[ℝ] Fibre := S.tube_frame z 0 h0
  let L : Fibre →L[ℝ] Ambient := mfderiv Iₛ 𝓘(ℝ, Ambient) ι y
  let a : Fibre := mfderiv 𝓘(ℝ, Point) Iₛ (fun q : Point ↦ S.tube (q, 0)) z (1, 0)
  let b : Fibre := mfderiv 𝓘(ℝ, Point) Iₛ (fun q : Point ↦ S.tube (q, 0)) z (0, 1)
  let H₀ : Fibre := chordVectorField P z.2 y
  let J : Fibre →L[ℝ] Fibre := P.complexStructure.tangentEndomorphism (z.2, y)
  have hX : spatialAmbientHeightField D axes (ι y) = L H₀ := by
    rw [spatialAmbientHeightField_eq]
    exact congrArg L ((congrFun (congrFun
      (mixedStageCompatibleCore_chordVectorField axes hH) z.2) y).symm)
  have hJ (v : Fibre) :
      roundSpatialAmbientStructure D P.complexStructure (z.2, ι y) (L v) = L (J v) :=
    roundSpatialAmbientStructure_apply_inclusion D P.complexStructure z.2 y v
  unfold tubeAmbientResidualH
  simp only [map_zero, add_zero]
  rw [S.horizontal_ambientShift ι (sphereProductInclusion_contMDiff D) 0 hz h0,
    S.horizontal_ambientShift ι (sphereProductInclusion_contMDiff D) 0 hz h0,
    S.vertical_ambientShift ι (sphereProductInclusion_contMDiff D) 0 hz h0]
  have hz0 : z + ((0, 0) : Point) = z := add_zero z
  simp only [SpatialStripTube.ambientShift, SpatialStripTube.pairZerothResidualInFrame,
    hz0, dite_eq_left h0]
  rw [hz0]
  change L a + roundSpatialAmbientStructure D P.complexStructure (z.2, ι y)
    (L b - spatialAmbientHeightField D axes (ι y)) =
      L (B.symm (B (a + J (b - H₀))))
  rw [ContinuousLinearEquiv.symm_apply_apply, hX, ← map_sub L b H₀, hJ,
    ← map_add L a (J (b - H₀))]

section Ordinary

variable {stage : Finset E} {i o : mixedStageChord G P stage}
  (u : Floer.Strip P i o)

/-- The common-metric auxiliary ambient reader. Its action on physical
tangents is the original native frame. Its ambient extension need not
equal the differently metrized original spatial reader. -/
def ordinaryCommonMetricReader (q : Features × Fibre) : Ambient →L[ℝ] Fibre :=
  cobordismFixedBoundary_smoothLeftInverse
    (fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ axes (core u)) q)

/-- Compactness of the original feature carrier gives a bound for the
fibre derivative of the auxiliary common-metric reader. All constants
precede every source point and hence every source translation. -/
theorem exists_uniform_originalOrdinary_commonReader_fibre_deriv_bound
    (C : CompletedPhysicalSection G φ axes u δ) :
    ∃ r > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ z : Point, ∀ x : Fibre, ‖x‖ ≤ r →
      ‖fderiv ℝ (fun v : Fibre ↦ ordinaryCommonMetricReader G φ axes u
        (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame z, v)) x‖ ≤ B := by
  let χ := mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
  let L := range (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame)
  have hL : IsCompact L :=
    isCompact_range (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame).continuous
  obtain ⟨U, ρ, hU, hρ, hLU, hProduct⟩ :=
    exists_mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes (core u) C.frame
  let Ω := mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes (core u)
  have hΩ : IsOpen Ω := isOpen_mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes (core u)
  have hVOn : ContDiffOn ℝ ∞
      (fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ axes (core u))) Ω :=
    (contDiff_mixedStageCompatibleCoreSpatialVertical G φ axes (core u)).contDiffOn
  have hVRange : MapsTo
      (fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ axes (core u))) Ω
      {L : Fibre →L[ℝ] Ambient | Injective L} := by
    intro q hq
    change Injective
        (fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ axes (core u)) q) ∧
      mixedStageCompatibleCoreSpatialAmbient G φ axes (core u) q ∈ sphereProductAmbientOpen D at hq
    exact hq.1
  have hReader : ContDiffOn ℝ ∞ (ordinaryCommonMetricReader G φ axes u) Ω :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp hVOn hVRange
  let r := min (C.tube.radius / 2) (ρ / 2)
  have hr : 0 < r := lt_min (half_pos C.tube.radius_pos) (half_pos hρ)
  have hrρ : r < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
  let K₀ : Set (Features × Fibre) := L ×ˢ closedBall 0 r
  have hK : IsCompact K₀ := hL.prod (isCompact_closedBall 0 r)
  have hKΩ : K₀ ⊆ Ω := by
    rintro ⟨f, x⟩ ⟨hf, hx⟩
    apply hProduct
    refine ⟨hLU hf, ?_⟩
    exact mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hx).trans_lt hrρ)
  obtain ⟨BD, hBD⟩ := hK.exists_bound_of_continuousOn
    ((hReader.continuousOn_fderiv_of_isOpen hΩ (by simp)).mono hKΩ)
  refine ⟨r, hr, max 0 BD, le_max_left _ _, fun z x hx ↦ ?_⟩
  have hpK : (χ z, x) ∈ K₀ :=
    ⟨mem_range_self (stripParameter z.1, chordParameter z.2), mem_closedBall_zero_iff.mpr hx⟩
  have hpΩ := hKΩ hpK
  have hAt := (hReader.contDiffAt (hΩ.mem_nhds hpΩ)).differentiableAt (by simp)
  have hArg : HasFDerivAt (fun v : Fibre ↦ (χ z, v))
      (ContinuousLinearMap.inr ℝ Features Fibre) x :=
    (hasFDerivAt_const (χ z) x).prodMk (hasFDerivAt_id x)
  have hDeriv := (hAt.hasFDerivAt.comp x hArg).fderiv
  apply ContinuousLinearMap.opNorm_le_bound _ (le_max_left _ _)
  intro v
  change ‖(fderiv ℝ (ordinaryCommonMetricReader G φ axes u ∘ Prod.mk (χ z)) x) v‖ ≤
    max 0 BD * ‖v‖
  rw [hDeriv]
  change ‖fderiv ℝ (ordinaryCommonMetricReader G φ axes u) (χ z, x) (0, v)‖ ≤
    max 0 BD * ‖v‖
  have hb := ((fderiv ℝ (ordinaryCommonMetricReader G φ axes u) (χ z, x)).le_opNorm (0, v)).trans
    (mul_le_mul_of_nonneg_right ((hBD _ hpK).trans (le_max_right (0 : ℝ) BD)) (norm_nonneg (0, v)))
  simpa only [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg v)] using hb

end Ordinary

section Preglue

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

local instance actualReaderBoundProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

variable {K : ContinuationData
    (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
    (sphereProductForm (Dart E))}
  {lower upper : ChordInterval → Set (Dart E → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval →
    BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {input output : C(ChordInterval, Dart E → UnitSphere)}
  (A : FixedCoefficients (cobordismFixedBoundary_sphereProductInclusion (Dart E)) F)
  {centre : C(ChordInterval × ChordInterval, Dart E → UnitSphere)}
  (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)

omit [DecidableEq E] in
/-- The ambient term in the actual covariance formula is the literal
continuation residual at the same preglue. Exact plateau data and the
original height Hamiltonian identity are used only for this identification. -/
theorem preglueAmbientResidual_eq_native
    (hH : P.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    {S : Set ℝ} (hExact : K.ExactOnStripData P S)
    {z : Point} (hz : z ∈ openStrip) (hzS : z.1 ∈ S) :
    tubeAmbientResidualH (roundSpatialAmbientStructure D P.complexStructure)
        (fun q : ℝ × Ambient ↦ spatialAmbientHeightField D axes q.2)
        (W.tube.ambientShift ι 0) z (0, 0, 0) =
      (show Ambient from mfderiv Iₛ 𝓘(ℝ, Ambient) incl (stripMap centre z)
        (continuationNativeResidual K centre z)) := by
  rw [heightTubeAmbientResidual_zero_eq_vertical axes hH W.tube hz,
    preglueAmbientVertical_eq_readout A W hz (mem_ball_self W.tube.radius_pos)]
  have hZ := (continuation_coefficients_eq_pair_of_exact W.tube hExact hzS).2
  rw [← hZ, ← W.zeroth_native z hz 0 (mem_ball_self A.radius_pos)]
  exact preglue_zeroth_vertical_eq_ambientResidual A W hz

omit [DecidableEq E] in
/-- The preglue correction in the covariance identity is exactly the
already retained physical reader-residual coefficient. -/
theorem preglueAmbientReaderCorrection_eq_physical
    (hH : P.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    {S : Set ℝ} (hExact : K.ExactOnStripData P S)
    {z : Point} (hz : z ∈ openStrip) (hzS : z.1 ∈ S) :
    preglueAmbientReaderCorrection axes A (P := P) W z =
      preglueReaderResidualCoefficient A W z := by
  have hEq : (fun v : Fibre ↦ cobordismFixedBoundary_smoothLeftInverse
      (vertical (W.tube.ambientShift ι 0) z v)) =ᶠ[𝓝 (0 : Fibre)]
      fun v ↦ preglueOutputReader A (stripMap W.features z, v) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self W.tube.radius_pos)] with v hv
    rw [preglueAmbientVertical_eq_readout A W hz hv]
    rfl
  unfold preglueAmbientReaderCorrection tubeReaderResidualCoefficient
  rw [hEq.fderiv_eq, preglueAmbientResidual_eq_native axes A W hH hExact hz hzS]
  rfl

end Preglue

section Comparison

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

local instance covarianceReaderBoundProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

variable {stage : Finset E} {i o : mixedStageChord G P stage}
  (u : Floer.Strip P i o)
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

include W in
/-- The ordinary ambient residual at the recovered full jet equals the
same physical continuation residual. The equality uses the full source
germ, and does not constrain neighbouring points to the splice window. -/
theorem actualOffCentreAmbientResidual_eq_native
    (hH : P.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    {S : Set ℝ} (hExact : K.ExactOnStripData P S)
    (shift : ℝ) (ξ : Point → Fibre) {z : Point} (hz : z ∈ openStrip) (hzS : z.1 ∈ S)
    (hξ : ContDiffAt ℝ ∞ ξ z) (hx : ξ z ∈ ball (0 : Fibre) C.tube.radius)
    (hGerm : (fun q ↦ C.tube.tube (q + (shift, 0), ξ q)) =ᶠ[𝓝 z] stripMap centre) :
    tubeAmbientResidualH (roundSpatialAmbientStructure D P.complexStructure)
        (fun q : ℝ × Ambient ↦ spatialAmbientHeightField D axes q.2)
        (C.tube.ambientShift ι shift) z (pointJet ξ z) =
      (show Ambient from mfderiv Iₛ 𝓘(ℝ, Ambient) incl (stripMap centre z)
        (continuationNativeResidual K centre z)) := by
  let τ₀ := W.tube.ambientShift ι 0
  let τ₁ := C.tube.ambientShift ι shift
  let Jt := roundSpatialAmbientStructure D P.complexStructure
  let X := fun q : ℝ × Ambient ↦ spatialAmbientHeightField D axes q.2
  have hτ₀ := (W.tube.contDiffAt_ambientShift ι (sphereProductInclusion_contMDiff D)
    0 hz (mem_ball_self W.tube.radius_pos)).differentiableAt (by simp)
  have hτ₁ := (C.tube.contDiffAt_ambientShift ι (sphereProductInclusion_contMDiff D)
    shift hz hx).differentiableAt (by simp)
  have hCentre (q : Point) (hq : q ∈ Floer.closedStrip) :
      W.tube.tube (q, 0) = stripMap centre q := by
    simpa [W.centre_map] using (W.tube.stripMap_eq_tube W.tube.zero_mem_region hq).symm
  have hmap : (fun q ↦ τ₁ (q, ξ q)) =ᶠ[𝓝 z] fun q ↦ τ₀ (q, (0 : Fibre)) := by
    filter_upwards [stripClosed_mem_nhds hz, hGerm] with q hq hqMap
    have hq0 : q + ((0, 0) : Point) = q := add_zero q
    simp only [τ₀, τ₁, SpatialStripTube.ambientShift, hq0, hCentre q hq, hqMap]
  have hD₀ (v : Point) : fderiv ℝ (fun q ↦ τ₀ (q, (0 : Fibre))) z v =
      horizontal τ₀ z 0 v := by
    simpa only [fderiv_const_apply, zero_apply, map_zero, add_zero] using
      fderiv_tube_section_apply (y := fun _ : Point ↦ (0 : Fibre)) hτ₀
        (differentiableAt_const (0 : Fibre)) v
  have hD₁ (v : Point) : fderiv ℝ (fun q ↦ τ₁ (q, ξ q)) z v =
      horizontal τ₁ z (ξ z) v + vertical τ₁ z (ξ z) (fderiv ℝ ξ z v) :=
    fderiv_tube_section_apply hτ₁ (hξ.differentiableAt (by simp)) v
  have hValue : τ₁ (z, ξ z) = τ₀ (z, (0 : Fibre)) := hmap.self_of_nhds
  have hResidual : tubeAmbientResidualH Jt X τ₁ z (pointJet ξ z) =
      tubeAmbientResidualH Jt X τ₀ z (0, 0, 0) := by
    simp only [tubeAmbientResidualH, pointJet, map_zero, add_zero]
    rw [← hD₁ (1, 0), ← hD₁ (0, 1), ← hD₀ (1, 0), ← hD₀ (0, 1),
      hmap.fderiv_eq, hValue]
  exact hResidual.trans (preglueAmbientResidual_eq_native axes A W hH hExact hz hzS)

/-- The combined correction is bounded by the original physical residual.
The only frame factors in the bound are the two already constructed
actual finite fields. There is no assumed neck-uniform estimate here. -/
theorem exists_uniform_actualOffCentre_readerCorrection_bound
    (hH : P.hamiltonian = (mixedStageRoundData axes).hamiltonian) :
    ∃ r > (0 : ℝ), ∃ B > (0 : ℝ),
      ∀ (centre : C(Square, Pt))
        (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
        (shift : ℝ) (ξ : Point → Fibre) (z : Point),
        z ∈ openStrip → ContDiffAt ℝ ∞ ξ z →
        ξ z ∈ ball (0 : Fibre) C.tube.radius → ‖ξ z‖ ≤ r →
        ∀ (S : Set ℝ), K.ExactOnStripData P S → z.1 ∈ S →
        ((fun q ↦ C.tube.tube (q + (shift, 0), ξ q)) =ᶠ[𝓝 z] stripMap centre) →
        ∀ j : Fibre × Fibre × Fibre,
          let M := ordinaryOffCentreToPreglueReadout G φ axes u A C W shift ξ
          let N := preglueToOrdinaryOffCentreReadout G φ axes u A C W shift ξ
          ‖preglueAmbientReaderCorrection axes A (P := P) W z j.1 -
              M z (ordinaryOffCentreAmbientReaderCorrection G φ axes u C shift ξ z
                (N z j.1))‖ ≤
            B * (1 + ‖M z‖ * ‖N z‖) *
              ‖(show Ambient from mfderiv Iₛ 𝓘(ℝ, Ambient) incl (stripMap centre z)
                (continuationNativeResidual K centre z))‖ * ‖j‖ := by
  obtain ⟨r, hr, B₁, hB₁, hBound₁⟩ :=
    exists_uniform_originalOrdinary_commonReader_fibre_deriv_bound G φ axes u C
  obtain ⟨B₀, hB₀, hBound₀⟩ := exists_uniform_preglueReaderResidualCoefficient_bound
    (K := K) (δ := δ) (lower := lower) (upper := upper)
    (lowerBrane := lowerBrane) (upperBrane := upperBrane) (input := input) (output := output) A
  let B := max B₀ B₁ + 1
  have hB : 0 < B := by
    have := hB₀.trans (le_max_left B₀ B₁)
    dsimp [B]
    linarith
  have hB₀B : B₀ ≤ B := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hB₁B : B₁ ≤ B := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨r, hr, B, hB, fun centre W shift ξ z hz hξ hx hsmall S hExact hzS hGerm j ↦ ?_⟩
  let M := ordinaryOffCentreToPreglueReadout G φ axes u A C W shift ξ
  let N := preglueToOrdinaryOffCentreReadout G φ axes u A C W shift ξ
  let E₀ := preglueAmbientReaderCorrection axes A (P := P) W z
  let E₁ := ordinaryOffCentreAmbientReaderCorrection G φ axes u C shift ξ z
  let rphys : Ambient := mfderiv Iₛ 𝓘(ℝ, Ambient) incl (stripMap centre z)
    (continuationNativeResidual K centre z)
  have hE₀ : ‖E₀‖ ≤ B₀ * ‖rphys‖ := by
    rw [show E₀ = preglueReaderResidualCoefficient A W z from
      preglueAmbientReaderCorrection_eq_physical axes A W hH hExact hz hzS]
    exact hBound₀ centre W z
  have hEq : (fun v : Fibre ↦ cobordismFixedBoundary_smoothLeftInverse
      (vertical (C.tube.ambientShift ι shift) z v)) =ᶠ[𝓝 (ξ z)]
      fun v ↦ ordinaryCommonMetricReader G φ axes u
        (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame (z + (shift, 0)), v) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with v hv
    rw [ordinaryAmbientVertical_eq_readout G φ axes u C shift hz hv]
    rfl
  let D₁ := fderiv ℝ (fun v : Fibre ↦ ordinaryCommonMetricReader G φ axes u
    (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame (z + (shift, 0)), v)) (ξ z)
  have hD₁ : ‖D₁‖ ≤ B₁ := hBound₁ (z + (shift, 0)) (ξ z) hsmall
  have hE₁eq : E₁ = D₁.flip rphys := by
    unfold E₁ ordinaryOffCentreAmbientReaderCorrection tubeReaderResidualCoefficient
    rw [show (pointJet ξ z).1 = ξ z from rfl]
    rw [hEq.fderiv_eq, actualOffCentreAmbientResidual_eq_native G φ axes u A C W
      hH hExact shift ξ hz hzS hξ hx hGerm]
  have hE₁ : ‖E₁‖ ≤ B₁ * ‖rphys‖ := by
    rw [hE₁eq]
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hB₁ (norm_nonneg rphys))
    intro v
    change ‖D₁ v rphys‖ ≤ (B₁ * ‖rphys‖) * ‖v‖
    calc
      _ ≤ ‖D₁ v‖ * ‖rphys‖ := (D₁ v).le_opNorm rphys
      _ ≤ (B₁ * ‖v‖) * ‖rphys‖ := mul_le_mul_of_nonneg_right
        ((D₁.le_opNorm v).trans (mul_le_mul_of_nonneg_right hD₁ (norm_nonneg v)))
        (norm_nonneg rphys)
      _ = _ := by ring
  have hLeft : ‖E₀ j.1‖ ≤ (B₀ * ‖rphys‖) * ‖j.1‖ :=
    (E₀.le_opNorm j.1).trans (mul_le_mul_of_nonneg_right hE₀ (norm_nonneg j.1))
  have hInner : ‖E₁ (N z j.1)‖ ≤ (B₁ * ‖rphys‖) * (‖N z‖ * ‖j.1‖) :=
    (E₁.le_opNorm (N z j.1)).trans
      ((mul_le_mul_of_nonneg_right hE₁ (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left ((N z).le_opNorm j.1)
          (mul_nonneg hB₁ (norm_nonneg rphys))))
  have hRight : ‖M z (E₁ (N z j.1))‖ ≤
      ‖M z‖ * ((B₁ * ‖rphys‖) * (‖N z‖ * ‖j.1‖)) :=
    ((M z).le_opNorm _).trans (mul_le_mul_of_nonneg_left hInner (norm_nonneg _))
  calc
    _ ≤ ‖E₀ j.1‖ + ‖M z (E₁ (N z j.1))‖ := norm_sub_le _ _
    _ ≤ (B₀ * ‖rphys‖) * ‖j.1‖ +
        ‖M z‖ * ((B₁ * ‖rphys‖) * (‖N z‖ * ‖j.1‖)) := add_le_add hLeft hRight
    _ = (B₀ + ‖M z‖ * ‖N z‖ * B₁) * ‖rphys‖ * ‖j.1‖ := by ring
    _ ≤ (B + ‖M z‖ * ‖N z‖ * B) * ‖rphys‖ * ‖j.1‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (add_le_add hB₀B (mul_le_mul_of_nonneg_left hB₁B
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)))) (norm_nonneg rphys)) (norm_nonneg _)
    _ = B * (1 + ‖M z‖ * ‖N z‖) * ‖rphys‖ * ‖j.1‖ := by ring
    _ ≤ B * (1 + ‖M z‖ * ‖N z‖) * ‖rphys‖ * ‖j‖ :=
      mul_le_mul_of_nonneg_left (norm_fst_le j) (by positivity)

end Comparison

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
