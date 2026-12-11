module

public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryReadoutUniform
public import JainFirst.Analysis.RegionalFiberDifferenceFirstJet
public import JainFirst.Unconditional.ContinuationPreglueResidual.Norm
public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.Coefficients
import all JainFirst.Analysis.RegionalReadoutJets
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import all JainFirst.Floer.StripDomain
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Regional first jets of the actual off-centre ordinary readout fields

UNCOMPILED SOURCE CANDIDATE. Outside production and contribution manifests.

The fixed preglue data and the original ordinary chart determine two
finite Gram expressions. Their change from the centre expressions has
the full first-jet size of the actual displacement. No physical equality
or equation is used for this analytic estimate.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.StageRegularity
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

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
local notation "Features" => RoundGraphSpatialFeature E
local notation "σ" => sphereProductForm D
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u

local instance offCentreReadoutJetProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

variable {P : StripData (sphereProductForm (Dart E))} {stage : Finset E}
  {i o : mixedStageChord G P stage} (u : Strip P i o) {δ : ℝ}
  {K : ContinuationData (sphereProductForm (Dart E))}
  {lower upper : ChordInterval → Set (Dart E → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval →
    BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {input output : C(ChordInterval, Dart E → UnitSphere)}

/-- The original ordinary vertical derivative at the displayed actual
off-centre coordinate, read in the literal preglue centre frame. -/
def _root_.JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinaryOffCentreToPreglueReadout
    (A : FixedCoefficients incl F) (C : CompletedPhysicalSection G φ axes u δ)
    {centre : C(Square, Pt)}
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    (shift : ℝ) (ξ : Point → Fibre) (z : Point) : Fibre →L[ℝ] Fibre := by
  exact (cobordismFixedBoundary_smoothLeftInverse
    (fiberDerivative A.readout (stripMap W.features z, 0))).comp
      (fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ axes (core u))
        (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
          (z + (shift, 0)), ξ z))

/-- The reverse finite field uses the original ordinary Gram reader
at the same off-centre point. -/
def _root_.JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.preglueToOrdinaryOffCentreReadout
    (A : FixedCoefficients incl F) (C : CompletedPhysicalSection G φ axes u δ)
    {centre : C(Square, Pt)}
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    (shift : ℝ) (ξ : Point → Fibre) (z : Point) : Fibre →L[ℝ] Fibre := by
  exact (mixedStageCompatibleCoreSpatialRead G φ axes (core u)
    (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
      (z + (shift, 0)), ξ z)).comp
        (fiberDerivative A.readout (stripMap W.features z, 0))

/-- One auxiliary compact estimation radius and one constant precede
every actual preglue member, source shift and local displacement field.
Both full first-jet differences and absolute first jets are derived
from the original fixed coefficient data and the original ordinary
bounded background. The original tube radius is unchanged. -/
theorem exists_regional_preglue_ordinary_offCentre_readout_bounds
    (A : FixedCoefficients incl F) (C : CompletedPhysicalSection G φ axes u δ) :
    ∃ r > (0 : ℝ), ∃ B > (0 : ℝ),
      ∀ (centre : C(Square, Pt))
        (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
        (shift : ℝ) (ξ : Point → Fibre) (z : Point),
        z ∈ Floer.openStrip → ContDiffAt ℝ ∞ ξ z → ‖ξ z‖ ≤ r →
        let M := ordinaryOffCentreToPreglueReadout G φ axes u A C W shift ξ
        let N := preglueToOrdinaryOffCentreReadout G φ axes u A C W shift ξ
        let M₀ := ordinaryToPreglueReadout G φ axes u A C W shift
        let N₀ := preglueToOrdinaryReadout G φ axes u A C W shift
        ContDiffAt ℝ ∞ M z ∧ ContDiffAt ℝ ∞ N z ∧
          (‖M z‖ + ‖fderiv ℝ M z‖ ≤ B * (1 + (‖ξ z‖ + ‖fderiv ℝ ξ z‖))) ∧
          (‖N z‖ + ‖fderiv ℝ N z‖ ≤ B * (1 + (‖ξ z‖ + ‖fderiv ℝ ξ z‖))) ∧
          (‖M z - M₀ z‖ + ‖fderiv ℝ M z - fderiv ℝ M₀ z‖ ≤
            B * (‖ξ z‖ + ‖fderiv ℝ ξ z‖)) ∧
          (‖N z - N₀ z‖ + ‖fderiv ℝ N z - fderiv ℝ N₀ z‖ ≤
            B * (‖ξ z‖ + ‖fderiv ℝ ξ z‖)) := by
  let χ := mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
  let L := range (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame)
  have hL : IsCompact L :=
    isCompact_range (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame).continuous
  obtain ⟨U, ρ, hU, hρ, hLU, hProduct⟩ :=
    exists_mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes (core u) C.frame
  let V₀ (f : F) := fiberDerivative A.readout (f, (0 : Fibre))
  have hV₀ : ContDiff ℝ ∞ V₀ :=
    (RegionalReadoutJets.contDiff_readout_fiberDerivative A.readout_smooth).comp
      (contDiff_id.prodMk contDiff_const)
  let U₀ : Set F := {f | Injective (V₀ f)}
  have hU₀ : IsOpen U₀ :=
    (ContinuousLinearMap.isOpen_injective (𝕜 := ℝ) (E := Fibre) (F := Ambient)).preimage
      hV₀.continuous
  have hReader₀ : ContDiffOn ℝ ∞
      (fun f ↦ cobordismFixedBoundary_smoothLeftInverse (V₀ f)) U₀ :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp hV₀.contDiffOn (fun _ hf ↦ hf)
  let Ω : Set ((F × Features) × Fibre) := (U₀ ×ˢ U) ×ˢ ball 0 ρ
  let Φ₀ (p : (F × Features) × Fibre) : Fibre →L[ℝ] Fibre :=
    (cobordismFixedBoundary_smoothLeftInverse (V₀ p.1.1)).comp
      (fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ axes (core u)) (p.1.2, p.2))
  let Φ₁ (p : (F × Features) × Fibre) : Fibre →L[ℝ] Fibre :=
    (mixedStageCompatibleCoreSpatialRead G φ axes (core u) (p.1.2, p.2)).comp (V₀ p.1.1)
  have hPreInner : ContDiff ℝ ∞ (Prod.fst : F × Features → F) := contDiff_fst
  have hOrdInner : ContDiff ℝ ∞ (Prod.snd : F × Features → Features) := contDiff_snd
  have hPre : ContDiff ℝ ∞ (fun p : (F × Features) × Fibre ↦ p.1.1) :=
    hPreInner.comp contDiff_fst
  have hOrd : ContDiff ℝ ∞ (fun p : (F × Features) × Fibre ↦ (p.1.2, p.2)) :=
    (hOrdInner.comp contDiff_fst).prodMk contDiff_snd
  have hPreOn : ContDiffOn ℝ ∞
      (fun p : (F × Features) × Fibre ↦ p.1.1) Ω := hPre.contDiffOn
  have hOrdOn : ContDiffOn ℝ ∞
      (fun p : (F × Features) × Fibre ↦ (p.1.2, p.2)) Ω := hOrd.contDiffOn
  have hPreRange : MapsTo
      (fun p : (F × Features) × Fibre ↦ p.1.1) Ω U₀ := by
    intro p hp
    exact hp.1.1
  have hOrdRange : MapsTo
      (fun p : (F × Features) × Fibre ↦ (p.1.2, p.2)) Ω
      (mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes (core u)) := by
    intro p hp
    exact hProduct ⟨hp.1.2, hp.2⟩
  have hΦ₀ : ContDiffOn ℝ ∞ Φ₀ Ω :=
    (hReader₀.comp hPreOn hPreRange).clm_comp
      (((contDiff_mixedStageCompatibleCoreSpatialVertical G φ axes (core u)).comp hOrd).contDiffOn)
  have hΦ₁ : ContDiffOn ℝ ∞ Φ₁ Ω :=
    ((contDiffOn_mixedStageCompatibleCoreSpatialRead G φ axes (core u)).comp
      hOrdOn hOrdRange).clm_comp ((hV₀.comp hPre).contDiffOn)
  have hCompact : IsCompact (A.featureSet ×ˢ L) := A.featureSet_compact.prod hL
  have hDomain : A.featureSet ×ˢ L ⊆ U₀ ×ˢ U :=
    fun _ hp ↦ ⟨A.readout_injective _ hp.1, hLU hp.2⟩
  let Dbound := max A.jetBound (2 * ‖C.background‖)
  have hDbound : 0 ≤ Dbound :=
    (show 0 ≤ 2 * ‖C.background‖ by positivity).trans (le_max_right _ _)
  obtain ⟨B₀, hB₀, hBound₀⟩ := exists_regional_fiberDifference_firstJet_bound
    Φ₀ (U₀ ×ˢ U) (hU₀.prod hU) hρ hΦ₀ (A.featureSet ×ˢ L) hCompact hDomain
    (r := ρ / 2) (A := Dbound) (half_pos hρ).le (half_lt_self hρ) hDbound
  obtain ⟨B₁, hB₁, hBound₁⟩ := exists_regional_fiberDifference_firstJet_bound
    Φ₁ (U₀ ×ˢ U) (hU₀.prod hU) hρ hΦ₁ (A.featureSet ×ˢ L) hCompact hDomain
    (r := ρ / 2) (A := Dbound) (half_pos hρ).le (half_lt_self hρ) hDbound
  obtain ⟨Bcentre, hBcentre, hCentre⟩ :=
    exists_uniform_preglue_ordinary_readout_bounds G φ axes u A C
  let B := max (2 * Bcentre) (max B₀ B₁) + 1
  have hB : 0 < B := by
    have hNonneg : 0 ≤ max (2 * Bcentre) (max B₀ B₁) :=
      (mul_nonneg (by norm_num) hBcentre).trans (le_max_left _ _)
    dsimp [B]
    linarith
  have hB₀B : B₀ ≤ B :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_add_of_nonneg_right zero_le_one)
  have hB₁B : B₁ ≤ B :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_add_of_nonneg_right zero_le_one)
  have hCentreB : 2 * Bcentre ≤ B :=
    (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨ρ / 2, half_pos hρ, B, hB, fun centre W shift ξ z hz hξ hsmall ↦ ?_⟩
  let a (q : Point) := (stripMap W.features q, χ (q + (shift, 0)))
  let M := ordinaryOffCentreToPreglueReadout G φ axes u A C W shift ξ
  let N := preglueToOrdinaryOffCentreReadout G φ axes u A C W shift ξ
  let M₀ := ordinaryToPreglueReadout G φ axes u A C W shift
  let N₀ := preglueToOrdinaryReadout G φ axes u A C W shift
  have hzC : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
  have hShift (q : Point) (hq : q ∈ Floer.closedStrip) : q + (shift, 0) ∈ Floer.closedStrip := by
    change (q + (shift, 0)).2 ∈ Icc (0 : ℝ) 1
    change q.2 ∈ Icc (0 : ℝ) 1 at hq
    simpa only [Prod.snd_add, add_zero] using hq
  have hzShift : z + (shift, 0) ∈ Floer.openStrip := by
    change (z + (shift, 0)).2 ∈ Ioo (0 : ℝ) 1
    change z.2 ∈ Ioo (0 : ℝ) 1 at hz
    simpa only [Prod.snd_add, add_zero] using hz
  have hχShift : ContDiffOn ℝ ∞ (fun q ↦ χ (q + (shift, 0))) Floer.closedStrip :=
    (contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame).comp
      (contDiff_id.add contDiff_const).contDiffOn hShift
  have ha : ContDiffAt ℝ ∞ a z :=
    (W.features_smooth.prodMk hχShift).contDiffAt (stripClosed_mem_nhds hz)
  have haK : a z ∈ A.featureSet ×ˢ L :=
    ⟨W.features_mem (stripParameter z.1, chordParameter z.2),
      mem_range_self (stripParameter (z + (shift, 0)).1, chordParameter (z + (shift, 0)).2)⟩
  have hPreD : ‖fderiv ℝ (stripMap W.features) z‖ ≤ A.jetBound := by
    rw [← fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)]
    exact W.features_deriv_le hzC
  have hOrdD : ‖fderiv ℝ (fun q ↦ χ (q + (shift, 0))) z‖ ≤ 2 * ‖C.background‖ := by
    rw [fderiv_comp_add_right, ← fderivWithin_of_mem_nhds (stripClosed_mem_nhds hzShift)]
    exact norm_fderivWithin_mixedStageCompatibleCoreSpatialFeatureMap_le G axes (core u)
      C.frame C.background C.background_eq (Ioo_subset_Icc_self hzShift)
  have hDa : ‖fderiv ℝ a z‖ ≤ Dbound := by
    have hD := ((W.features_smooth.contDiffAt (stripClosed_mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt.prodMk
        ((hχShift.contDiffAt (stripClosed_mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    rw [hD.fderiv, ContinuousLinearMap.opNorm_prod]
    exact max_le_max hPreD hOrdD
  have hp : (a z, ξ z) ∈ Ω :=
    ⟨hDomain haK, mem_ball_zero_iff.mpr (hsmall.trans_lt (half_lt_self hρ))⟩
  have hM : ContDiffAt ℝ ∞ M z := by
    have hΦ₀At : ContDiffAt ℝ ∞ Φ₀ (a z, ξ z) :=
      hΦ₀.contDiffAt (((hU₀.prod hU).prod isOpen_ball).mem_nhds hp)
    change ContDiffAt ℝ ∞ (fun q ↦ Φ₀ (a q, ξ q)) z
    exact hΦ₀At.comp z (ha.prodMk hξ)
  have hN : ContDiffAt ℝ ∞ N z := by
    have hΦ₁At : ContDiffAt ℝ ∞ Φ₁ (a z, ξ z) :=
      hΦ₁.contDiffAt (((hU₀.prod hU).prod isOpen_ball).mem_nhds hp)
    change ContDiffAt ℝ ∞ (fun q ↦ Φ₁ (a q, ξ q)) z
    exact hΦ₁At.comp z (ha.prodMk hξ)
  obtain ⟨hM₀On, hN₀On, hCentreSize⟩ := hCentre centre W shift
  have hM₀ : ContDiffAt ℝ ∞ M₀ z := hM₀On.contDiffAt (stripClosed_mem_nhds hz)
  have hN₀ : ContDiffAt ℝ ∞ N₀ z := hN₀On.contDiffAt (stripClosed_mem_nhds hz)
  have hDiff₀ := hBound₀ a ξ z (ha.differentiableAt (by simp))
    (hξ.differentiableAt (by simp)) haK hsmall hDa
  have hDiff₁ := hBound₁ a ξ z (ha.differentiableAt (by simp))
    (hξ.differentiableAt (by simp)) haK hsmall hDa
  change ‖M z - M₀ z‖ + ‖fderiv ℝ (fun q ↦ M q - M₀ q) z‖ ≤ _ at hDiff₀
  change ‖N z - N₀ z‖ + ‖fderiv ℝ (fun q ↦ N q - N₀ q) z‖ ≤ _ at hDiff₁
  rw [fderiv_fun_sub (hM.differentiableAt (by simp))
    (hM₀.differentiableAt (by simp))] at hDiff₀
  rw [fderiv_fun_sub (hN.differentiableAt (by simp))
    (hN₀.differentiableAt (by simp))] at hDiff₁
  have hDelta₀ := hDiff₀.trans (mul_le_mul_of_nonneg_right hB₀B
    (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hDelta₁ := hDiff₁.trans (mul_le_mul_of_nonneg_right hB₁B
    (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  obtain ⟨hM₀Size, hDM₀Size, hN₀Size, hDN₀Size⟩ := hCentreSize z hzC
  rw [fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)] at hDM₀Size hDN₀Size
  change ‖M₀ z‖ ≤ Bcentre at hM₀Size
  change ‖fderiv ℝ M₀ z‖ ≤ Bcentre at hDM₀Size
  change ‖N₀ z‖ ≤ Bcentre at hN₀Size
  change ‖fderiv ℝ N₀ z‖ ≤ Bcentre at hDN₀Size
  have hAbs₀ : ‖M z‖ + ‖fderiv ℝ M z‖ ≤
      B * (1 + (‖ξ z‖ + ‖fderiv ℝ ξ z‖)) := by
    have hV := norm_le_norm_sub_add (M z) (M₀ z)
    have hD := norm_le_norm_sub_add (fderiv ℝ M z) (fderiv ℝ M₀ z)
    nlinarith only [hV, hD, hDelta₀, hM₀Size, hDM₀Size, hCentreB]
  have hAbs₁ : ‖N z‖ + ‖fderiv ℝ N z‖ ≤
      B * (1 + (‖ξ z‖ + ‖fderiv ℝ ξ z‖)) := by
    have hV := norm_le_norm_sub_add (N z) (N₀ z)
    have hD := norm_le_norm_sub_add (fderiv ℝ N z) (fderiv ℝ N₀ z)
    nlinarith only [hV, hD, hDelta₁, hN₀Size, hDN₀Size, hCentreB]
  exact ⟨hM, hN, hAbs₀, hAbs₁, hDelta₀, hDelta₁⟩

section ActualFrames

/-- At the recovered physical point the two finite expressions are the
opposite actual frame compositions. The ordinary frame is the literal
off-centre C.tube.tube_frame on the original radius ball. -/
theorem ordinaryOffCentreReadout_eq_frames
    (A : FixedCoefficients incl F) (C : CompletedPhysicalSection G φ axes u δ)
    {centre : C(Square, Pt)}
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    (shift : ℝ) (ξ : Point → Fibre) {z : Point} (hz : z ∈ Floer.closedStrip)
    (hx : ξ z ∈ ball (0 : Fibre) C.tube.radius)
    (hPoint : C.tube.tube (z + (shift, 0), ξ z) = stripMap centre z) :
    ordinaryOffCentreToPreglueReadout G φ axes u A C W shift ξ z =
        (W.tube.frame 0 z : Fibre ≃L[ℝ] Fibre).toContinuousLinearMap.comp
          (C.tube.tube_frame (z + (shift, 0)) (ξ z) hx :
            Fibre ≃L[ℝ] Fibre).symm.toContinuousLinearMap ∧
      preglueToOrdinaryOffCentreReadout G φ axes u A C W shift ξ z =
        (C.tube.tube_frame (z + (shift, 0)) (ξ z) hx :
          Fibre ≃L[ℝ] Fibre).toContinuousLinearMap.comp
            (W.tube.frame 0 z : Fibre ≃L[ℝ] Fibre).symm.toContinuousLinearMap := by
  have hDomain := JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.mem_coefficientDomain_of_tube
    G φ axes (core u) C.frame C.tube C.compactTube_eq (z + (shift, 0)) (ξ z) hx
  let FO : Fibre ≃L[ℝ] Fibre := C.tube.tube_frame (z + (shift, 0)) (ξ z) hx
  let FP : Fibre ≃L[ℝ] Fibre := W.tube.frame 0 z
  let DIncl : Pt → Fibre →L[ℝ] Ambient := fun p ↦ mfderiv Iₛ 𝓘(ℝ, Ambient) incl p
  have hInclFun : (incl : Pt → Ambient) = sphereProductInclusion D := by
    rw [cobordismFixedBoundary_sphereProductInclusion, SmoothEmbedding.coe_ofIsSmoothEmbedding]
  have hDIncl (p : Pt) :
      DIncl p =
        (mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D) p :
          Fibre →L[ℝ] Ambient) := by
    change (mfderiv Iₛ 𝓘(ℝ, Ambient) (incl : Pt → Ambient) p :
      Fibre →L[ℝ] Ambient) =
        (mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D) p :
          Fibre →L[ℝ] Ambient)
    rw [hInclFun]
  have hPointD : DIncl (C.tube.tube (z + (shift, 0), ξ z)) =
      DIncl (stripMap centre z) := congrArg DIncl hPoint
  have hCentre (w : Fibre) :
      fiberDerivative A.readout (stripMap W.features z, (0 : Fibre)) (FP w) =
        DIncl (stripMap centre z) w := by
    change ((fderiv ℝ A.readout (stripMap W.features z, (0 : Fibre))).comp
        (ContinuousLinearMap.inr ℝ F Fibre)) (W.tube.frame 0 z w) =
      (mfderiv Iₛ 𝓘(ℝ, Ambient) (incl : Pt → Ambient) (stripMap centre z)) w
    exact JainFirst.Unconditional.ContinuationPreglueResidual.readout_vertical_centre_frame
      (X := Fibre) (M := Pt) (I := Iₛ) (Amb := Ambient) (F := F)
      («incl» := incl) (A := A) W hz w
  constructor
  · apply ContinuousLinearMap.ext
    intro v
    change cobordismFixedBoundary_smoothLeftInverse
        (fiberDerivative A.readout (stripMap W.features z, 0))
        (fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ axes (core u))
          (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
            (z + (shift, 0)), ξ z) v) = FP (FO.symm v)
    have hVertical :
        fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ axes (core u))
          (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
            (z + (shift, 0)), ξ z) v =
        DIncl (C.tube.tube (z + (shift, 0), ξ z)) (FO.symm v) := by
      rw [hDIncl]
      exact mixedStageCompatibleCoreSpatialVertical_eq_tube G φ axes (core u) C.frame C.tube
        C.compactTube_eq (z + (shift, 0)) (ξ z) hx v
    have hRead :
        fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ axes (core u))
          (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
            (z + (shift, 0)), ξ z) v =
        fiberDerivative A.readout (stripMap W.features z, 0) (FP (FO.symm v)) :=
      hVertical.trans ((congrArg (fun L : Fibre →L[ℝ] Ambient ↦ L (FO.symm v))
        hPointD).trans (hCentre (FO.symm v)).symm)
    rw [hRead]
    simpa only [fiberDerivative, Floer.stripMap] using
      (cobordismFixedBoundary_smoothLeftInverse_left _
        (A.readout_injective _ (W.features_mem (stripParameter z.1, chordParameter z.2)))
        (FP (FO.symm v)))
  · apply ContinuousLinearMap.ext
    intro v
    change mixedStageCompatibleCoreSpatialRead G φ axes (core u)
        (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
          (z + (shift, 0)), ξ z)
        (fiberDerivative A.readout (stripMap W.features z, 0) v) = FO (FP.symm v)
    have hPre : fiberDerivative A.readout (stripMap W.features z, 0) v =
        DIncl (stripMap centre z) (FP.symm v) := by
      calc
        _ = fiberDerivative A.readout (stripMap W.features z, (0 : Fibre))
            (FP (FP.symm v)) :=
          congrArg (fun w : Fibre ↦
            fiberDerivative A.readout (stripMap W.features z, (0 : Fibre)) w)
            (FP.apply_symm_apply v).symm
        _ = _ := hCentre (FP.symm v)
    have hPrePoint : fiberDerivative A.readout (stripMap W.features z, 0) v =
        DIncl (C.tube.tube (z + (shift, 0), ξ z)) (FP.symm v) :=
      hPre.trans (congrArg (fun L : Fibre →L[ℝ] Ambient ↦ L (FP.symm v)) hPointD.symm)
    rw [hPrePoint]
    rw [hDIncl]
    exact mixedStageCompatibleCoreSpatialRead_eq_tube G φ axes (core u) C.frame C.tube
      C.compactTube_eq (z + (shift, 0)) (ξ z) hx hDomain (FP.symm v)

/-- Actual frame compositions, rather than injectivity of two unrelated
Gram expressions, prove both inverse identities at the physical point. -/
theorem ordinaryOffCentreReadout_inverse
    (A : FixedCoefficients incl F) (C : CompletedPhysicalSection G φ axes u δ)
    {centre : C(Square, Pt)}
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    (shift : ℝ) (ξ : Point → Fibre) {z : Point} (hz : z ∈ Floer.closedStrip)
    (hx : ξ z ∈ ball (0 : Fibre) C.tube.radius)
    (hPoint : C.tube.tube (z + (shift, 0), ξ z) = stripMap centre z)
    (v : Fibre) :
    preglueToOrdinaryOffCentreReadout G φ axes u A C W shift ξ z
        (ordinaryOffCentreToPreglueReadout G φ axes u A C W shift ξ z v) = v ∧
      ordinaryOffCentreToPreglueReadout G φ axes u A C W shift ξ z
        (preglueToOrdinaryOffCentreReadout G φ axes u A C W shift ξ z v) = v := by
  obtain ⟨hM, hN⟩ := ordinaryOffCentreReadout_eq_frames G φ axes u A C W shift ξ hz hx hPoint
  rw [hM, hN]
  constructor
  · change C.tube.tube_frame (z + (shift, 0)) (ξ z) hx
      ((W.tube.frame 0 z).symm
        (W.tube.frame 0 z ((C.tube.tube_frame (z + (shift, 0)) (ξ z) hx).symm v))) = v
    simp only [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]
  · change W.tube.frame 0 z
      ((C.tube.tube_frame (z + (shift, 0)) (ξ z) hx).symm
        (C.tube.tube_frame (z + (shift, 0)) (ξ z) hx ((W.tube.frame 0 z).symm v))) = v
    simp only [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply]

end ActualFrames

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
