module

public import JainFirst.Pairwise.NativeContinuationPreglueReadoutUniformJets
public import JainFirst.Unconditional.SelectedSection.Interfaces
public import JainFirst.Unconditional.StageRegularity.Frame.SpatialRecoveryEstimate
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientIdentification
import all JainFirst.Pairwise.NativeContinuationPreglueReadoutUniformJets
import all JainFirst.Analysis.RegionalReadoutJets
import all JainFirst.Native.StripAnalysis.StripSourceTranslation
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Uniform comparison with the original ordinary stage section

UNCOMPILED SOURCE CANDIDATE. Outside production and contribution manifests.

The ordinary component is the literal retained CompletedPhysicalSection
of the original autonomous strip. Its canonical tube, actual transport
frame and true bounded jet background supply the finite readout data.
No continuation-family selection or replacement endpoint operator occurs.

One compact-domain constant precedes every admissible preglue section
and every longitudinal source shift. These are bounds on the displayed
finite-dimensional fields; no weighted translation isometry, global
physical-map equality, residual zero, or inverse identity is assumed.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.StageRegularity
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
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

local instance ordinaryPreglueJetProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

variable {P : StripData (sphereProductForm (Dart E))} {stage : Finset E}
  {i o : mixedStageChord G P stage} (u : Strip P i o) {δ : ℝ}
  {K : ContinuationData (sphereProductForm (Dart E))}
  {lower upper : ChordInterval → Set (Dart E → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval →
    BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {input output : C(ChordInterval, Dart E → UnitSphere)}

/-- The original ordinary centre vertical derivative read in the
actual preglue frame. It becomes a frame comparison on physical collars. -/
def _root_.JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.ordinaryToPreglueReadout
    (A : FixedCoefficients incl F) (C : CompletedPhysicalSection G φ axes u δ)
    {centre : C(Square, Pt)}
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    (shift : ℝ) (z : Point) : Fibre →L[ℝ] Fibre := by
  exact (cobordismFixedBoundary_smoothLeftInverse
    (fiberDerivative A.readout (stripMap W.features z, 0))).comp
      (fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ axes (core u))
        (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
          (z + (shift, 0)), 0))

/-- The reversed finite field uses the original ordinary stage Gram
reader; it does not replace that reader by a newly chosen chart. -/
def _root_.JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.preglueToOrdinaryReadout
    (A : FixedCoefficients incl F) (C : CompletedPhysicalSection G φ axes u δ)
    {centre : C(Square, Pt)}
    (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    (shift : ℝ) (z : Point) : Fibre →L[ℝ] Fibre := by
  exact (mixedStageCompatibleCoreSpatialRead G φ axes (core u)
    (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
      (z + (shift, 0)), 0)).comp
        (fiberDerivative A.readout (stripMap W.features z, 0))

/-- Both finite fields have uniformly bounded values and full source
first derivatives before the preglue member or source shift is chosen.
Only the original ordinary section's compact features and true background
are used; its linearization, weight, planes and spectral data are retained. -/
theorem exists_uniform_preglue_ordinary_readout_bounds
    (A : FixedCoefficients incl F) (C : CompletedPhysicalSection G φ axes u δ) :
    ∃ B ≥ (0 : ℝ), ∀ (centre : C(Square, Pt))
      (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
      (shift : ℝ),
      ContDiffOn ℝ ∞ (ordinaryToPreglueReadout G φ axes u A C W shift) Floer.closedStrip ∧
      ContDiffOn ℝ ∞ (preglueToOrdinaryReadout G φ axes u A C W shift) Floer.closedStrip ∧
      ∀ z ∈ Floer.closedStrip,
        ‖ordinaryToPreglueReadout G φ axes u A C W shift z‖ ≤ B ∧
        ‖fderivWithin ℝ (ordinaryToPreglueReadout G φ axes u A C W shift)
          Floer.closedStrip z‖ ≤ B ∧
        ‖preglueToOrdinaryReadout G φ axes u A C W shift z‖ ≤ B ∧
        ‖fderivWithin ℝ (preglueToOrdinaryReadout G φ axes u A C W shift)
          Floer.closedStrip z‖ ≤ B := by
  let χ := mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
  let L := range (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame)
  let dom := mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes (core u)
  have hL : IsCompact L :=
    isCompact_range (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame).continuous
  obtain ⟨U, ρ, _, hρ, hLU, hProduct⟩ :=
    exists_mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes (core u) C.frame
  have hLdom : ∀ q ∈ L, (q, (0 : Fibre)) ∈ dom := fun q hq ↦
    hProduct ⟨hLU hq, mem_ball_self hρ⟩
  let V₀ (f : F) := fiberDerivative A.readout (f, (0 : Fibre))
  let V₁ (q : Features) :=
    fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ axes (core u)) (q, (0 : Fibre))
  have hV₀ : ContDiff ℝ ∞ V₀ :=
    (RegionalReadoutJets.contDiff_readout_fiberDerivative A.readout_smooth).comp
      (contDiff_id.prodMk contDiff_const)
  have hV₁ : ContDiff ℝ ∞ V₁ :=
    (contDiff_mixedStageCompatibleCoreSpatialVertical G φ axes (core u)).comp
      (contDiff_id.prodMk contDiff_const)
  let U₀ : Set F := {f | Injective (V₀ f)}
  let U₁ : Set Features := (fun q : Features ↦ (q, (0 : Fibre))) ⁻¹' dom
  let Ω := U₀ ×ˢ U₁
  have hU₀ : IsOpen U₀ :=
    (ContinuousLinearMap.isOpen_injective (𝕜 := ℝ) (E := Fibre) (F := Ambient)).preimage
      hV₀.continuous
  have hU₁ : IsOpen U₁ :=
    (isOpen_mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes (core u)).preimage
      (continuous_id.prodMk continuous_const)
  have hReader₀ : ContDiffOn ℝ ∞
      (fun f ↦ cobordismFixedBoundary_smoothLeftInverse (V₀ f)) U₀ :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp hV₀.contDiffOn (fun _ hf ↦ hf)
  have hReader₁ : ContDiffOn ℝ ∞
      (fun q : Features ↦ mixedStageCompatibleCoreSpatialRead G φ axes (core u) (q, 0)) U₁ :=
    (contDiffOn_mixedStageCompatibleCoreSpatialRead G φ axes (core u)).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hq ↦ hq)
  let Φ₀ (q : F × Features) : Fibre →L[ℝ] Fibre :=
    (cobordismFixedBoundary_smoothLeftInverse (V₀ q.1)).comp (V₁ q.2)
  let Φ₁ (q : F × Features) : Fibre →L[ℝ] Fibre :=
    (mixedStageCompatibleCoreSpatialRead G φ axes (core u) (q.2, 0)).comp (V₀ q.1)
  have hFirst : ContDiffOn ℝ ∞ (Prod.fst : F × Features → F) Ω :=
    contDiff_fst.contDiffOn
  have hSecond : ContDiffOn ℝ ∞ (Prod.snd : F × Features → Features) Ω :=
    contDiff_snd.contDiffOn
  have hFirstRange : MapsTo (Prod.fst : F × Features → F) Ω U₀ := fun _ hq ↦ hq.1
  have hSecondRange : MapsTo (Prod.snd : F × Features → Features) Ω U₁ := fun _ hq ↦ hq.2
  have hΦ₀ : ContDiffOn ℝ ∞ Φ₀ Ω :=
    (hReader₀.comp hFirst hFirstRange).clm_comp ((hV₁.comp contDiff_snd).contDiffOn)
  have hΦ₁ : ContDiffOn ℝ ∞ Φ₁ Ω :=
    (hReader₁.comp hSecond hSecondRange).clm_comp ((hV₀.comp contDiff_fst).contDiffOn)
  have hCompact : IsCompact (A.featureSet ×ˢ L) := A.featureSet_compact.prod hL
  have hDomain : A.featureSet ×ˢ L ⊆ Ω := fun _ hq ↦
    ⟨A.readout_injective _ hq.1, hLdom _ hq.2⟩
  let Dbound := max A.jetBound (2 * ‖C.background‖)
  obtain ⟨B₀, hB₀, hBound₀⟩ := exists_uniform_compactReader_firstJet Φ₀
    hCompact (hU₀.prod hU₁) hDomain hΦ₀ Dbound
  obtain ⟨B₁, hB₁, hBound₁⟩ := exists_uniform_compactReader_firstJet Φ₁
    hCompact (hU₀.prod hU₁) hDomain hΦ₁ Dbound
  refine ⟨max B₀ B₁, hB₀.trans (le_max_left _ _), fun centre W shift ↦ ?_⟩
  let q (z : Point) := (stripMap W.features z, χ (z + (shift, 0)))
  have hShift (z : Point) (hz : z ∈ Floer.closedStrip) : z + (shift, 0) ∈ Floer.closedStrip := by
    change (z + (shift, 0)).2 ∈ Icc (0 : ℝ) 1
    rw [Prod.snd_add, add_zero]
    exact hz
  have hχ : ContDiffOn ℝ ∞ χ Floer.closedStrip :=
    contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
  have hχShift : ContDiffOn ℝ ∞ (fun z ↦ χ (z + (shift, 0))) Floer.closedStrip :=
    hχ.comp (contDiff_id.add contDiff_const).contDiffOn hShift
  have hq : ContDiffOn ℝ ∞ q Floer.closedStrip := W.features_smooth.prodMk hχShift
  have hRange : MapsTo q Floer.closedStrip (A.featureSet ×ˢ L) := fun z _ ↦
    ⟨W.features_mem (stripParameter z.1, chordParameter z.2),
      mem_range_self (stripParameter (z + (shift, 0)).1, chordParameter (z + (shift, 0)).2)⟩
  have hDq (z : Point) (hz : z ∈ Floer.closedStrip) :
      ‖fderivWithin ℝ q Floer.closedStrip z‖ ≤ Dbound := by
    have hShiftD : fderivWithin ℝ (fun w ↦ χ (w + (shift, 0))) Floer.closedStrip z =
        fderivWithin ℝ χ Floer.closedStrip (z + (shift, 0)) := by
      rw [fderivWithin_comp_add_right, JainFirst.Native.StripAnalysis.closedStrip_vadd]
    have hPreD := (W.features_smooth.differentiableOn (by simp) z hz).hasFDerivWithinAt
    have hOrdD := (hχShift.differentiableOn (by simp) z hz).hasFDerivWithinAt
    have hqD := (hPreD.prodMk hOrdD).fderivWithin (uniqueDiffOn_closedStrip z hz)
    change fderivWithin ℝ q Floer.closedStrip z = _ at hqD
    rw [hqD, ContinuousLinearMap.opNorm_prod, hShiftD]
    exact max_le_max (W.features_deriv_le hz)
      (norm_fderivWithin_mixedStageCompatibleCoreSpatialFeatureMap_le G axes (core u) C.frame
        C.background C.background_eq (hShift z hz))
  obtain ⟨hSmooth₀, hSize₀⟩ := hBound₀ q hq hRange hDq
  obtain ⟨hSmooth₁, hSize₁⟩ := hBound₁ q hq hRange hDq
  refine ⟨hSmooth₀, hSmooth₁, fun z hz ↦ ?_⟩
  exact ⟨(hSize₀ z hz).1.trans (le_max_left _ _),
    (hSize₀ z hz).2.trans (le_max_left _ _),
    (hSize₁ z hz).1.trans (le_max_right _ _),
    (hSize₁ z hz).2.trans (le_max_right _ _)⟩

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
