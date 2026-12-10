module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCertifiedEnds
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactFrozenEndAttachment
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNormalizedEnds
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactCompletedFredholm
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmTracePair
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmTraceEndpointReadout
import all JainFirst.Floer.StripDomain

/-!
# Original compact certificates give Fredholmness of the same packet

Choose the transport-retaining original compact reference first, at its
actual cap R = |p₀.1| + 2, and construct the section from that inherited C
once. The original complete chords, weights, full end jets, Lagrangian
branes and two spectral certificates supply every analytic input of the
literal P.linearization.

The terminal trace ranges and background limits use that same frame.
The physical normalized models use the original ContinuationData at p₀
and its actual cap values. The generic signed convention positive=true
is atTop/input; the original end flag out=true is atBot/output, so the
limiting profile is evaluated at !positive.

The result constructs the reference equality and proves closed range
and finite kernel, rather than assuming any of them. No cap-one family,
replacement chart, index, regularity or surjectivity is asserted.
This source is uncompiled research; the full paper action remains open.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 NativeRelativeContinuation
  Unconditional.ContinuationData Unconditional.ContinuationEndJets
  NativeSelectedContinuationSection NativeSelectedContinuationFredholm
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 15000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Width" => Icc (0 : ℝ) 1
local notation "face" positive => ite (positive = true) chordFinish chordStart
local notation "tail" positive => ite (positive = true) (atTop : Filter ℝ) atBot
local notation "endSide" out => ite (out = true) chordStart chordFinish
local notation "endTail" out => ite (out = true) (atBot : Filter ℝ) atTop

-- Bind the canonical product and continuous-linear-map structures of the
-- existing finite first jet. No additional structure or analytic input is assumed.
private local instance compactCertifiedJetNormedSpace
    (index : Type) [Fintype index] : NormedSpace ℝ (CompactReadoutJet index) := by
  let _ : NormedSpace ℝ (CompactReadoutFeature index) := by
    unfold CompactReadoutFeature CobordismFixedBoundaryFeatures
    infer_instance
  let _ : SMulCommClass ℝ ℝ (CompactReadoutFeature index) :=
    smulCommClass_self ℝ (CompactReadoutFeature index)
  let _ : Module ℝ (Point →L[ℝ] CompactReadoutFeature index) :=
    ContinuousLinearMap.module
  let _ : NormedSpace ℝ (Point →L[ℝ] CompactReadoutFeature index) :=
    ContinuousLinearMap.toNormedSpace
  exact Prod.normedSpace

private local instance compactCertifiedJetFibreNormedSpace
    (index : Type) [Fintype index] :
    NormedSpace ℝ (CompactReadoutJet index × (index → R²)) :=
  Prod.normedSpace

variable {Edge : Type} [Fintype Edge]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {A B : StripData (sphereProductForm (Dart Edge))}
  {Qf : CompactContinuationFamily (E := Edge) A B}
  {Qr : CompactContinuationFamily (E := Edge) B A}
  {bf br : HilbertParameters} {p₀ : ℝ × HilbertParameters}
  {j₀ : SmoothEmbedding I₀ (sphereProductModel (Dart Edge)) ∞ N₀ (Dart Edge → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel (Dart Edge)) ∞ N₁ (Dart Edge → UnitSphere)}
  {δ gapPlus gapMinus : ℝ}

local notation "Fibre" => Dart Edge → R²
local notation "Target" => Dart Edge → UnitSphere
local notation "Model" => sphereProductModel (Dart Edge)
local notation "Jet" => CompactReadoutJet (Dart Edge)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion (Dart Edge)
local notation "Endo" => Fibre →L[ℝ] Fibre

/-- The original compact geometric and spectral data construct one
certified reference and one relative section whose literal state
linearization has the exact closed-range and finite-kernel properties
required by the already retained native atlas. -/
theorem exists_retainedCompactSectionConstruction_fredholm
    (hj₀ : ((sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate).IsLagrangianEmbedding
      I₀ j₀)
    (hj₁ : ((sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate).IsLagrangianEmbedding
      I₁ j₁)
    (input : HamiltonianChord A (range j₀) (range j₁))
    (output : HamiltonianChord A (range j₀) (range j₁))
    (u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val)
    (hWeightPlus : JainFirst.NativeInterface.AdmissibleWeight δ gapPlus)
    (hWeightMinus : JainFirst.NativeInterface.AdmissibleWeight δ gapMinus)
    (hSpecPlus : EndSpectralRealization A (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow A 0) input gapPlus)
    (hSpecMinus : EndSpectralRealization A (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow A 0) output gapMinus)
    (hEnd : ContinuationStripFullEndJets u δ) :
    ∃ C : CertifiedFixedSphereProductReadout j₀ j₁ u δ (|p₀.1| + 2),
      ∃ P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u δ,
        P.reference =
          C.toRetainedFixedSphereProductReadout.toFixedSphereProductReadout ∧
        Nonempty (FixedSphereProductReadoutGeometry P.reference) ∧
        P.linearization.IsFredholm ∧
          IsClosed (SetLike.coe P.linearization.range : Set (StripLp (E := Fibre) 4)) ∧
        FiniteDimensional ℝ P.linearization.ker := by
  classical
  obtain ⟨C, P, hP, hGeometry⟩ :=
    exists_retainedCompactSectionConstruction_with_certifiedGeometry
      (Qf := Qf) (Qr := Qr) (bf := bf) (br := br) (p₀ := p₀)
      (j₀ := j₀) (j₁ := j₁) (u := u) hWeightPlus.1.le hEnd
  obtain ⟨r, hr, _, hPlus, hMinus⟩ := continuationCommonDecayRate_of_fullEndJets hEnd
  let R := |p₀.1| + 2
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let F := C.ambientFrame
  let data := selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2
  let β (positive : Bool) :=
    closedFrozenFeatureJet (compactContinuationFrozenFeatureAt R incl u.map F.matrix (!positive))
  let lower := cobordismFixedBoundary_embeddingBrane j₀
  let upper := cobordismFixedBoundary_embeddingBrane j₁
  let hω := sphereProductForm_isSymplectic (Dart Edge)
  have hStart : chordParameter (0 : ℝ) = chordStart :=
    projIcc_of_mem zero_le_one chordStart.property
  have hFinish : chordParameter (1 : ℝ) = chordFinish :=
    projIcc_of_mem zero_le_one chordFinish.property
  have hPlanes : P.reference.planes =
      cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper := by
    rw [hP]
    exact C.planes_eq_original
  have hAmbient (p : Bool) :
      ContDiffOn ℝ ∞ (fun z : Point ↦ incl (u.map (face p,chordParameter z.2))) Floer.closedStrip ∧
      FullChordJet (incl ∘ stripMap u.map) (fun z : Point ↦ incl (u.map (face p,chordParameter z.2))) (tail p)
        (fun s ↦ Real.exp (-r * |s|)) := by
    cases p
    · let g (z : Point) := output.val (chordParameter z.2)
      have hg : ContMDiffOn 𝓘(ℝ,Point) Model ∞ g Floer.closedStrip :=
        output.property.2.2.1.comp contDiff_snd.contMDiff.contMDiffOn (fun _ h ↦ h)
      have hs : ContDiffOn ℝ ∞ (incl ∘ g) Floer.closedStrip := ((incl).contMDiff.comp_contMDiffOn hg).contDiffOn
      have he : (fun z : Point ↦ incl (u.map (face false,chordParameter z.2))) = incl ∘ g :=
        funext fun z ↦ congrArg incl (u.atOutput (chordParameter z.2))
      rw [he]
      exact ⟨hs,fullChordJet_of_endJets u true output.val hMinus incl (incl).contMDiff hs⟩
    · let g (z : Point) := input.val (chordParameter z.2)
      have hg : ContMDiffOn 𝓘(ℝ,Point) Model ∞ g Floer.closedStrip :=
        input.property.2.2.1.comp contDiff_snd.contMDiff.contMDiffOn (fun _ h ↦ h)
      have hs : ContDiffOn ℝ ∞ (incl ∘ g) Floer.closedStrip := ((incl).contMDiff.comp_contMDiffOn hg).contDiffOn
      have he : (fun z : Point ↦ incl (u.map (face true,chordParameter z.2))) = incl ∘ g :=
        funext fun z ↦ congrArg incl (u.atInput (chordParameter z.2))
      rw [he]
      exact ⟨hs,fullChordJet_of_endJets u false input.val hPlus incl (incl).contMDiff hs⟩
  have hMatrices (positive : Bool) :
      ContDiffOn ℝ ∞ (fun z : Point ↦ F.matrix (face positive, chordParameter z.2)) Floer.closedStrip ∧
      FullChordJet (stripMap F.matrix)
        (fun z : Point ↦ F.matrix (face positive, chordParameter z.2))
        (tail positive) (fun s ↦ Real.exp (-r * |s|)) := by
    cases positive
    · exact C.frame_endJet true output hMinus u.atOutput
    · exact C.frame_endJet false input hPlus u.atInput
  obtain ⟨Proj, End, hProj, hPrange, hPi, hQrange, hQi, hRate⟩ :=
    exists_continuationActualTracePair incl j₀ j₁ u.map F u.atLower u.atUpper u.smooth
      (fun p ↦ (hAmbient p).1) (fun p ↦ (hMatrices p).1)
      (fun p ↦ (hAmbient p).2) (fun p ↦ (hMatrices p).2)
  have hPexact (b : Bool) (s : ℝ) : (Proj b s).range = P.reference.planes b s :=
    (hPrange b s).trans
      (congrArg (fun q : Bool → ℝ → Submodule ℝ Fibre ↦ q b s) hPlanes.symm)
  have hT₀ (positive : Bool) (w : Fibre) : w ∈ (End positive false).range ↔
      lower.TangentAt (u.map (face positive, chordStart))
        (F.frame (face positive, chordStart) w) :=
    terminalRange_iff_originalEmbeddedTangent j₀ _ _ (u.atLower (face positive)).choose_spec
      _ _ (hQrange positive false) w
  have hT₁ (positive : Bool) (w : Fibre) : w ∈ (End positive true).range ↔
      upper.TangentAt (u.map (face positive, chordFinish))
        (F.frame (face positive, chordFinish) w) :=
    terminalRange_iff_originalEmbeddedTangent j₁ _ _ (u.atUpper (face positive)).choose_spec
      _ _ (hQrange positive true) w
  have hQneg₀ (w : Fibre) : w ∈ (End false false).range ↔ lower.TangentAt (output.val (chordParameter 0))
      (F.frame (chordStart,chordParameter 0) w) := by
    rw [hStart]
    exact (hT₀ false w).trans
      (congrArg (fun y : Target ↦ lower.TangentAt y (show Fibre from F.frame (chordStart,chordStart) w))
        (u.atOutput chordStart)).to_iff
  have hQneg₁ (w : Fibre) : w ∈ (End false true).range ↔ upper.TangentAt (output.val (chordParameter 1))
      (F.frame (chordStart,chordParameter 1) w) := by
    rw [hFinish]
    exact (hT₁ false w).trans
      (congrArg (fun y : Target ↦ upper.TangentAt y (show Fibre from F.frame (chordStart,chordFinish) w))
        (u.atOutput chordFinish)).to_iff
  have hQpos₀ (w : Fibre) : w ∈ (End true false).range ↔ lower.TangentAt (input.val (chordParameter 0))
      (F.frame (chordFinish,chordParameter 0) w) := by
    rw [hStart]
    exact (hT₀ true w).trans
      (congrArg (fun y : Target ↦ lower.TangentAt y (show Fibre from F.frame (chordFinish,chordStart) w))
        (u.atInput chordStart)).to_iff
  have hQpos₁ (w : Fibre) : w ∈ (End true true).range ↔ upper.TangentAt (input.val (chordParameter 1))
      (F.frame (chordFinish,chordParameter 1) w) := by
    rw [hFinish]
    exact (hT₁ true w).trans
      (congrArg (fun y : Target ↦ upper.TangentAt y (show Fibre from F.frame (chordFinish,chordFinish) w))
        (u.atInput chordFinish)).to_iff
  have oneEnd (out : Bool) (g : HamiltonianChord A (range j₀) (range j₁))
      (hFace : ∀ t : ChordInterval, u.map (endSide out, t) = g.val t)
      (hJets : ContinuationEndJetsAt u out g.val r) {gap : ℝ} (hGap : δ < gap)
      (hSpec : EndSpectralRealization A lower upper (chordFlow A 0) g gap)
      (P₀ P₁ : Submodule ℝ Fibre)
      (hP₀ : ∀ v, v ∈ P₀ ↔ lower.TangentAt (g.val (chordParameter 0))
        (F.frame (endSide out, chordParameter 0) v))
      (hP₁ : ∀ v, v ∈ P₁ ↔ upper.TangentAt (g.val (chordParameter 1))
        (F.frame (endSide out, chordParameter 1) v)) :
      let χInf := compactContinuationFrozenFeatureAt R incl u.map F.matrix out
      let bInf := closedFrozenFeatureJet χInf
      ContDiffOn ℝ ∞ bInf Width ∧
        (∃ B ≥ (0 : ℝ), ∀ᶠ s in endTail out, ∀ t ∈ Width,
          ‖P.reference.background (s, t) - bInf t‖ ≤ B * Real.exp (-r * |s|)) ∧
        Nonempty (NormalizedEndAttachment δ P₀ P₁
          (fun t ↦ P.principal (p₀, bInf t, 0))
          (fun t ↦ fderiv ℝ (fun x : Fibre ↦ P.zeroth (p₀, bInf t, x)) 0)) := by
    let χInf := compactContinuationFrozenFeatureAt R incl u.map F.matrix out
    have hFeature := C.feature_endJet hR out g hJets hFace
    have hWidth := C.end_width_smooth hR out g hJets hFace
    obtain ⟨B, hB, hBackground⟩ := C.background_endRate hR out g hJets hFace
    have hTail : ∃ B ≥ (0 : ℝ), ∀ᶠ s in endTail out, ∀ t ∈ Width,
        ‖P.reference.background (s, t) - closedFrozenFeatureJet χInf t‖ ≤
          B * Real.exp (-r * |s|) := by
      refine ⟨B, hB.le, ?_⟩
      simpa only [hP] using hBackground
    have hSlices := compactRelative_frozen_cap_slices Qf Qr bf br p₀.1 p₀.2 out
    let ψ := extChartPartialDiffeomorph Model ∞ (g.val chordStart)
    have hψ : g.val chordStart ∈ ψ.source :=
      (mem_extChartPartialDiffeomorph_source Model ∞ _).2 BoundarylessManifold.isInteriorPoint
    have hg₀ : g.val (chordParameter 0) ∈ lower.support := by
      rw [hStart]
      change g.val chordStart ∈ range j₀
      exact g.property.1
    have hg₁ : g.val (chordParameter 1) ∈ upper.support := by
      rw [hFinish]
      change g.val chordFinish ∈ range j₁
      exact g.property.2.1
    obtain ⟨physicalEnd⟩ := exists_compactEndAttachment_of_actualFrozenReadout_at R A hω g
      lower upper hj₀ hj₁ hg₀ hg₁ hGap hSpec data p₀.2 incl j₀ j₁ u.map F
      C.physicalCompactTube out hFace hWidth.1 hWidth.2.1 hSlices.1 hSlices.2
      C.normalize C.ambientDomain_open C.normalize_smooth C.inclusion_mem C.normalize_leftInverse
      ψ hψ P₀ P₁ hP₀ hP₁
    have hTransferred := P.normalizedEndAttachment_of_physicalReadout out hr χInf
      hFeature.2.1 hTail P₀ P₁
      (by simpa only [hP, C.readout_eq_compact, C.clock_eq_projection] using physicalEnd)
    exact ⟨hTransferred.1, hTail, hTransferred.2⟩
  have hNeg := oneEnd true output u.atOutput hMinus hWeightMinus.2 hSpecMinus
    (End false false).range (End false true).range hQneg₀ hQneg₁
  have hPos := oneEnd false input u.atInput hPlus hWeightPlus.2 hSpecPlus
    (End true false).range (End true true).range hQpos₀ hQpos₁
  have hBs (positive : Bool) : ContDiffOn ℝ ∞ (β positive) Width := by
    cases positive
    · exact hNeg.1
    · exact hPos.1
  have hTs (positive : Bool) : ∃ B ≥ 0, ∀ᶠ s in tail positive, ∀ t ∈ Width,
      ‖P.reference.background (s, t) - β positive t‖ ≤ B * Real.exp (-r * |s|) := by
    cases positive
    · exact hNeg.2.1
    · exact hPos.2.1
  have hEnds (positive : Bool) :
      Nonempty (NormalizedEndAttachment δ (End positive false).range (End positive true).range
        (fun t ↦ P.principal (p₀, β positive t, 0))
        (fun t ↦ fderiv ℝ (fun x : Fibre ↦ P.zeroth (p₀, β positive t, x)) 0)) := by
    cases positive
    · exact hNeg.2.2
    · exact hPos.2.2
  have hFred : P.linearization.IsFredholm :=
    P.linearization_isFredholm_of_normalizedEnds hj₀ hj₁ hWeightPlus.1.le hr
      β hBs hTs Proj End hProj hPexact hPi hQi hRate (fun positive ↦ Classical.choice (hEnds positive))
  exact ⟨C, P, hP, hGeometry, hFred, hFred.isClosed_range, hFred.finite_ker⟩

end JainFirst.Pairwise.NativeRelativeContinuationSection
