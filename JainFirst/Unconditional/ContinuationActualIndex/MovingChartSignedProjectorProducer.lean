module

public import JainFirst.Unconditional.ContinuationActualIndex.MovingSignedEndHandoff
public import JainFirst.Pairwise.CobordismFixedBoundaryOriginalSideTangents
public import JainFirst.Pairwise.NativeSelectedContinuationSectionTangents
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmMovingFrameFullChord
import JainFirst.Pairwise.NativeSelectedContinuationFredholmMovingRawCentre
import JainFirst.Pairwise.NativeSelectedContinuationFredholmTracePair
import JainFirst.Pairwise.NativeSelectedContinuationFredholmTraceEndpointReadout
import JainFirst.Pairwise.NativeSelectedContinuationFredholmMovingEndTrace
import JainFirst.Pairwise.NativeSelectedContinuationFredholmCommonDecayRate

/-! Consume the literal raw-plane and rotation fields of the existing selected
moving chart, rather than construct a second chart. The projector producer uses
the original full chord jet data. The selected spectra are supplied on the
literal endpoint pullbacks: smoothness or stationarity does not choose gaps. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 GraphTrace NativeInterface NativeInterface.V2 StripGluing
open JainFirst.Pairwise.NativeSelectedContinuationFredholm
open JainFirst.Unconditional.ContinuationActualIndex JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8200000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "ωE" => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "Endo" => (Fibre →L[ℝ] Fibre)
local notation "Width" => Icc (0 : ℝ) 1
local notation "face" d:max => ite (d = true) chordFinish chordStart
local notation "edgeTime" b:max => ite (b = true) chordFinish chordStart
local notation "tail" d:max => ite (d = true) (atTop : Filter ℝ) atBot

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- On the literal already selected chart fields, construct its actual smooth
projectors and exact signed end tests. The same `F` determines the projector
ranges, the physical end reading and `Jspec`. The matched spectral data use
the original output at the negative end and input at the positive end. -/
theorem exists_retainedMovingChart_signedEndProjectors
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
    {D₀ : ContinuationData ωE} {Pminus Pplus : StripData ωE} {O K : Set Target}
    {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K}
    {a₀ : JainFirst.Analysis.HilbertParameters}
    {lo hi : ChordInterval → Set Target} {input output : C(ChordInterval,Target)}
    (u : ContinuationStrip (family.data a₀) lo hi input output)
    {δ : ℝ} (hEnd : ContinuationStripFullEndJets u δ)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (F : CobordismFixedBoundaryAmbientFrame incl (planarGaugePullbackCenter W forward u.map))
    (hRotation : MovingFrameRotationData (planarGaugePullbackCenter W forward u.map) F)
    (planes : Bool → ℝ → Submodule ℝ Fibre)
    (ψ : Bool → PartialDiffeomorph I 𝓘(ℝ,Fibre) Target Fibre ∞)
    (hψ : ∀ d, u.map (face d,chordStart) ∈ (ψ d).source) :
    let v := planarGaugePullbackCenter W forward u.map
    let B (d b : Bool) : BraneData I Target := if b = true then
      (cobordismFixedBoundary_embeddingBrane j₁).continuationGaugeImage
        (planarGaugeDiffeomorph W (taperedGaugeClock forward (face d,chordFinish)))
      else
        (cobordismFixedBoundary_embeddingBrane j₀).continuationGaugeImage
          (planarGaugeDiffeomorph W (taperedGaugeClock forward (face d,chordStart)))
    ∀ (hv₀ : ∀ s, v (s,chordStart) ∈ range j₀) (hv₁ : ∀ s, v (s,chordFinish) ∈ range j₁),
    planes = cobordismFixedBoundaryTracePlanes j₀ j₁ v F.frame hv₀ hv₁ →
    ∀ (g : ∀ d : Bool, Chord (if d = true then Pplus else Pminus) (B d false).support (B d true).support),
    (∀ d t, u.map (face d,t) = (g d).val t) →
    ∀ gap : Bool → ℝ, (∀ d, AdmissibleWeight δ (gap d)) →
    (∀ d, EndSpectralRealization (if d = true then Pplus else Pminus)
      (B d false) (B d true) (fun _ x ↦ x) (g d) (gap d)) →
    let vₚ : C(Square,ℂ) := ⟨fun a ↦ (v a).1.1,v.continuous.fst.fst⟩
    let v₀ : C(Square,UnitSphere) := ⟨fun a ↦ (v a).1.2.1,v.continuous.fst.snd.fst⟩
    let v₁ : C(Square,UnitSphere) := ⟨fun a ↦ (v a).1.2.2,v.continuous.fst.snd.snd⟩
    let vD : C(Square,D → UnitSphere) := ⟨fun a ↦ (v a).2,v.continuous.snd⟩
    ∀ (T₀ : SphereStripTransport v₀) (T₁ : SphereStripTransport v₁) (Td : StripProductTransport vD),
    (∀ j, SphereStripCertifiedTails (stripSphereCoordinate vD j) (Td.coords j).matrix) →
    (∀ a, F.matrix a = (mixedStageCobordismRelativeProductRotationFrame D vₚ v₀ v₁ vD T₀ T₁ Td).matrix a) →
    ∃ r > (0 : ℝ), δ < r ∧ ContinuationEndJetsAt u false input r ∧ ContinuationEndJetsAt u true output r ∧
      ∃ (Proj : Bool → ℝ → Endo) (ProjEnd : Bool → Bool → Endo),
      let x (d : Bool) := u.map (face d,chordStart)
      let E (d : Bool) := retainedMovingPhysicalVerticalFrame W forward u.map F (face d,chordStart)
      let κ (d : Bool) := movingBoundaryClock forward (face d)
      let gain (d : Bool) := κ d * selectedPlanarProfileDerivative W
        (planarGaugeMotion W (-κ d) (x d)).1.1
      let Q (d b : Bool) := (ProjEnd d b).range
      let Jspec (d : Bool) (t : ℝ) :=
        ((ContinuationData.ofStripData (if d = true then Pplus else Pminus)).targetStructure (0,t) (x d)).transport
          (E d).symm.toLinearEquiv
      (∀ b, ContDiff ℝ ∞ (Proj b)) ∧
      (∀ b s, (Proj b s).range = planes b s) ∧ (∀ d b, (ProjEnd d b).range = Q d b) ∧
      (∀ b s w, Proj b s (Proj b s w) = Proj b s w) ∧
      (∀ d b w, ProjEnd d b (ProjEnd d b w) = ProjEnd d b w) ∧
      (∀ d b, ∃ C > (0 : ℝ), ∀ᶠ s in tail d,
        ‖Proj b s - ProjEnd d b‖ + ‖deriv (Proj b) s‖ ≤ C * Real.exp (-r * |s|)) ∧
      (∀ d b w, w ∈ continuationIndexNormalizedEndPlanes Q gain d b ↔
        (B d b).TangentAt (x d) (E d w)) ∧
      (∀ d, ContDiffOn ℝ ∞ (fun t ↦ (Jspec d t).toLinearMap.toContinuousLinearMap) Width) ∧
      0 ≤ δ ∧ (∀ d, δ < gap d) ∧
      (let _ : CompleteSpace Fibre := FiniteDimensional.completeSpace ℝ Fibre
        ∀ d a, |a| < gap d → TransverseChordPlanes (shiftGenerator (Jspec d) a)
          (continuationIndexNormalizedEndPlanes Q gain d false)
          (continuationIndexNormalizedEndPlanes Q gain d true)) := by
  intro v B hv₀ hv₁ hPlanes g hChord gap hWeight hSpectra vₚ v₀ v₁ vD T₀ T₁ Td hCert hMat
  obtain ⟨r,hr,hδr,hPlus,hMinus⟩ := continuationCommonDecayRate_of_fullEndJets hEnd
  have hOut (t : ChordInterval) : output t = (g false).val t :=
    (u.atOutput t).symm.trans (hChord false t)
  have hIn (t : ChordInterval) : input t = (g true).val t :=
    (u.atInput t).symm.trans (hChord true t)
  have hOutMap : output = (g false).val := ContinuousMap.ext hOut
  have hInMap : input = (g true).val := ContinuousMap.ext hIn
  have heMinus (t : ChordInterval) : output t = output chordStart := by
    have H := (hSpectra false).1 (t : ℝ) t.property
    rw [show chordParameter (t : ℝ) = t from projIcc_of_mem zero_le_one t.property] at H
    exact (hOut t).trans (H.trans (hOut chordStart).symm)
  have hePlus (t : ChordInterval) : input t = input chordStart := by
    have H := (hSpectra true).1 (t : ℝ) t.property
    rw [show chordParameter (t : ℝ) = t from projIcc_of_mem zero_le_one t.property] at H
    exact (hIn t).trans (H.trans (hIn chordStart).symm)
  have hrefMinus : output = ContinuousMap.const _ (output chordStart) := ContinuousMap.ext heMinus
  have hrefPlus : input = ContinuousMap.const _ (input chordStart) := ContinuousMap.ext hePlus
  have hgMinus : ContMDiffOn 𝓘(ℝ,Point) I ∞
      (fun z : Point ↦ output (chordParameter z.2)) Floer.closedStrip := by
    rw [hOutMap]
    exact (g false).property.2.2.1.comp contDiff_snd.contMDiff.contMDiffOn (fun _ h ↦ h)
  have hgPlus : ContMDiffOn 𝓘(ℝ,Point) I ∞
      (fun z : Point ↦ input (chordParameter z.2)) Floer.closedStrip := by
    rw [hInMap]
    exact (g true).property.2.2.1.comp contDiff_snd.contMDiff.contMDiffOn (fun _ h ↦ h)
  have hMinusConst : ContinuationEndJetsAt u true (ContinuousMap.const ChordInterval (output chordStart)) r := by
    rw [← hrefMinus]
    exact hMinus
  have hPlusConst : ContinuationEndJetsAt u false (ContinuousMap.const ChordInterval (input chordStart)) r := by
    rw [← hrefPlus]
    exact hPlus
  have hRawMinus := movingContinuation_rawCentre_fullChordJet W forward u true (output chordStart)
    hMinusConst (fun t ↦ (u.atOutput t).trans (heMinus t))
  have hRawPlus := movingContinuation_rawCentre_fullChordJet W forward u false (input chordStart)
    hPlusConst (fun t ↦ (u.atInput t).trans (hePlus t))
  have hFMinus := movingContinuation_frame_fullChordJet W forward u true output hMinus hgMinus u.atOutput F hRotation
  have hFPlus := movingContinuation_frame_fullChordJet W forward u false input hPlus hgPlus u.atInput F hRotation
  have hv := planarGaugePullbackCenter_smooth W forward u.map u.smooth
  obtain ⟨Proj,ProjEnd,hProj,hPrange,hPi,hEndrange,hEndi,hRate⟩ :=
    exists_continuationActualTracePair incl j₀ j₁ v F hv₀ hv₁ hv
      (fun d ↦ by cases d; exact hRawMinus.1; exact hRawPlus.1)
      (fun d ↦ by cases d; exact hFMinus.1; exact hFPlus.1)
      (fun d ↦ by cases d; exact hRawMinus.2; exact hRawPlus.2)
      (fun d ↦ by cases d; exact hFMinus.2; exact hFPlus.2)
  have hPrange' (b : Bool) (s : ℝ) : (Proj b s).range = planes b s :=
    (hPrange b s).trans (congrArg (fun q : Bool → ℝ → Submodule ℝ Fibre ↦ q b s) hPlanes.symm)
  have hL (d : Bool) (w : Fibre) : w ∈ (ProjEnd d false).range ↔
      (cobordismFixedBoundary_embeddingBrane j₀).TangentAt (v (face d,chordStart)) (F.frame (face d,chordStart) w) :=
    terminalRange_iff_originalEmbeddedTangent j₀ _ _ (hv₀ (face d)).choose_spec _ _ (hEndrange d false) w
  have hU (d : Bool) (w : Fibre) : w ∈ (ProjEnd d true).range ↔
      (cobordismFixedBoundary_embeddingBrane j₁).TangentAt (v (face d,chordFinish)) (F.frame (face d,chordFinish) w) :=
    terminalRange_iff_originalEmbeddedTangent j₁ _ _ (hv₁ (face d)).choose_spec _ _ (hEndrange d true) w
  let x (d : Bool) := u.map (face d,chordStart)
  have hStat (d : Bool) (t : ChordInterval) : u.map (face d,t) = x d := by
    cases d
    · exact (u.atOutput t).trans ((heMinus t).trans (u.atOutput chordStart).symm)
    · exact (u.atInput t).trans ((hePlus t).trans (u.atInput chordStart).symm)
  have hFace (d : Bool) (t : ChordInterval) :
      u.map ((if (!d) = true then chordStart else chordFinish),t) = x d := by
    cases d
    · exact hStat false t
    · exact hStat true t
  have hStart : chordParameter (0 : ℝ) = chordStart := projIcc_of_mem zero_le_one chordStart.property
  have hFinish : chordParameter (1 : ℝ) = chordFinish := projIcc_of_mem zero_le_one chordFinish.property
  let _ : IsManifold (cobordismFixedBoundary_embeddingBrane j₀).model ∞
      (cobordismFixedBoundary_embeddingBrane j₀).carrier := by
    change IsManifold I₀ ∞ N₀
    infer_instance
  let _ : IsManifold (cobordismFixedBoundary_embeddingBrane j₁).model ∞
      (cobordismFixedBoundary_embeddingBrane j₁).carrier := by
    change IsManifold I₁ ∞ N₁
    infer_instance
  have hTrace (d b : Bool) (w : Fibre) : w ∈ (ProjEnd d b).range ↔
      (B d b).TangentAt (u.map (face d,edgeTime b))
        (retainedMovingPhysicalVerticalFrame W forward u.map F (face d,edgeTime b) w) := by
    cases b
    · have hg := movingFrozenFrame_trace_of_exactGaugeImage W forward u.map F (!d) (x d) (hFace d)
        0 (cobordismFixedBoundary_embeddingBrane j₀) (B d false) j₀.contMDiff (ProjEnd d false).range
        (by rw [hStart]; cases d <;> rfl)
        (by intro z; rw [hStart]; cases d; exact hL false z; exact hL true z)
      have heq : (movingFrozenFrame W forward v F (!d) (x d) 0 w : Fibre) =
          retainedMovingPhysicalVerticalFrame W forward u.map F (face d,chordStart) w := by
        unfold movingFrozenFrame
        rw [hStart]
        cases d <;> rfl
      exact (hg w).trans
        (congrArg (fun q : Fibre ↦ (B d false).TangentAt (x d) q) heq).to_iff
    · have hg := movingFrozenFrame_trace_of_exactGaugeImage W forward u.map F (!d) (x d) (hFace d)
        1 (cobordismFixedBoundary_embeddingBrane j₁) (B d true) j₁.contMDiff (ProjEnd d true).range
        (by rw [hFinish]; cases d <;> rfl)
        (by intro z; rw [hFinish]; cases d; exact hU false z; exact hU true z)
      have heq : (movingFrozenFrame W forward v F (!d) (x d) 1 w : Fibre) =
          retainedMovingPhysicalVerticalFrame W forward u.map F (face d,chordFinish) w := by
        unfold movingFrozenFrame
        rw [hFinish]
        cases d <;> rfl
      exact (hg w).trans
        (congrArg₂ (fun (y : Target) (q : Fibre) ↦ (B d true).TangentAt y q)
          (hStat d chordFinish).symm heq).to_iff
  exact ⟨r,hr,hδr,hPlus,hMinus,Proj,ProjEnd,
    retainedMovingSignedEnds_of_actualTraceProjectors W forward u F B g hChord gap hWeight hSpectra
      planes Proj ProjEnd hProj hPrange' hPi hEndi hRate hTrace ψ hψ T₀ T₁ Td hCert hMat⟩

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_retainedMovingChart_signedEndProjectors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_retainedMovingChart_signedEndProjectors

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
