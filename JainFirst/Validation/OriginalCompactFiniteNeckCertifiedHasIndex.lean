module

public import JainFirst.Validation.OriginalCompactFiniteNeckCertifiedCap
public import JainFirst.Validation.OriginalCompactFiniteNeckOriginalSquarePrincipal
public import JainFirst.Unconditional.ContinuationActualIndex.CompactMaslov
public import JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeIndex
public import JainFirst.Unconditional.ContinuationActualIndex.CompactTraceLagrangian
import all JainFirst.Pairwise.NativeSelectedContinuationFredholmCertifiedFrame
import all JainFirst.Pairwise.CobordismFixedBoundaryFrameMatrixProfile
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
import all JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain
import all JainFirst.Unconditional.ContinuationActualIndex.CompactifiedFredholm
import all JainFirst.Floer.StripDomain

/-!
# Finite-neck state index in the same normalization as both K windows

Both true ends have the given outer datum A; the interior is the original
two-window homotopy, including its perturbation at the fixed parameter.
There is no additional neck direction in this index. The certified chart,
two actual cap clocks and given weight are unchanged. The differential is
based at t = 0 on both signs, as for the fixed continuation states.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open Floer Floer.V4 Analysis NativeInterface.V2 NativeRelativeContinuation
  Unconditional.ContinuationData Unconditional.ContinuationEndJets
  NativeSelectedContinuationSection
  NativeSelectedContinuationFredholm
open JainFirst.Native.StripAnalysis
open JainFirst.Floer.V4.StripProductTransport
open JainFirst.Unconditional.ContinuationActualIndex
open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 16000000

local instance compactMatchedFiniteNeckCertifiedHasIndexLpFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Width" => Icc (0 : ℝ) 1
local notation "tail" positive => ite (positive = true) (atTop : Filter ℝ) atBot
local notation "Square" => ChordInterval × ChordInterval
attribute [local instance] compactTailJetNormedSpace compactTailJetModule
  compactTailJetFibreNormedSpace compactTailJetFibreModule

private local instance finiteNeckAttStateNormedSpace (index : Type) [Fintype index]
    (weight : ℝ) (boundaryPlanes : Bool → ℝ → Submodule ℝ (index → R²)) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

local notation "face" positive => ite (positive = true) chordFinish chordStart
local notation "endSide" out => ite (out = true) chordStart chordFinish
local notation "endTail" out => ite (out = true) (atBot : Filter ℝ) atTop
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
local notation "Ambient" => Dart Edge → Vec3

namespace RetainedCompactSectionConstruction

open JainFirst.Native.Slice.Block

/-- Attach the actual state index at the centre of a certified finite-neck
packet to its two original tangent paths and both complete end flows. -/
theorem finiteNeck_certified_hasIndex
    (hj₀ : ((sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate).IsLagrangianEmbedding
      I₀ j₀)
    (hj₁ : ((sphereProductForm_isSymplectic (Dart Edge)).isNondegenerate).IsLagrangianEmbedding
      I₁ j₁)
    (input : HamiltonianChord A (range j₀) (range j₁))
    (output : HamiltonianChord A (range j₀) (range j₁))
    (u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br p₀.1 p₀.2)
      (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val)
    (P : RetainedCompactSectionConstruction Qf Qr bf br p₀ j₀ j₁ u δ)
    (C : CertifiedFixedSphereProductReadout j₀ j₁ u δ (|p₀.1| + 2))
    (hP : P.reference = C.toRetainedFixedSphereProductReadout.toFixedSphereProductReadout)
    (hWeightPlus : JainFirst.NativeInterface.AdmissibleWeight δ gapPlus)
    (hWeightMinus : JainFirst.NativeInterface.AdmissibleWeight δ gapMinus)
    (hSpecPlus : EndSpectralRealization A (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow A 0) input gapPlus)
    (hSpecMinus : EndSpectralRealization A (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow A 0) output gapMinus)
    (hEnd : ContinuationStripFullEndJets u δ) :
    P.linearization.IsFredholm ∧ HasIndex (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) A A input.val output.val u.map
      P.linearization.index := by
  classical
  obtain ⟨r, hr, _, hPlus, hMinus⟩ := continuationCommonDecayRate_of_fullEndJets hEnd
  let R := |p₀.1| + 2
  let F := C.ambientFrame
  let β (positive : Bool) :=
    closedFrozenFeatureJet (compactContinuationFrozenFeatureAt R incl u.map F.matrix (!positive))
  let lower := cobordismFixedBoundary_embeddingBrane j₀
  let upper := cobordismFixedBoundary_embeddingBrane j₁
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
  obtain ⟨hβm,hTm,Bm,em,hBm⟩ :=
    finiteNeck_certifiedCapAttachment hj₀ hj₁ P C hP true output u.atOutput hr
      hMinus hWeightMinus.2 hSpecMinus _ _ hQneg₀ hQneg₁
  obtain ⟨hβp,hTp,Bp,ep,hBp⟩ :=
    finiteNeck_certifiedCapAttachment hj₀ hj₁ P C hP false input u.atInput hr
      hPlus hWeightPlus.2 hSpecPlus _ _ hQpos₀ hQpos₁
  let Ft := C.transport
  have hPlanesT : P.reference.planes = cobordismFixedBoundaryTracePlanes j₀ j₁ u.map
      (continuationRetainedCertFrameSphereProduct u.map Ft).frame u.atLower u.atUpper := by
    unfold F at hPlanes
    rw [C.frame_eq_transport] at hPlanes
    exact hPlanes
  have hLag (b : Bool) (s : ℝ) : (modelSymplecticForm u.map).IsLagrangian (P.reference.planes b s) := by
    rw [hPlanesT]
    cases b
    · exact trace_lagrangian u.map Ft j₀ hj₀ (stripParameter s,chordStart) _
        (u.atLower (stripParameter s)).choose_spec
    · exact trace_lagrangian u.map Ft j₁ hj₁ (stripParameter s,chordFinish) _
        (u.atUpper (stripParameter s)).choose_spec
  have hQLag (d b : Bool) : (modelSymplecticForm u.map).IsLagrangian (End d b).range := by
    rw [hQrange]
    unfold F
    rw [C.frame_eq_transport]
    cases b
    · exact trace_lagrangian u.map Ft j₀ hj₀ (face d,chordStart) _ (u.atLower (face d)).choose_spec
    · exact trace_lagrangian u.map Ft j₁ hj₁ (face d,chordFinish) _ (u.atUpper (face d)).choose_spec
  obtain ⟨J,_,hComp,hJs,hJ⟩ := P.finiteNeck_original_square_principal C hP
  have hBs (p : Bool) : ContDiffOn ℝ ∞ (β p) Width := by
    cases p
    · exact hβm
    exact hβp
  have hTs (p : Bool) : ∃ B ≥ 0, ∀ᶠ s in tail p, ∀ t ∈ Width,
      ‖P.reference.background (s,t) - β p t‖ ≤ B * Real.exp (-r * |s|) := by
    cases p
    · exact hTm
    exact hTp
  let Att : ∀ p : Bool, NormalizedEndAttachment δ (End p false).range (End p true).range
      (fun t ↦ P.principal (p₀, β p t,0))
      (fun t ↦ fderiv ℝ (fun x : Fibre ↦ P.zeroth (p₀, β p t,x)) 0) := by
    intro p
    cases p
    · exact Bm
    exact Bp
  let g (d : Bool) := based (Att d)
  have hσ (d : Bool) (t : ℝ) (ht : t ∈ Width) (v w : Fibre) :
      modelSymplecticForm u.map (g d t v) (g d t w) = modelSymplecticForm u.map v w := by
    cases d
    · exact flow_preserves u.map Ft output chordStart Bm em u.atOutput hBm t ht v w
    exact flow_preserves u.map Ft input chordFinish Bp ep u.atInput hBp t ht v w
  let Jp (d : Bool) (t : ℝ) := P.principal (p₀, β d t, (0 : Fibre))
  let Zp (d : Bool) (t : ℝ) := fderiv ℝ (fun x : Fibre ↦ P.zeroth (p₀, β d t, x)) 0
  have he (d : Bool) : ContDiffOn ℝ ∞ (Jp d) Width ∧
      (∃ B ≥ 0, ∀ᶠ s in tail d, ∀ t ∈ Width,
        ‖P.statePrincipal (s,t) - Jp d t‖ + ‖P.statePotential (s,t) - Zp d t‖ ≤ B * Real.exp (-r * |s|)) := by
    obtain ⟨B,hB,hT⟩ := hTs d
    have h := P.exactTimeReference d (β d) (hBs d)
      (cobordismFixedBoundary_exponentialMatrixRate_tendsto hr d) hB hT
    exact ⟨h.1,h.2.2.1⟩
  have hFace (d : Bool) (t : ℝ) (ht : t ∈ Width) (v : Fibre) :
      Jp d t v = J (face d,chordParameter t) v := by
    obtain ⟨B,_,hB⟩ := (he d).2
    have hBr := (cobordismFixedBoundary_exponentialMatrixRate_tendsto hr d).const_mul B
    rw [mul_zero] at hBr
    have ha : Tendsto (fun s : ℝ ↦ P.statePrincipal (s,t)) (tail d) (𝓝 (Jp d t)) :=
      tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hB.mono fun s h ↦ le_trans (le_add_of_nonneg_right (norm_nonneg
          (P.statePotential (s,t) - Zp d t))) (h t ht)) hBr)
    have hc : Continuous (fun q ↦ (J q).toLinearMap.toContinuousLinearMap) :=
      AlmostComplexStructure.continuous_iff.mp J.continuous
    have hd : Tendsto stripParameter (tail d) (𝓝 (face d)) := by
      cases d
      · exact stripParameter_tendsto_atBot
      exact stripParameter_tendsto_atTop
    have hb : Tendsto (fun s : ℝ ↦ (J (stripParameter s,chordParameter t)).toLinearMap.toContinuousLinearMap)
        (tail d) (𝓝 (J (face d,chordParameter t)).toLinearMap.toContinuousLinearMap) :=
      hc.continuousAt.tendsto.comp (hd.prodMk_nhds tendsto_const_nhds)
    let _ : (tail d).NeBot := by
      cases d
      · change (atBot : Filter ℝ).NeBot
        infer_instance
      · change (atTop : Filter ℝ).NeBot
        infer_instance
    have heq := tendsto_nhds_unique_of_eventuallyEq ha hb (Eventually.of_forall fun s ↦ hJ (s,t) ht)
    exact DFunLike.congr_fun heq v
  obtain ⟨M,hM,hLit⟩ := P.exists_exactStateOperator
  have hi := index_of_attachments (modelSymplecticForm u.map) J hComp
    (CompactEndGauge.round u.map) (round_compatible u.map)
    P.reference.planes (fun d b ↦ (End d b).range) hLag hQLag
    Proj End hProj hPexact (fun _ _ ↦ rfl) hPi hQi hr hRate hJs
    P.statePrincipal P.statePotential P.statePrincipal_smooth.continuousOn
    P.statePotential_smooth.continuousOn
    (fun z hz v ↦ DFunLike.congr_fun (hJ z hz) v) Jp Zp (fun d ↦ (he d).1)
    hFace (fun d ↦ (he d).2) M hM hWeightPlus.1.le Att hσ
  rw [round_matrix,hLit] at hi
  obtain ⟨hF,hF',hk,hP',hQ',hT,Y,Z,hY,hZ,_,hZi,hSm,hYr⟩ := hi
  refine ⟨hF,Ft,P.reference.planes,g,fun d b ↦ (End d b).range,u.atLower,u.atUpper,
    ⟨?_,?_⟩,⟨fun d ↦ based_zero (Att d),fun d ↦ based_smooth (Att d),
      fun d ↦ based_inv_smooth (Att d),hσ⟩,?_,?_,
    hF',hk,hP',hQ',hT,Y,Z,r,hr,hY,hZ,hZi,hSm,hYr⟩
  · intro s
    rw [hPlanesT]
    change ((mfderiv I₀ Model j₀ (u.atLower (stripParameter s)).choose).range.comap
      (Ft.tangentFromModel (stripParameter s,chordStart)).toLinearMap).map _ = _
    apply Submodule.map_comap_eq_self
    intro x _
    exact (Ft.tangentFromModel (stripParameter s,chordStart)).surjective x
  · intro s
    rw [hPlanesT]
    change ((mfderiv I₁ Model j₁ (u.atUpper (stripParameter s)).choose).range.comap
      (Ft.tangentFromModel (stripParameter s,chordFinish)).toLinearMap).map _ = _
    apply Submodule.map_comap_eq_self
    intro x _
    exact (Ft.tangentFromModel (stripParameter s,chordFinish)).surjective x
  · intro d
    cases d
    · exact based_actual_flow u.map Ft output chordStart Bm em hBm
    exact based_actual_flow u.map Ft input chordFinish Bp ep hBp
  · intro d b
    cases b
    · have h := hT₀ d
      unfold F at h
      rw [C.frame_eq_transport] at h
      exact h
    · have h := hT₁ d
      unfold F at h
      rw [C.frame_eq_transport] at h
      exact h

/-- info: 'JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.finiteNeck_certified_hasIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteNeck_certified_hasIndex

end RetainedCompactSectionConstruction
end JainFirst.Pairwise.NativeRelativeContinuationSection
