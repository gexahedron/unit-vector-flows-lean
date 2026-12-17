module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactOneEnd
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactChart
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompletedFredholm
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmTracePair
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmTraceEndpointReadout
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCommonDecayRate
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmPrincipalClosed

/-! Same-section Fredholmness at every literal compact continuation strip
with fixed embedded original branes and retained original spectral gaps.
Both end charts and the true compact interior are on the single checked
original weighted domain; no replacement derivative or weight. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2 Unconditional.ContinuationData Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => D → R²
local notation "A" => D → Vec3
local notation "Target" => D → UnitSphere
local notation "I" => sphereProductModel D
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "CompactFeatureBase" => CobordismFixedBoundaryFeatures Fibre A
local notation "Feature" => ℝ × CompactFeatureBase
local notation "Jet" => Feature × (Point →L[ℝ] Feature)

local instance fredholmCompactActualCompactOneEndBaseNormedGroup : NormedAddCommGroup CompactFeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance fredholmCompactActualCompactOneEndBaseNormedSpace : NormedSpace ℝ CompactFeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance fredholmCompactActualCompactOneEndFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance fredholmCompactActualCompactOneEndJetDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance fredholmCompactActualCompactOneEndJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

-- Use the same concrete normed feature-jet spaces as the retained producer,
-- so typeclass search does not unfold the dependent section repeatedly.
set_option synthInstance.maxHeartbeats 160000 in
local instance fredholmCompactActualContinuationEndFeatureJetFinite : FiniteDimensional ℝ Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact Module.Finite.prod

local instance fredholmCompactActualContinuationEndFeatureJetProper : ProperSpace Jet :=
  FiniteDimensional.proper ℝ Jet
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "Width" => Icc (0 : ℝ) 1
local notation "face" p => ite (p = true) chordFinish chordStart
local notation "tail" p => ite (p = true) (atTop : Filter ℝ) atBot
local notation "Sclosed" => Floer.closedStrip
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)} {D₀ : ContinuationData form} {Pminus Pplus : StripData form}
  {O K : Set (D → UnitSphere)}

/-- Fredholmness of the supplied original compact chart and literal derivative. -/
theorem actualCompactRetainedChart_isFredholm
    (hω : form.IsSymplectic) (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
    (a₀ : HilbertParameters) (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (hLag₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hLag₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (input : HamiltonianChord Pplus (range j₀) (range j₁))
    (output : HamiltonianChord Pminus (range j₀) (range j₁))
    (u : ContinuationStrip (family.data a₀) (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val)
    {δ gapPlus gapMinus : ℝ} (hWeightPlus : AdmissibleWeight δ gapPlus) (hWeightMinus : AdmissibleWeight δ gapMinus)
    (hSpecPlus : EndSpectralRealization Pplus (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow Pplus 0) input gapPlus)
    (hSpecMinus : EndSpectralRealization Pminus (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow Pminus 0) output gapMinus)
    (hEnd : ContinuationStripFullEndJets u δ)
    {planes : Bool → ℝ → Submodule ℝ Fibre} (S : SpatialStripTube I (M := Target) δ planes)
    {Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := Fibre) 4}
    {L : StripW1p δ planes 4 →L[ℝ] StripLp (E := Fibre) 4}
    (C : ContinuationSectionCoefficients (Z := Jet) S family a₀ Ψ L)
    (Ft : StripProductTransport u.map)
    (hCert : ∀ k, SphereStripCertifiedTails (stripSphereCoordinate u.map k) (Ft.coords k).matrix)
    (T : CobordismFixedBoundaryCompactTube incl j₀ j₁ u.map
      (continuationRetainedCertFrameSphereProduct u.map Ft).matrix)
    (l : C(ChordInterval,ℝ)) (hl : ∀ s, l (stripParameter s) = continuationBoundedLength 1 s)
    (hSides : ∀ b ∈ S.region, ∀ s, S.map b (stripParameter s,chordStart) ∈ range j₀ ∧
      S.map b (stripParameter s,chordFinish) ∈ range j₁)
    (hSide₀ : ∀ b ∈ S.core, ∀ s v, S.frame b (s,0) v ∈ planes false s ↔
      (cobordismFixedBoundary_embeddingBrane j₀).TangentAt (stripMap (S.map b) (s,0)) v)
    (hSide₁ : ∀ b ∈ S.core, ∀ s v, S.frame b (s,1) v ∈ planes true s ↔
      (cobordismFixedBoundary_embeddingBrane j₁).TangentAt (stripMap (S.map b) (s,1)) v) :
    let F := continuationRetainedCertFrameSphereProduct u.map Ft
    let ell : C(Square, ℝ) := ⟨l ∘ Prod.fst,l.continuous.comp continuous_fst⟩
    let χ := stripMap (ell.prodMk (cobordismFixedBoundaryFeature incl u.map F.matrix))
    planes = cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper →
    (∀ z ∈ Sclosed, C.background z = (χ z, fderivWithin ℝ χ Sclosed z)) →
    (∀ z ∈ Sclosed, ∀ x ∈ ball (0 : Fibre) S.radius, T.smoothReadout ((χ z).2,x) = incl (S.tube (z,x))) →
    L.IsFredholm := by
  dsimp only
  intro hPlanes hbg hRead
  obtain ⟨r,hr,_,hPlus,hMinus⟩ := continuationCommonDecayRate_of_fullEndJets hEnd
  let F := continuationRetainedCertFrameSphereProduct u.map Ft
  let β (p : Bool) := closedFrozenFeatureJet (compactContinuationFrozenFeature incl u.map F.matrix (!p))
  let ell : C(Square, ℝ) := ⟨l ∘ Prod.fst,l.continuous.comp continuous_fst⟩
  let χ := stripMap (ell.prodMk (cobordismFixedBoundaryFeature incl u.map F.matrix))
  let q (p : Feature × Fibre) := T.smoothReadout (p.1.2,p.2)
  let lower := cobordismFixedBoundary_embeddingBrane j₀
  let upper := cobordismFixedBoundary_embeddingBrane j₁
  have hStart : chordParameter (0 : ℝ) = chordStart :=
    projIcc_of_mem zero_le_one chordStart.property
  have hFinish : chordParameter (1 : ℝ) = chordFinish :=
    projIcc_of_mem zero_le_one chordFinish.property
  have hLag (b : Bool) (s : ℝ) :
      (continuationActualForm S hω.isNondegenerate (s, if b = true then (1 : ℝ) else 0)).IsLagrangian (planes b s) := by
    cases b
    · have hAt : stripMap (S.map 0) (s,0) ∈ lower.support := by
        change S.map 0 (stripParameter s,chordParameter 0) ∈ range j₀
        rw [hStart]
        exact (hSides 0 S.zero_mem_region s).1
      exact continuationActualForm_trace_of_selectedSide S hω.isNondegenerate lower hLag₀ false s hAt
        (hSide₀ 0 S.zero_mem_core s)
    · have hAt : stripMap (S.map 0) (s,1) ∈ upper.support := by
        change S.map 0 (stripParameter s,chordParameter 1) ∈ range j₁
        rw [hFinish]
        exact (hSides 0 S.zero_mem_region s).2
      exact continuationActualForm_trace_of_selectedSide S hω.isNondegenerate upper hLag₁ true s hAt
        (hSide₁ 0 S.zero_mem_core s)
  have hAmbient (p : Bool) :
      ContDiffOn ℝ ∞ (fun z : Point ↦ incl (u.map (face p,chordParameter z.2))) Sclosed ∧
      FullChordJet (incl ∘ stripMap u.map) (fun z : Point ↦ incl (u.map (face p,chordParameter z.2))) (tail p)
        (fun s ↦ Real.exp (-r * |s|)) := by
    cases p
    · let g (z : Point) := output.val (chordParameter z.2)
      have hg : ContMDiffOn 𝓘(ℝ,Point) I ∞ g Sclosed :=
        output.property.2.2.1.comp contDiff_snd.contMDiff.contMDiffOn (fun _ h ↦ h)
      have hs : ContDiffOn ℝ ∞ (incl ∘ g) Sclosed := ((incl).contMDiff.comp_contMDiffOn hg).contDiffOn
      have he : (fun z : Point ↦ incl (u.map (face false,chordParameter z.2))) = incl ∘ g :=
        funext fun z ↦ congrArg incl (u.atOutput (chordParameter z.2))
      rw [he]
      exact ⟨hs,fullChordJet_of_endJets u true output.val hMinus incl (incl).contMDiff hs⟩
    · let g (z : Point) := input.val (chordParameter z.2)
      have hg : ContMDiffOn 𝓘(ℝ,Point) I ∞ g Sclosed :=
        input.property.2.2.1.comp contDiff_snd.contMDiff.contMDiffOn (fun _ h ↦ h)
      have hs : ContDiffOn ℝ ∞ (incl ∘ g) Sclosed := ((incl).contMDiff.comp_contMDiffOn hg).contDiffOn
      have he : (fun z : Point ↦ incl (u.map (face true,chordParameter z.2))) = incl ∘ g :=
        funext fun z ↦ congrArg incl (u.atInput (chordParameter z.2))
      rw [he]
      exact ⟨hs,fullChordJet_of_endJets u false input.val hPlus incl (incl).contMDiff hs⟩
  have hMatrices (p : Bool) :
      ContDiffOn ℝ ∞ (fun z : Point ↦ F.matrix (face p,chordParameter z.2)) Sclosed ∧
      FullChordJet (stripMap F.matrix) (fun z : Point ↦ F.matrix (face p,chordParameter z.2)) (tail p)
        (fun s ↦ Real.exp (-r * |s|)) := by
    cases p
    · have hg : ContMDiffOn 𝓘(ℝ,Point) I ∞ (fun z : Point ↦ output.val (chordParameter z.2)) Sclosed :=
        output.property.2.2.1.comp contDiff_snd.contMDiff.contMDiffOn (fun _ h ↦ h)
      exact (compactRetainedFrameJet_of_nativeEnd u true output.val hMinus hg u.atOutput Ft hCert)
    · have hg : ContMDiffOn 𝓘(ℝ,Point) I ∞ (fun z : Point ↦ input.val (chordParameter z.2)) Sclosed :=
        input.property.2.2.1.comp contDiff_snd.contMDiff.contMDiffOn (fun _ h ↦ h)
      exact (compactRetainedFrameJet_of_nativeEnd u false input.val hPlus hg u.atInput Ft hCert)
  obtain ⟨P,Q,hP,hPrange,hPi,hQrange,hQi,hRate⟩ :=
    exists_continuationActualTracePair incl j₀ j₁ u.map F u.atLower u.atUpper u.smooth
      (fun p ↦ (hAmbient p).1) (fun p ↦ (hMatrices p).1) (fun p ↦ (hAmbient p).2) (fun p ↦ (hMatrices p).2)
  have hPexact (b : Bool) (s : ℝ) : (P b s).range = planes b s := (hPrange b s).trans
    (congrArg (fun q : Bool → ℝ → Submodule ℝ Fibre ↦ q b s) hPlanes.symm)
  have hT₀ (p : Bool) (w : Fibre) : w ∈ (Q p false).range ↔
      lower.TangentAt (u.map (face p,chordStart)) (F.frame (face p,chordStart) w) :=
    terminalRange_iff_originalEmbeddedTangent j₀ _ _ (u.atLower (face p)).choose_spec _ _ (hQrange p false) w
  have hT₁ (p : Bool) (w : Fibre) : w ∈ (Q p true).range ↔
      upper.TangentAt (u.map (face p,chordFinish)) (F.frame (face p,chordFinish) w) :=
    terminalRange_iff_originalEmbeddedTangent j₁ _ _ (u.atUpper (face p)).choose_spec _ _ (hQrange p true) w
  let _ : Nonempty Target := ⟨u.map (chordStart,chordStart)⟩
  obtain ⟨U,hU,hiU,_,norm,hN,hleft⟩ := (incl).exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  let ψMinus := extChartPartialDiffeomorph I ∞ (output.val chordStart)
  let ψPlus := extChartPartialDiffeomorph I ∞ (input.val chordStart)
  have hψMinus : output.val chordStart ∈ ψMinus.source :=
    (mem_extChartPartialDiffeomorph_source I ∞ _).2 BoundarylessManifold.isInteriorPoint
  have hψPlus : input.val chordStart ∈ ψPlus.source :=
    (mem_extChartPartialDiffeomorph_source I ∞ _).2 BoundarylessManifold.isInteriorPoint
  have hQneg₀ (w : Fibre) : w ∈ (Q false false).range ↔ lower.TangentAt (output.val (chordParameter 0))
      (F.frame (chordStart,chordParameter 0) w) := by
    rw [hStart]
    exact (hT₀ false w).trans
      (congrArg (fun y : Target ↦ lower.TangentAt y (show Fibre from F.frame (chordStart,chordStart) w))
        (u.atOutput chordStart)).to_iff
  have hQneg₁ (w : Fibre) : w ∈ (Q false true).range ↔ upper.TangentAt (output.val (chordParameter 1))
      (F.frame (chordStart,chordParameter 1) w) := by
    rw [hFinish]
    exact (hT₁ false w).trans
      (congrArg (fun y : Target ↦ upper.TangentAt y (show Fibre from F.frame (chordStart,chordFinish) w))
        (u.atOutput chordFinish)).to_iff
  have hQpos₀ (w : Fibre) : w ∈ (Q true false).range ↔ lower.TangentAt (input.val (chordParameter 0))
      (F.frame (chordFinish,chordParameter 0) w) := by
    rw [hStart]
    exact (hT₀ true w).trans
      (congrArg (fun y : Target ↦ lower.TangentAt y (show Fibre from F.frame (chordFinish,chordStart) w))
        (u.atInput chordStart)).to_iff
  have hQpos₁ (w : Fibre) : w ∈ (Q true true).range ↔ upper.TangentAt (input.val (chordParameter 1))
      (F.frame (chordFinish,chordParameter 1) w) := by
    rw [hFinish]
    exact (hT₁ true w).trans
      (congrArg (fun y : Target ↦ upper.TangentAt y (show Fibre from F.frame (chordFinish,chordFinish) w))
        (u.atInput chordFinish)).to_iff
  have hNeg : CompactRetainedEnd.SignedResult C false r (Q false false).range (Q false true).range (β false) :=
    exactCompactOneEnd hω C j₀ j₁ u Ft hCert T l hl true rfl output u.atOutput hr hMinus
    lower upper hLag₀ hLag₁ (by rw [hStart]; change output.val chordStart ∈ range j₀; exact output.property.1)
    (by rw [hFinish]; change output.val chordFinish ∈ range j₁; exact output.property.2.1) hWeightMinus.2 hSpecMinus norm hU hN
    (fun _ _ ↦ hiU (mem_range_self _)) hleft ψMinus hψMinus _ _ hQneg₀ hQneg₁ hbg hRead
  have hPos : CompactRetainedEnd.SignedResult C true r (Q true false).range (Q true true).range (β true) :=
    exactCompactOneEnd hω C j₀ j₁ u Ft hCert T l hl false rfl input u.atInput hr hPlus
    lower upper hLag₀ hLag₁ (by rw [hStart]; change input.val chordStart ∈ range j₀; exact input.property.1)
    (by rw [hFinish]; change input.val chordFinish ∈ range j₁; exact input.property.2.1) hWeightPlus.2 hSpecPlus norm hU hN
    (fun _ _ ↦ hiU (mem_range_self _)) hleft ψPlus hψPlus _ _ hQpos₀ hQpos₁ hbg hRead
  have hgMinus : ContMDiffOn 𝓘(ℝ,Point) I ∞ (fun z : Point ↦ output.val (chordParameter z.2)) Sclosed :=
    output.property.2.2.1.comp contDiff_snd.contMDiff.contMDiffOn (fun _ h ↦ h)
  have hχ : ContDiffOn ℝ ∞ χ Sclosed :=
    (compactRetainedEndFeatureData_of_frameJet u F l hl true output.val hMinus hgMinus
      u.atOutput (hMatrices false).1 (hMatrices false).2).actual_smooth
  have hq : ContDiff ℝ ∞ q := (compactFrozenReadoutGeometry incl j₀ j₁ u.map F T true).1
  have hJp := C.statePrincipal_eq_native_on_closedStrip S family a₀ incl χ hχ q hq hRead
  have hBs (p : Bool) : ContDiffOn ℝ ∞ (β p) Width := by
    cases p
    · exact hNeg.1
    · exact hPos.1
  have hTs (p : Bool) : ∃ B ≥ 0, ∀ᶠ s in tail p, ∀ t ∈ Width,
      ‖C.background (s,t) - β p t‖ ≤ B * Real.exp (-r * |s|) := by
    cases p
    · exact hNeg.2.1
    · exact hPos.2.1
  have hEnds (p : Bool) : Nonempty (NormalizedEndAttachment δ (Q p false).range (Q p true).range
      (fun t ↦ C.principal (a₀, β p t,0)) (fun t ↦ fderiv ℝ (fun x : Fibre ↦ C.zeroth (a₀, β p t,x)) 0)) := by
    cases p
    · exact hNeg.2.2
    · exact hPos.2.2
  classical
  exact C.completedDerivative_isFredholm_of_actualNormalizedEnds hω.isNondegenerate hWeightPlus.1.le hr hJp hLag
    β hBs hTs P Q hP hPexact hPi hQi hRate (fun p ↦ Classical.choice (hEnds p))

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationFredholm.actualCompactRetainedChart_isFredholm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actualCompactRetainedChart_isFredholm

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
