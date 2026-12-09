module

public import JainFirst.Unconditional.ContinuationActualIndex.MovingChartSignedProjectorProducer
public import JainFirst.Unconditional.ContinuationActualIndex.RetainedMovingRotationCertificateBridge
public import JainFirst.Unconditional.ContinuationActualIndex.RetainedMovingHeldCompactFace
public import JainFirst.Unconditional.ContinuationActualIndex.RetainedMovingHeldStateNormalizedTraceIndex
public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHNormalizedAnalyticPacket
public import JainFirst.Unconditional.ContinuationActualIndex.ActualMovingMatrixTail
public import JainFirst.Unconditional.ContinuationActualIndex.StationaryPhysicalFirstJet
public import JainFirst.Unconditional.ContinuationActualIndex.ActualCompactSelectedGeometry
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmPointwiseTrace

/-!
# Original one-way state reduction with the actual trace witnesses

This refines the proof of `retainedMovingK_stateIndex_of_originalSelectedSpectra`
without replacing its selected chart. That proof computes the actual smooth
trace projections and their signed limiting planes, but its final conclusion
discards them. Keeping those witnesses allows the relative-index theorem to
compare the original two operators, rather than asking for an analytic
index-difference certificate as an additional hypothesis.

The original positive weight, full chords, retained tube, physical section and
fixed-parameter derivative are unchanged. The normalized zero-weight operator
is only an internal Fredholm comparison. Its index is proved here.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2 GraphTrace
  Native.StripAnalysis StripGluing
  JainFirst.Pairwise.NativeSelectedContinuationFredholm
  JainFirst.Pairwise.NativeSelectedContinuationSection
  JainFirst.Unconditional.ContinuationActualIndex JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationEndJets

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {D Z : Type} [Fintype D]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => ChordInterval × ChordInterval
local notation "face" d:max => ite (d = true) chordFinish chordStart
local notation "edge" b:max => ite (b = true) (1 : ℝ) 0
local notation "tail" d:max => ite (d = true) (atTop : Filter ℝ) atBot
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "mid" => stripTransportMidpoint
local notation "ωE" => NativeCylindricalEdgeFirst.edgeForm D

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- Derive the normalized state packet and its actual signed end-plane
readback from the original selected spectra and physical chart. No
Fredholm property, index identity, trace projection or analytic loop is
an input. The supplied physical tube and trace certificates retain their
original geometric meaning. -/
theorem retainedK_normalizedState_of_originalSelectedSpectra
    {R : ℝ} (hR : 0 < R) (W : NativeCylindricalTestWindow hR) (forward : Bool)
    (A : StripData ωE) {O K : Set Target}
    (family : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
    (hω : (ωE).IsNondegenerate) (hZero : ∀ t y, A.hamiltonian (t,y) = 0)
    (a₀ : HilbertParameters)
    {lo hi : ChordInterval → Set Target} {input output : C(ChordInterval,Target)}
    (u : ContinuationStrip (family.data a₀) lo hi input output)
    {j₀ : SmoothEmbedding I₀ Model ∞ N₀ Target} {j₁ : SmoothEmbedding I₁ Model ∞ N₁ Target}
    (F : CobordismFixedBoundaryAmbientFrame incl (planarGaugePullbackCenter W forward u.map))
    (hRotation : MovingFrameRotationData (planarGaugePullbackCenter W forward u.map) F)
    (T : CobordismFixedBoundaryCompactTube incl j₀ j₁ (planarGaugePullbackCenter W forward u.map) F.matrix)
    (c : C(ChordInterval,ℝ)) (hc : ∀ s, c (stripParameter s) = continuationBoundedLength 1 s)
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (hEnd : ContinuationStripFullEndJets u δ) (S : SpatialStripTube Model (M := Target) δ planes)
    {Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := Fibre) 4}
    {L : StripW1p δ planes 4 →L[ℝ] StripLp (E := Fibre) 4}
    (C : ContinuationSectionCoefficients (Z := Z) S family a₀ Ψ L)
    (hrT : S.radius ≤ T.radius)
    (hTube : ∀ a w, S.compactTube (a,w) =
      planarGaugeMotion W (taperedGaugeClock forward a) (T.tube (a,w))) :
    let v := planarGaugePullbackCenter W forward u.map
    let χ := compactContinuationPhysicalFeature forward c (cobordismFixedBoundaryFeature incl v F.matrix)
    let B (a : ChordInterval) (b : Bool) : BraneData Model Target :=
      if b = true then (cobordismFixedBoundary_embeddingBrane j₁).continuationGaugeImage
        (planarGaugeDiffeomorph W (taperedGaugeClock forward (a,chordFinish)))
      else (cobordismFixedBoundary_embeddingBrane j₀).continuationGaugeImage
        (planarGaugeDiffeomorph W (taperedGaugeClock forward (a,chordStart)))
    ∀ (hv₀ : ∀ s, v (s,chordStart) ∈ range j₀) (hv₁ : ∀ s, v (s,chordFinish) ∈ range j₁),
    planes = cobordismFixedBoundaryTracePlanes j₀ j₁ v F.frame hv₀ hv₁ →
    (∀ a b, hω.IsLagrangianEmbedding (B a b).model (B a b).embedding) →
    (∀ b s, stripMap (S.map 0) (s,edge b) ∈ (B (stripParameter s) b).support) →
    (∀ b s w, S.frame 0 (s,edge b) w ∈ planes b s ↔
      (B (stripParameter s) b).TangentAt (stripMap (S.map 0) (s,edge b)) w) →
    ∀ (g : ∀ d : Bool, Chord A (B (face d) false).support (B (face d) true).support),
    (∀ d t, u.map (face d,t) = (g d).val t) →
    ∀ (gap : Bool → ℝ), (∀ d, AdmissibleWeight δ (gap d)) →
    (∀ d, EndSpectralRealization A (B (face d) false) (B (face d) true) (fun _ x ↦ x) (g d) (gap d)) →
    let x (d : Bool) := u.map (face d,chordStart)
    let κ (d : Bool) := movingBoundaryClock forward (face d)
    let gain (d : Bool) := κ d * selectedPlanarProfileDerivative W
      (planarGaugeMotion W (-κ d) (x d)).1.1
    let p₀ : Square := (mid,mid)
    let J₀ := ((ContinuationData.ofStripData A).targetStructure (χ p₀).1 (u.map p₀)).transport
      (retainedMovingPhysicalVerticalFrame W forward u.map F p₀).symm.toLinearEquiv
    ∃ Q : Bool → Bool → Submodule ℝ Fibre,
      Nonempty (FiniteHNormalizedAnalyticPacket δ planes Q gain
        (hω.symplecticFormAt (v p₀)) J₀ L) ∧
      ∀ d b w, w ∈ continuationIndexNormalizedEndPlanes Q gain d b ↔
        (B (face d) b).TangentAt (x d)
          (retainedMovingPhysicalVerticalFrame W forward u.map F (face d,chordStart) w) := by
  intro v χ B hv₀ hv₁ hPlanes hBraneLag hSupport hTrace g hChord gap hWeight hSpectra x κ gain p₀ J₀
  obtain ⟨T₀,T₁,Td,hT₀,hT₁,hTd,hMat⟩ := movingFrameRotationData_readMixedStageMatrix v F hRotation
  have hg (d : Bool) (t : ChordInterval) : (g d).val t = x d := by
    have h := (hSpectra d).1 (t : ℝ) t.property
    rw [show chordParameter (t : ℝ) = t from projIcc_of_mem zero_le_one t.property] at h
    exact h.trans (hChord d chordStart).symm
  have hStat (d : Bool) (t : ChordInterval) : u.map (face d,t) = x d :=
    (hChord d t).trans (hg d t)
  let gSigned (d : Bool) :
      Chord (if d = true then A else A) (B (face d) false).support (B (face d) true).support :=
    (show A = (if d = true then A else A) by cases d <;> rfl) ▸ g d
  have hChordSigned (d : Bool) (t : ChordInterval) : u.map (face d,t) = (gSigned d).val t := by
    cases d
    · exact hChord false t
    · exact hChord true t
  have hSpectraSigned (d : Bool) : EndSpectralRealization (if d = true then A else A)
      (B (face d) false) (B (face d) true) (fun _ y ↦ y) (gSigned d) (gap d) := by
    cases d
    · exact hSpectra false
    · exact hSpectra true
  let ψ (d : Bool) := extChartPartialDiffeomorph Model ∞ (x d)
  have hψ (d : Bool) : x d ∈ (ψ d).source :=
    (mem_extChartPartialDiffeomorph_source Model ∞ _).2 BoundarylessManifold.isInteriorPoint
  obtain ⟨r,hr,hδr,hPlus,hMinus,Proj,ProjEnd,hProj,hPrange,hQrange,hPi,hQi,hProjRate,
      hNorm,hSmooth,hδ,hGap,hSpectrum⟩ :=
    exists_retainedMovingChart_signedEndProjectors W forward u hEnd j₀ j₁ F hRotation planes ψ hψ
      hv₀ hv₁ hPlanes gSigned hChordSigned gap hWeight hSpectraSigned T₀ T₁ Td hTd hMat
  let Q (d b : Bool) := (ProjEnd d b).range
  let Jspec := fun d t ↦ retainedMovingHeldStationaryStructure W forward d A u.map F t
  let Qn := continuationIndexNormalizedEndPlanes Q gain
  let σ := hω.symplecticFormAt (v p₀)
  have hJets (d : Bool) : ContinuationEndJetsAt u (!d) (g d).val r := by
    cases d
    · have hMap : (g false).val = output :=
        ContinuousMap.ext fun t ↦ (hChord false t).symm.trans (u.atOutput t)
      rw [hMap]
      exact hMinus
    · have hMap : (g true).val = input :=
        ContinuousMap.ext fun t ↦ (hChord true t).symm.trans (u.atInput t)
      rw [hMap]
      exact hPlus
  have hRaw (d : Bool) : ∃ B ≥ (0 : ℝ), ∀ᶠ s in tail d, ∀ t ∈ Width,
      ‖incl (stripMap u.map (s,t)) - incl (x d)‖ +
        ‖fderivWithin ℝ (incl ∘ stripMap u.map) Floer.closedStrip (s,t)‖ ≤ B * Real.exp (-r * |s|) := by
    obtain ⟨C₀,hC₀,h⟩ := ContinuationEndJetsAt.stationaryPhysicalFirstJet u d (g d).val
      (hJets d) (x d) (hg d) incl (incl).contMDiff
    exact ⟨C₀,hC₀.le,h.mono fun _ hs t ht ↦ (hs t ht).2⟩
  have hMatrix (d : Bool) : CobordismFixedBoundaryMatrixProfile F.matrix d
      (fun s ↦ Real.exp (-r * |s|)) :=
    retainedMovingRawFrame_tailMatrix_of_certifiedFactors W forward d u.map F (x d) (hStat d)
      hr T₀ T₁ Td hT₀ hT₁ hTd hMat
      (fun f hf ↦ ContinuationEndJetsAt.stationaryPhysicalFirstJet u d (g d).val (hJets d) (x d) (hg d) f hf)
  obtain ⟨J,hJ,hGeom,hJs⟩ := retainedMovingCompactPrincipal_geometry W forward hω
    (ContinuationData.ofStripData A) u.map u.smooth F T c hc T₀ T₁ Td hMat
  have hJ₀ : σ.Compatible J₀ := by
    change σ.Compatible
      (((ContinuationData.ofStripData A).targetStructure (χ p₀).1 (u.map p₀)).transport
        (retainedMovingPhysicalVerticalFrame W forward u.map F p₀).symm.toLinearEquiv)
    rw [← hGeom p₀]
    exact hJ p₀
  have hFace (d : Bool) (t : ℝ) (ht : t ∈ Width) :
      (J (face d,chordParameter t)).transport
        (continuationIndexFibreShearEquiv ((chordParameter t : ℝ)*gain d)).symm.toLinearEquiv =
          Jspec d t :=
    retainedMovingHeldCompactFace_normalized_eq_stationary hR W forward d A u.map F (hStat d)
      c hc J T₀ T₁ Td hTd hMat hGeom t ht
  have hSmoothSpec (d : Bool) :
      ContDiffOn ℝ ∞ (fun t ↦ (Jspec d t).toLinearMap.toContinuousLinearMap) Width := by
    cases d
    · exact hSmooth false
    · exact hSmooth true
  have hSpec : let _ : CompleteSpace Fibre := FiniteDimensional.completeSpace ℝ Fibre
      ∀ d a, |a| < gap d → TransverseChordPlanes (shiftGenerator (Jspec d) a) (Qn d false) (Qn d true) := by
    intro Cpl d a ha
    cases d
    · exact hSpectrum false a ha
    · exact hSpectrum true a ha
  have hLag (b : Bool) (s : ℝ) : σ.IsLagrangian (planes b s) := by
    let z : Point := (s,edge b)
    have hz : z ∈ Floer.closedStrip :=
      show edge b ∈ Width from by
        cases b
        · exact left_mem_Icc.mpr zero_le_one
        · exact right_mem_Icc.mpr zero_le_one
    have hAt := continuationActualForm_trace_of_selectedSide S hω (B (stripParameter s) b)
      (hBraneLag (stripParameter s) b) b s (hSupport b s) (hTrace b s)
    have hRead (w : Fibre) (hw : w ∈ ball 0 S.radius) :
        continuationPhysicalReadout W T.smoothReadout (stripMap χ z,w) = incl (S.tube (z,w)) :=
      continuationPhysicalReadout_eq_tube W forward F T c S hrT hTube z hw
    have hEq := retainedMovingPhysicalVerticalFrame_eq_originalTubeFrame_symm W forward u.map F T c S
      z hz hRead
    have hp := retainedMovingPhysicalVerticalFrame_form_of_exactMatrix W forward u.map F hω
      (stripParameter s,chordParameter (edge b)) T₀ T₁ Td hMat
    have hσ : continuationActualForm S hω z = σ := (hEq.2.2 hω).trans hp
    rw [hσ] at hAt
    exact hAt
  have hNormLag (d b : Bool) : σ.IsLagrangian (Qn d b) := by
    let bd := B (face d) b
    let e := retainedMovingPhysicalVerticalFrame W forward u.map F (face d,chordStart)
    have hx : x d ∈ bd.support := by
      cases b
      · change x d ∈ (B (face d) false).support
        have he : x d = (g d).val chordStart := by
          cases d
          · exact hChord false chordStart
          · exact hChord true chordStart
        rw [he]
        exact (g d).property.1
      · change x d ∈ (B (face d) true).support
        have he : (g d).val chordFinish = x d := by
          cases d
          · exact hg false chordFinish
          · exact hg true chordFinish
        rw [← he]
        exact (g d).property.2.1
    obtain ⟨y,hy⟩ := hx
    let f (z : Target) : TangentSpace Model z ≃L[ℝ] Fibre := e.symm
    have hT (w : TangentSpace Model (bd.embedding y)) :
        f (bd.embedding y) w ∈ Qn d b ↔ bd.TangentAt (bd.embedding y) w := by
      have H := hNorm d b (e.symm w)
      change e.symm w ∈ Qn d b ↔ bd.TangentAt (x d) (e (e.symm w)) at H
      rw [e.apply_symm_apply] at H
      exact H.trans (congrArg (fun z : Target ↦ bd.TangentAt z (show Fibre from w)) hy.symm).to_iff
    have H := isLagrangian_of_retainedBraneTrace hω bd y (hBraneLag (face d) b) (f (bd.embedding y)) (Qn d b) hT
    have Hx := (congrArg (fun z : Target ↦ ((hω.symplecticFormAt z).transport
      (f z).toLinearEquiv).IsLagrangian (Qn d b)) hy).mp H
    have hσ : (hω.symplecticFormAt (x d)).transport (f (x d)).toLinearEquiv = σ :=
      retainedMovingPhysicalVerticalFrame_form_of_exactMatrix W forward u.map F hω (face d,chordStart)
        T₀ T₁ Td hMat
    rw [hσ] at Hx
    exact Hx
  have hQLag (d b : Bool) : σ.IsLagrangian (Q d b) := by
    have hRecover : continuationIndexNormalizedPlanes (fun j (_ : ℝ) ↦ Qn d j)
        (-gain d) (-gain d) b 0 = Q d b := by
      apply Submodule.ext
      intro w
      change continuationIndexSplicedShear (-gain d) (-gain d) (0,edge b) w ∈ Qn d b ↔ w ∈ Q d b
      rw [continuationIndexSplicedShear_constGain]
      change continuationIndexFibreShear ((edge b)*gain d)
        (continuationIndexFibreShear ((edge b)*(-gain d)) w) ∈ Q d b ↔ w ∈ Q d b
      rw [mul_neg]
      have H := continuationIndexFibreShear_inverse (D := D) (-((edge b)*gain d)) w
      rw [neg_neg] at H
      rw [H]
    have hQ := continuationIndexSplicedShear_normalized_traceLagrangian hω (v p₀)
      (fun j _ ↦ Qn d j) (fun j _ ↦ hNormLag d j) (-gain d) (-gain d) b 0
    rwa [hRecover] at hQ
  let _ : Nonempty Target := ⟨x false⟩
  obtain ⟨U,hU,hiU,_,ρ,hρ,hleft⟩ :=
    (incl).exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  obtain ⟨hFred,hModel,hIndex,hPLag,hEndLag,hDisjoint,Y,YE,hY,hYE,hYi,hYEi,hYs,hYr⟩ :=
    retainedMovingHeldStateNormalizedTraceIndex_of_signedEndTests
      hR W forward family hω a₀ hZero hZero u hStat F T c hc
      S C ρ hU hρ (fun y _ ↦ hiU (mem_range_self y)) hleft hrT hTube hr hRaw hMatrix
      T₀ T₁ Td hTd hMat J J₀ hGeom hJ hJs hJ₀ Q hLag hQLag
      Proj ProjEnd hProj hPrange hQrange hPi hQi hProjRate Jspec
      hFace hSmoothSpec gap hδ hGap hSpec
  refine ⟨Q, ⟨?_⟩, hNorm⟩
  refine {
    r := r, r_pos := hr, weight_lt := hδr
    X := Proj, XE := ProjEnd, X_smooth := hProj, X_range := hPrange
    XE_range := hQrange, X_idem := hPi, XE_idem := hQi, X_rate := hProjRate
    Y := Y, YE := YE, Y_range := hY, YE_range := hYE
    Y_idem := hYi, YE_idem := hYEi, Y_smooth := hYs, Y_rate := hYr
    compatible := hJ₀, lag := hPLag, endLag := hEndLag, endDisjoint := hDisjoint
    restore := ?_, restoreEnd := ?_
    fredholm := hFred, modelFredholm := hModel, index_eq := hIndex }
  · intro b s
    apply Submodule.map_comap_eq_self
    intro w _
    refine ⟨continuationIndexSplicedShear (D := D) (-(gain false)) (-(gain true))
      (s,edge b) w, ?_⟩
    have hi := continuationIndexSplicedShear_inverse (D := D)
      (-(gain false)) (-(gain true)) (s,edge b) w
    simpa only [ContinuousLinearMap.coe_coe, neg_neg] using hi
  · intro d b
    apply Submodule.map_comap_eq_self
    intro w _
    refine ⟨continuationIndexFibreShear (D := D) (-((edge b) * gain d)) w, ?_⟩
    have hi := continuationIndexFibreShear_inverse (D := D) (-((edge b) * gain d)) w
    simpa only [ContinuousLinearMap.coe_coe, neg_neg] using hi

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedK_normalizedState_of_originalSelectedSpectra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedK_normalizedState_of_originalSelectedSpectra

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
