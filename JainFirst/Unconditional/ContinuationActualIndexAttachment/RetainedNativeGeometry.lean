module

public import JainFirst.Pairwise.NativeSelectedContinuationRegularityData
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsMovingActual
public import JainFirst.Pairwise.NativeSelectedContinuationUniversalReadout
public import JainFirst.Pairwise.NativeSelectedContinuationUniversal

/-!
# Retain the physical geometry of the same original native chart

This additive strengthening follows the maintained moving regularity
producer and retains its exact F/T/c/Raw/planes/gauge/background/readout
witnesses with the very same constructed RetainedNativeChart. Its physical
section, actual derivatives, onto joint operator, full ends and traces,
zero-neighbourhoods and native zero homeomorphism are unchanged.

This does not attach geometry to an arbitrary erased chart. A selector must
retain this predicate with the chosen chart before forgetting its extra
witnesses; an existing choice from the weaker record cannot be upgraded by
inspecting the proof that originally established existence.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
open _root_.JainFirst.Unconditional.ContinuationData _root_.JainFirst.Unconditional.ContinuationEndJets
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Pairwise.NativeSelectedContinuationSection JainFirst.Pairwise.NativeSelectedContinuationFredholm
  JainFirst.Pairwise.NativeSelectedContinuationZeroCharts JainFirst.Pairwise.NativeSelectedContinuationUniversal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "MoverTarget[" n "]" => CobordismFixedBoundaryAmbient (n → UnitSphere)
local notation "Target" => MoverTarget[D]
local notation "MoverModel[" n "]" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel n))
local notation "I" => MoverModel[D]
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "Base" => CobordismFixedBoundaryFeatures Fibre A
local notation "Feature" => Point × (ℝ × Base)
local notation "Jet" => Feature × (Point →L[ℝ] Feature)
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local instance retainedGeometryBaseNormedGroup : NormedAddCommGroup Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance retainedGeometryBaseNormedSpace : NormedSpace ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance retainedGeometryFeatureNormedSpace : NormedSpace ℝ Feature :=
  Prod.normedSpace
local instance retainedGeometryFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance retainedGeometryJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

local instance retainedGeometryFeatureComplete : CompleteSpace Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  exact FiniteDimensional.completeSpace ℝ Feature

local instance retainedGeometryJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet


variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

variable {form : SmoothTwoForm MoverModel[D] MoverTarget[D]} {D₀ : ContinuationData form} {Pminus Pplus : StripData form}
  {O K : Set MoverTarget[D]}


local notation "LowerOf[" j₀ "]" => movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀) chordStart
local notation "UpperOf[" j₁ "]" => movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁) chordFinish

/-- The actual compact physical geometry for the displayed chart and
supplied centre. Every tube, coefficient and frame equality refers to C's
literal state data; no Fredholm index or chart-conjugacy equation is a field. -/
def RetainedNativeMovingGeometry
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (K₀ : Set ((UnitSphere × UnitSphere) × (D → UnitSphere)))
    {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K}
    {δ : ℝ} {input output : C(ChordInterval, Target)}
    (centre : C(Square, Target))
    (C : RetainedNativeChart (Z := Jet) family δ
      (fun t ↦ cobordismFixedBoundaryLower
        (NativeCylindricalSelectedComparison.movingProfile W forward t) K₀)
      (fun _ ↦ range j₁) (LowerOf[j₀]) (UpperOf[j₁]) input output) : Prop :=
    let v := planarGaugePullbackCenter W forward centre
    ∃ (F : CobordismFixedBoundaryAmbientFrame incl v)
      (T : CobordismFixedBoundaryCompactTube incl j₀ j₁ v F.matrix)
      (c : C(ChordInterval, ℝ))
      (Raw : SpatialStripTube I (M := Target) δ C.planes)
      (hv₀ : ∀ s, v (s,chordStart) ∈ range j₀)
      (hv₁ : ∀ s, v (s,chordFinish) ∈ range j₁),
      let χ := stripMap (compactContinuationPhysicalFeature forward c
        (cobordismFixedBoundaryFeature incl v F.matrix))
      C.planes = cobordismFixedBoundaryTracePlanes j₀ j₁ v F.frame hv₀ hv₁ ∧
      Raw.compactTube = T.tube ∧ Raw.radius ≤ T.radius ∧
      (∀ w a (h0 : (0 : Fibre) ∈ ball 0 Raw.radius),
        ((Raw.tube_frame w 0 h0).symm a : Fibre) =
          (F.frame (stripParameter w.1,chordParameter w.2) a : Fibre)) ∧
      C.tube = Raw.postcomposeContinuationGauge (taperedContinuationTubeGauge W forward) ∧
      C.tube.radius ≤ T.radius ∧
      (∀ q x, C.tube.compactTube (q,x) =
        planarGaugeMotion W (taperedGaugeClock forward q) (T.tube (q,x))) ∧
      (∀ s, c (stripParameter s) = continuationBoundedLength 1 s) ∧
      (∀ z ∈ Floer.closedStrip,
        C.coefficients.background z = (χ z,fderivWithin ℝ χ Floer.closedStrip z)) ∧
      (∀ z ∈ Floer.closedStrip, ∀ x ∈ ball (0 : Fibre) C.tube.radius,
        continuationPhysicalReadout W T.smoothReadout (χ z,x) = incl (C.tube.tube (z,x))) ∧
      MovingFrameRotationData v F

/-- The actual moving comparison gives one certified original atlas chart
at this exact native centre. The free visit is geometric support data of the
same admissible family; no surjectivity certificate is assumed. -/
theorem exists_actualMovingContinuation_retainedRegularChart_withGeometry
    (hω : form.IsSymplectic) (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
    (a₀ : HilbertParameters) (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (K₀ : Set ((UnitSphere × UnitSphere) × (D → UnitSphere)))
    (hj₀ : range j₀ = cobordismFixedBoundaryLower W.outgoingProfile K₀)
    (hLower : ∀ a, (LowerOf[j₀] a).support = cobordismFixedBoundaryLower (NativeCylindricalSelectedComparison.movingProfile W forward a) K₀)
    (hUpper : ∀ a, (UpperOf[j₁] a).support = range j₁)
    (hLag₀ : ∀ a, hω.isNondegenerate.IsLagrangianEmbedding I₀
      (fun p : N₀ ↦ planarGaugeDiffeomorph (D := D) W (taperedGaugeClock forward (a,chordStart)) (j₀ p)))
    (hLag₁ : ∀ a, hω.isNondegenerate.IsLagrangianEmbedding I₁
      (fun p : N₁ ↦ planarGaugeDiffeomorph (D := D) W (taperedGaugeClock forward (a,chordFinish)) (j₁ p)))
    (hZeroPos : ∀ t y, Pplus.hamiltonian (t,y) = 0) (hZeroNeg : ∀ t y, Pminus.hamiltonian (t,y) = 0)
    (input : HamiltonianChord Pplus (LowerOf[j₀] chordFinish).support (UpperOf[j₁] chordFinish).support)
    (output : HamiltonianChord Pminus (LowerOf[j₀] chordStart).support (UpperOf[j₁] chordStart).support)
    (u : ContinuationStrip (family.data a₀) (fun a ↦ cobordismFixedBoundaryLower (NativeCylindricalSelectedComparison.movingProfile W forward a) K₀)
      (fun _ ↦ range j₁) input.val output.val)
    {δ gapPos gapNeg : ℝ} (hPos : AdmissibleWeight δ gapPos) (hNeg : AdmissibleWeight δ gapNeg)
    (hSpecPos : EndSpectralRealization Pplus (LowerOf[j₀] chordFinish) (UpperOf[j₁] chordFinish)
      (fun _ x ↦ x) input gapPos)
    (hSpecNeg : EndSpectralRealization Pminus (LowerOf[j₀] chordStart) (UpperOf[j₁] chordStart)
      (fun _ x ↦ x) output gapNeg)
    (hEnd : ContinuationStripFullEndJets u δ)
    (hAllEnd : ∀ a (v : ContinuationStrip (family.data a)
      (fun t ↦ cobordismFixedBoundaryLower (NativeCylindricalSelectedComparison.movingProfile W forward t) K₀)
      (fun _ ↦ range j₁) input.val output.val), ContinuationStripFullEndJets v δ)
    {Vfree : Set ℂ} (hFree : IsOpen Vfree) (hFreeNonempty : Vfree.Nonempty)
    (hFreeCore : Vfree ⊆ sourceCore)
    (hVisit : ∀ z ∈ Vfree, stripMap u.map (Complex.equivRealProdCLM z) ∈ O) :
    ∃ C : RetainedNativeChart (Z := Jet) family δ
      (fun t ↦ cobordismFixedBoundaryLower
        (NativeCylindricalSelectedComparison.movingProfile W forward t) K₀)
      (fun _ ↦ range j₁) (LowerOf[j₀]) (UpperOf[j₁]) input.val output.val,
      C.centreParameter = a₀ ∧ C.centre.map = u.map ∧
        RetainedNativeMovingGeometry W forward j₀ j₁ K₀ u.map C := by
  obtain ⟨planes,S,Ψ,L,B,hMap,hEnds,hSides,hSide₀,hSide₁,hSmooth,hZero,hL,hB,_,_,hCorePhysical,hCoreZero,
      F,T,c,Raw,hv₀,hv₁,C,hPlanes,hTube,hRawRadius,hOriginFrame,hGauge,hRadius,hPhysical,
      hc,hbg,hRead,hRotation⟩ :=
    exists_planarGauge_nativeContinuationSection_withGeometry W forward
      j₀ j₁ K₀ hj₀ hω.isNondegenerate family a₀ u hPos.1.le hEnd
  have hFred : L.IsFredholm := actualMovingRetainedChart_isFredholm W forward hω family a₀
    j₀ j₁ K₀ hj₀ hLower hUpper hLag₀ hLag₁ hZeroPos hZeroNeg input output u hPos hNeg hSpecPos hSpecNeg
    hEnd S C F T hRotation c hc hSides hSide₀ hSide₁ hv₀ hv₁ hPlanes hbg hRead
  let k (s : ℝ) := NativeCylindricalSelectedComparison.movingBoundaryClock forward (stripParameter s)
  let g (x : ℝ × N₀) : Target := planarGaugeMotion W (k x.1) (j₀ x.2)
  have hk : ContDiff ℝ ∞ k := contDiff_movingBoundaryClock_stripParameter forward
  have hg : ContMDiff (𝓘(ℝ).prod I₀) I ∞ g :=
    (contMDiff_planarGaugeMotion W).comp
      ((hk.contMDiff.comp contMDiff_fst).prodMk (j₀.contMDiff.comp contMDiff_snd))
  have hEmb := movingTrackGraph_isSmoothEmbedding W k hk j₀
  have hSlice (s : ℝ) : (fun p : N₀ ↦ planarGaugeDiffeomorph (D := D) W
      (taperedGaugeClock forward (stripParameter s,chordStart)) (j₀ p)) = (fun p ↦ g (s,p)) := by
    funext p
    change planarGaugeMotion W (taperedGaugeClock forward (stripParameter s,chordStart)) (j₀ p) = g (s,p)
    simp [taperedGaugeClock, g, k]
  have hLag (s : ℝ) : hω.isNondegenerate.IsLagrangianEmbedding I₀ (fun p ↦ g (s,p)) :=
    hSlice s ▸ hLag₀ (stripParameter s)
  have hTrack (s : ℝ) : range (fun p ↦ g (s,p)) =
      cobordismFixedBoundaryLower (NativeCylindricalSelectedComparison.movingProfile W forward (stripParameter s)) K₀ := by
    have hs := hLower (stripParameter s)
    change range (fun p : N₀ ↦ planarGaugeDiffeomorph (D := D) W
      (taperedGaugeClock forward (stripParameter s,chordStart)) (j₀ p)) = _ at hs
    rwa [hSlice s] at hs
  have hUpperEmbedding : (fun p : N₁ ↦ planarGaugeDiffeomorph (D := D) W
      (taperedGaugeClock forward (chordStart,chordFinish)) (j₁ p)) = (j₁ : N₁ → Target) := by
    funext p
    exact planarGaugeMotion_upper W forward chordStart (j₁ p)
  have hLagUpper : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁ :=
    hUpperEmbedding ▸ hLag₁ chordStart
  have hOnto : Surjective (L.coprod B) := by
    have h := surjective_nativeContinuation_fderiv incl hω.isNondegenerate
      family a₀ u S hMap Ψ L B hB
      (nativeState_readout_of_coefficients C)
      (nativeParameter_readout_of_coefficients C u hMap B hB) hFred
      hFree hFreeNonempty hFreeCore hVisit
    rwa [hB.fderiv] at h
  let rawMap := planarGaugePullbackCenter W forward u.map
  let base : C(Square, Base) := cobordismFixedBoundaryFeature incl rawMap F.matrix
  let feature : C(Square, Feature) := compactContinuationPhysicalFeature forward c base
  have hRawSmooth : ContDiffOn ℝ ∞ (stripMap base) Floer.closedStrip :=
    contDiffOn_cobordismFixedBoundary_physicalFeatures incl rawMap F
      (planarGaugePullbackCenter_smooth W forward u.map u.smooth)
  have hFeature : ContDiffOn ℝ ∞ (stripMap feature) Floer.closedStrip :=
    contDiffOn_compactContinuationPhysicalFeature forward c hc base hRawSmooth
  let readout : Feature × Fibre → A := continuationPhysicalReadout W T.smoothReadout
  have hReadout : ContDiff ℝ ∞ readout :=
    contDiff_continuationPhysicalReadout W T.readout_smooth
  have hCore (x : StripW1p δ planes 4) (hx : x ∈ S.region) (a : HilbertParameters)
      (v : ContinuationStrip (family.data a)
        (fun t ↦ cobordismFixedBoundaryLower
          (NativeCylindricalSelectedComparison.movingProfile W forward t) K₀)
        (fun _ ↦ range j₁) input.val output.val) (hv : S.map x = v.map) : x ∈ S.core := by
    have hSmoothMap : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.map x)) Floer.closedStrip := by
      rw [hv]
      exact v.smooth
    exact S.mem_core_of_fullBoundedValue_contDiffOn hPos.1.le hx
      (S.continuation_value_smooth_of_physicalSmooth incl feature hFeature
        readout hReadout hRead hx hSmoothMap)
  subst planes
  obtain ⟨N,P,hN,hN₀,hP,hP₀,e,he⟩ :=
    exists_movingContinuation_nativeZero_homeomorph_of_retainedChart W forward j₀ j₁ K₀
      hj₀ hω.isNondegenerate family a₀ u F T hv₀ hv₁ c
      hLagUpper g hg hEmb hLag hTrack hPos.1 hEnd hAllEnd
      input.property.2.2.1 output.property.2.2.1 Raw S Ψ L C hMap hTube hGauge hEnds hSides hCoreZero
      hc hbg hRead hFred.isClosed_range hFred.finite_ker
  let chart : RetainedNativeChart (Z := Jet) family δ
      (fun t ↦ cobordismFixedBoundaryLower
        (NativeCylindricalSelectedComparison.movingProfile W forward t) K₀)
      (fun _ ↦ range j₁) (LowerOf[j₀]) (UpperOf[j₁]) input.val output.val := {
    centreParameter := a₀
    centre := u
    planes := _
    tube := S
    sectionMap := Ψ
    stateLinearization := L
    parameterLinearization := B
    centre_map := hMap
    lower_support := hLower
    upper_support := hUpper
    full_ends := hEnds
    full_sides := hSides
    lower_tangent := hSide₀
    upper_tangent := hSide₁
    section_smooth := hSmooth
    centre_zero := hZero
    state_derivative := hL
    joint_derivative := hB
    state_fredholm := hFred
    joint_surjective := hOnto
    coefficients := C
    physical_residual := fun x hx a ↦ (hCorePhysical x hx a).2
    core_of_native := hCore
    stateDomain := N
    nativeDomain := P
    stateDomain_open := hN
    centre_mem_stateDomain := hN₀
    nativeDomain_open := hP
    centre_mem_nativeDomain := hP₀
    zeroHomeomorph := e
    zeroHomeomorph_readout := he }
  refine ⟨chart,rfl,rfl,?_⟩
  exact ⟨F,T,c,Raw,hv₀,hv₁,rfl,hTube,hRawRadius,hOriginFrame,hGauge,hRadius,hPhysical,
    hc,hbg,hRead,hRotation⟩

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_actualMovingContinuation_retainedRegularChart_withGeometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_actualMovingContinuation_retainedRegularChart_withGeometry

end JainFirst.Unconditional.ContinuationActualIndexAttachment
