module

public import JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometry
public import JainFirst.Pairwise.NativeCompactPhysicalOriginalDirectional
public import JainFirst.Pairwise.NativeSelectedContinuationReadoutDirectionalConjugacy
public import JainFirst.Pairwise.NativeSelectedContinuationReadoutDerivativeConjugacy

/- UNCOMPILED research candidate. The public theorem preserves the supplied
original chart and represented state. A new auxiliary chart is centred at
the SAME current parameter and physical solution solely to prove the actual
directional property, which is transferred back through the complete
readout first-jet identity. No weak selected witness is enriched. -/

public import JainFirst.Pairwise.NativeSelectedContinuationRegularityData
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsCompactAttachment
public import JainFirst.Pairwise.NativeSelectedContinuationUniversal
public import JainFirst.Pairwise.NativeSelectedContinuationUniversalReadout
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactActual

/-! Compact original continuation: make one actual chart once, then apply
Fredholmness and the native homeomorphism on that very same section and
retained positive weight. No well-posedness beyond the fixed original end
jets and the actual retained spectral certificates is assumed. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Native.StripAnalysis

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2 Unconditional.ContinuationData Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeSelectedContinuationSection JainFirst.Pairwise.NativeSelectedContinuationFredholm
open JainFirst.Pairwise.NativeSelectedContinuationZeroCharts JainFirst.Pairwise.NativeSelectedContinuationUniversal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => D → R²
local notation "A" => D → Vec3
local notation "ModelTarget[" n "]" => n → UnitSphere
local notation "Target" => ModelTarget[D]
local notation "I" => sphereProductModel D
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "Feature" => ℝ × CobordismFixedBoundaryFeatures Fibre A
local notation "Jet" => Feature × (Point →L[ℝ] Feature)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local instance compactReadoutRegularityFeatureFinite : FiniteDimensional ℝ Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  infer_instance

local instance compactReadoutRegularityFeatureComplete : CompleteSpace Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  exact FiniteDimensional.completeSpace ℝ Feature

local instance compactReadoutRegularityJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet


variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

variable {form : SmoothTwoForm (sphereProductModel D) ModelTarget[D]} {D₀ : ContinuationData form} {Pminus Pplus : StripData form}
  {K : Set ModelTarget[D]}

/-- Initial auxiliary construction. Its directional certificate is proved
while the literal transport/certified tails/tube tuple is still available.
The implication consumes ordinary component regularity only after the
original-state derivative has been transported to this same auxiliary chart. -/
private theorem exists_actualCompactContinuation_directionalReference
    (hω : form.IsSymplectic) (family : AdmissibleContinuationFamily D₀ Pminus Pplus univ K)
    (a₀ : HilbertParameters) (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (hLag₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hLag₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (input : HamiltonianChord Pplus (range j₀) (range j₁))
    (output : HamiltonianChord Pminus (range j₀) (range j₁))
    (u : ContinuationStrip (family.data a₀) (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val)
    {δ gapPos gapNeg : ℝ} (hPos : AdmissibleWeight δ gapPos) (hNeg : AdmissibleWeight δ gapNeg)
    (hSpecPos : EndSpectralRealization Pplus (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow Pplus 0) input gapPos)
    (hSpecNeg : EndSpectralRealization Pminus (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow Pminus 0) output gapNeg)
    (hEnd : ContinuationStripFullEndJets u δ)
    (hAllEnd : ∀ a (v : ContinuationStrip (family.data a)
      (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val),
      ContinuationStripFullEndJets v δ) :
    ∃ C : RetainedNativeChart (Z := Jet) family δ
      (fun _ ↦ range j₀) (fun _ ↦ range j₁)
      (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₀)
      (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₁) input.val output.val,
      C.centreParameter = a₀ ∧ C.centre.map = u.map ∧
      Nonempty (ChartReadoutGeometry incl C) ∧
      (Surjective C.stateLinearization →
        ∃ N : Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞
            (volume.restrict Floer.openStrip : Measure Point),
          (∀ᵐ z ∂(volume.restrict Floer.openStrip : Measure Point),
            ∀ j : Fibre × Fibre × Fibre,
              N z j = j.2.1 + C.coefficients.statePrincipal z j.2.2 +
                C.coefficients.statePotential z j.1) ∧
          stripJetOperator δ C.planes 4 N = C.stateLinearization ∧
          (∀ᵐ z ∂(volume.restrict Floer.openStrip : Measure Point),
            ∀ v : Fibre, N z (0,v,0) = v) ∧
          ∀ α, |α| ≤ δ →
            (stripJetOperator 0 C.planes 4 (stripDirectionalSymbol N α)).IsFredholm ∧
            ∃ Q : StripLp (E := Fibre) 4 →L[ℝ] StripW1p 0 C.planes 4,
              (stripJetOperator 0 C.planes 4 (stripDirectionalSymbol N α)).comp Q =
                ContinuousLinearMap.id ℝ _) := by
  obtain ⟨planes,S,Ψ,L,B,hMap,hEnds,hSides,hSide₀,hSide₁,hSmooth,hZero,hL,hB,_,_,hCore,hCoreZero,
      F,T,l,C,hPlanes,hTube,hRadius,_,hl,hbg,hRead,Ft,hCert,hFrame⟩ :=
    exists_fixedSphereProduct_nativeContinuationSection_withGeometry j₀ j₁
      hω.isNondegenerate family a₀ u hPos.1.le hEnd
  subst F
  have hFred : L.IsFredholm :=
    actualCompactRetainedChart_isFredholm hω family a₀ j₀ j₁ hLag₀ hLag₁
      input output u hPos hNeg hSpecPos hSpecNeg hEnd S C Ft hCert T l hl
      hSides hSide₀ hSide₁ hPlanes hbg hRead
  have hDirectional (hRegular : Surjective L) :=
    actualCompactRetainedChart_directional_rightInverse hω family a₀ j₀ j₁
      hLag₀ hLag₁ input output u hPos hNeg hSpecPos hSpecNeg hEnd S C Ft hCert T l hl
      hSides hSide₀ hSide₁ hRegular hPlanes hbg hRead
  have hOnto : Surjective (L.coprod B) := by
    have h := surjective_nativeContinuation_fderiv incl hω.isNondegenerate family a₀ u S hMap
      Ψ L B hB (nativeState_readout_of_coefficients C)
      (nativeParameter_readout_of_coefficients C u hMap B hB) hFred
      isOpen_sourceCore sourceCore_nonempty subset_rfl (fun _ _ ↦ mem_univ _)
    rwa [hB.fderiv] at h
  subst planes
  obtain ⟨N,P,hN,h₀N,hP,h₀P,e,hReadout⟩ :=
    exists_fixedContinuation_nativeZero_homeomorph_of_retainedChart
      j₀ j₁ hω.isNondegenerate family a₀ u _ T l hLag₀ hLag₁ hPos.1 hEnd hAllEnd
      input.property.2.2.1 output.property.2.2.1 S Ψ L C hMap hTube hEnds hSides hCoreZero hl hbg
      hRead hFred.isClosed_range hFred.finite_ker
  let ℓ : C(Square,ℝ) := ⟨l ∘ Prod.fst, l.continuous.comp continuous_fst⟩
  let base : C(Square,CobordismFixedBoundaryFeatures Fibre A) :=
    cobordismFixedBoundaryFeature incl u.map (continuationRetainedCertFrameSphereProduct u.map Ft).matrix
  let χ : C(Square,Feature) := ℓ.prodMk base
  have hBase : ContDiffOn ℝ ∞ (stripMap base) Floer.closedStrip :=
    contDiffOn_cobordismFixedBoundary_physicalFeatures incl u.map
      (continuationRetainedCertFrameSphereProduct u.map Ft) u.smooth
  have hClock : ContDiffOn ℝ ∞ (stripMap ℓ) Floer.closedStrip := by
    change ContDiffOn ℝ ∞ (fun z : Point ↦ l (stripParameter z.1)) Floer.closedStrip
    simp only [hl]
    exact ((contDiff_continuationBoundedLength 1).comp contDiff_fst).contDiffOn
  have hχ : ContDiffOn ℝ ∞ (stripMap χ) Floer.closedStrip := hClock.prodMk hBase
  let readout : Feature × Fibre → A := fun x ↦ T.smoothReadout (x.1.2,x.2)
  have hReadSmooth : ContDiff ℝ ∞ readout :=
    T.readout_smooth.comp (contDiff_fst.snd.prodMk contDiff_snd)
  have hPhysical : ∀ z ∈ Floer.closedStrip, ∀ x ∈ Metric.ball (0 : Fibre) S.radius,
      readout (stripMap χ z,x) = incl (S.tube (z,x)) := hRead
  have hCoreOfNative : ∀ x ∈ S.region, ∀ a,
      ∀ v : ContinuationStrip (family.data a) (fun _ ↦ range j₀) (fun _ ↦ range j₁)
        input.val output.val, S.map x = v.map → x ∈ S.core := by
    intro x hx a v hMapX
    have hPhysicalSmooth : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap (S.map x)) Floer.closedStrip := by
      rw [hMapX]
      exact v.smooth
    exact S.mem_core_of_fullBoundedValue_contDiffOn hPos.1.le hx
      (S.continuation_value_smooth_of_physicalSmooth incl χ hχ readout hReadSmooth
        hPhysical hx hPhysicalSmooth)
  let chart : RetainedNativeChart (Z := Jet) family δ
      (fun _ ↦ range j₀) (fun _ ↦ range j₁)
      (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₀)
      (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₁) input.val output.val :=
    { centreParameter := a₀
      centre := u
      planes := _
      tube := S
      sectionMap := Ψ
      stateLinearization := L
      parameterLinearization := B
      centre_map := hMap
      lower_support := fun _ ↦ rfl
      upper_support := fun _ ↦ rfl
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
      physical_residual := fun x hx a ↦ (hCore x hx a).2
      core_of_native := hCoreOfNative
      stateDomain := N
      nativeDomain := P
      stateDomain_open := hN
      centre_mem_stateDomain := h₀N
      nativeDomain_open := hP
      centre_mem_nativeDomain := h₀P
      zeroHomeomorph := e
      zeroHomeomorph_readout := hReadout }
  have hGeometry : ChartReadoutGeometry incl chart := by
    refine {
      feature := χ
      readout := readout
      readout_smooth := hReadSmooth
      background_jet := hbg
      fibre_injective := ?_
      readout_eq_tube := hPhysical }
    intro q v hv
    have hV : fiberDerivative readout (χ q, v) =
        fiberDerivative T.smoothReadout (base q, v) := by
      have hQ := hasFDerivAt_fiberDerivative readout
        (hReadSmooth.differentiable (by simp) (χ q, v))
      have hT := hasFDerivAt_fiberDerivative T.smoothReadout
        (T.readout_smooth.differentiable (by simp) (base q, v))
      exact hQ.unique hT
    exact hV.symm ▸ T.readout_deriv_injective q v (ball_subset_ball hRadius hv)
  refine ⟨chart,rfl,rfl,⟨hGeometry⟩,?_⟩
  intro hRegular
  exact hDirectional hRegular

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]

local instance compactOriginalStateJetProper :
    ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))

/-- All directional Fredholm operators and right inverses belong to the
supplied original chart C at the supplied represented state x. An auxiliary
chart is constructed at the same current parameter and physical solution,
its actual centre symbol is identified as an L∞ coefficient (not merely as
a completed operator), and the full all-slope readout conjugacy returns the
result to C,x. Original regularity is the sole surjectivity input. -/
theorem exists_actualCompactOriginalState_directional_rightInverse
    (hω : form.IsSymplectic)
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus univ K)
    (a : HilbertParameters)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target)
    (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (hLag₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hLag₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (input : HamiltonianChord Pplus (range j₀) (range j₁))
    (output : HamiltonianChord Pminus (range j₀) (range j₁))
    (u : ContinuationStrip (family.data a)
      (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val)
    {δ gapPos gapNeg : ℝ}
    (hPos : AdmissibleWeight δ gapPos) (hNeg : AdmissibleWeight δ gapNeg)
    (hSpecPos : EndSpectralRealization Pplus
      (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow Pplus 0) input gapPos)
    (hSpecNeg : EndSpectralRealization Pminus
      (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow Pminus 0) output gapNeg)
    (hEnd : ContinuationStripFullEndJets u δ)
    (hAllEnd : ∀ a' (v : ContinuationStrip (family.data a')
      (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val),
      ContinuationStripFullEndJets v δ)
    {C : RetainedNativeChart (Z := X × (Point →L[ℝ] X)) family δ
      (fun _ ↦ range j₀) (fun _ ↦ range j₁)
      (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₀)
      (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₁) input.val output.val}
    {x : StripW1p δ C.planes 4}
    (g : ChartReadoutGeometry (X := X) incl C)
    (hx : x ∈ C.tube.core) (hMap : C.tube.map x = u.map)
    (hOnto : Surjective (fderiv ℝ (fun q ↦ C.sectionMap (q,a)) x)) :
    ∃ N : Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞
        (volume.restrict Floer.openStrip : Measure Point),
      (∀ᵐ z ∂(volume.restrict Floer.openStrip : Measure Point),
        ∀ j : Fibre × Fibre × Fibre,
          N z j = spatialCoefficientFirstJet
            (fun p ↦ C.coefficients.principal (a,p))
            (fun p ↦ C.coefficients.zeroth (a,p))
            (C.coefficients.background z) (C.tube.fullBoundedValue x z)
            (fderivWithin ℝ (fun q ↦ C.tube.fullBoundedValue x q)
              Floer.closedStrip z (0,1)) j) ∧
      fderiv ℝ (fun q ↦ C.sectionMap (q,a)) x =
        stripJetOperator δ C.planes 4 N ∧
      (∀ᵐ z ∂(volume.restrict Floer.openStrip : Measure Point),
        ∀ v : Fibre, N z (0,v,0) = v) ∧
      ∀ α, |α| ≤ δ →
        (stripJetOperator 0 C.planes 4 (stripDirectionalSymbol N α)).IsFredholm ∧
        ∃ Q : StripLp (E := Fibre) 4 →L[ℝ] StripW1p 0 C.planes 4,
          (stripJetOperator 0 C.planes 4 (stripDirectionalSymbol N α)).comp Q =
            ContinuousLinearMap.id ℝ _ := by
  obtain ⟨C',hParameter,hCentre,⟨g'⟩,hReference⟩ :=
    exists_actualCompactContinuation_directionalReference hω family a j₀ j₁
      hLag₀ hLag₁ input output u hPos hNeg hSpecPos hSpecNeg hEnd hAllEnd
  have hMap' : C'.tube.map 0 = u.map := C'.centre_map.trans hCentre
  have hOnto' : Surjective C'.stateLinearization := by
    have h := (continuationReadout_originalDerivative_surjective_iff
      hω.isNondegenerate g g' hx C'.tube.zero_mem_core u hMap hMap' hEnd hPos.1.le).2 hOnto
    have hAt : fderiv ℝ (fun q ↦ C'.sectionMap (q,a)) 0 = C'.stateLinearization := by
      simpa only [hParameter] using C'.state_derivative.fderiv
    rwa [hAt] at h
  obtain ⟨M₀,hM₀,_,_,hReferenceAll⟩ := hReference hOnto'
  obtain ⟨N,N',hN,hN',hD,_,hLong,_,hCompare⟩ :=
    exists_continuationReadout_directionalCoefficients hω.isNondegenerate
      g g' hx C'.tube.zero_mem_core u hMap hMap' hEnd hPos.1.le
  have hValueZero :
      (fun q : Point ↦ C'.tube.fullBoundedValue (0 : StripW1p δ C'.planes 4) q) =
        fun _ ↦ (0 : Fibre) := by
    funext q
    exact DFunLike.congr_fun (map_zero C'.tube.fullBoundedValue) q
  have hValue (z : Point) :
      C'.tube.fullBoundedValue (0 : StripW1p δ C'.planes 4) z = 0 :=
    congrFun hValueZero z
  have hDerivativeZero (z : Point) :
      fderivWithin ℝ
        (fun q : Point ↦ C'.tube.fullBoundedValue (0 : StripW1p δ C'.planes 4) q)
        Floer.closedStrip z = 0 := by
    simp only [hValueZero,fderivWithin_const]
  have hActualCoefficient : N' = M₀ := by
    apply Lp.ext
    filter_upwards [hN',hM₀] with z hn hm
    apply ContinuousLinearMap.ext
    intro j
    rw [hn,hm]
    simp only [spatialCoefficientFirstJet,hValue,hDerivativeZero,
      ContinuousLinearMap.zero_apply,map_zero,add_zero,
      ContinuationSectionCoefficients.statePrincipal,
      ContinuationSectionCoefficients.statePotential,hParameter]
  have hOntoN : Surjective (stripJetOperator δ C.planes 4 N) := by
    rw [← hD]
    exact hOnto
  refine ⟨N,hN,hD,hLong,?_⟩
  intro α hα
  have hReferenceFred :
      (stripJetOperator 0 C'.planes 4 (stripDirectionalSymbol N' α)).IsFredholm := by
    rw [hActualCoefficient]
    exact (hReferenceAll α hα).1
  have hOriginalFred :
      (stripJetOperator 0 C.planes 4 (stripDirectionalSymbol N α)).IsFredholm :=
    ((hCompare α).2.2.1).mp hReferenceFred
  exact ⟨hOriginalFred,exists_stripDirectional_rightInverse
    δ α hα C.planes 4 (by norm_num) N hLong hOriginalFred hOntoN⟩

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
