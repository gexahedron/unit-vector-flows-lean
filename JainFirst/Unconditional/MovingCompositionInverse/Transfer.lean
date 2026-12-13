module

public import JainFirst.Unconditional.MovingCompositionInverse.Reference
public import JainFirst.Unconditional.CompactCompositionInverse.Directional
public import JainFirst.Pairwise.NativeCompactPhysicalOriginalStateDirectional

/-! Pass the directional models to the chart carrying the actual index-zero state. -/

@[expose] public noncomputable section

open MeasureTheory
open JainFirst.Native.StripAnalysis JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
open _root_.JainFirst.Unconditional.ContinuationData _root_.JainFirst.Unconditional.ContinuationEndJets
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Pairwise.NativeSelectedContinuationSection JainFirst.Pairwise.NativeSelectedContinuationFredholm
  JainFirst.Pairwise.NativeSelectedContinuationZeroCharts JainFirst.Pairwise.NativeSelectedContinuationUniversal

set_option linter.unusedSectionVars false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 240000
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

local instance movingTransferGeometryBaseNormedGroup : NormedAddCommGroup Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingTransferGeometryBaseNormedSpace : NormedSpace ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingTransferGeometryFeatureNormedSpace : NormedSpace ℝ Feature :=
  Prod.normedSpace
local instance movingTransferGeometryFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance movingTransferGeometryJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

local instance movingTransferGeometryFeatureComplete : CompleteSpace Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  exact FiniteDimensional.completeSpace ℝ Feature

local instance movingTransferGeometryJetProper : ProperSpace Jet := by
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


theorem moving_directional_inverses {δ : ℝ} (hδ : 0 ≤ δ)
    {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K}
    {a : HilbertParameters} {input output : C(ChordInterval,Target)}
    {lo hi : ChordInterval → Set Target}
    {lower upper : ChordInterval → BraneData I Target}
    (hω : form.IsSymplectic)
    (u : ContinuationStrip (family.data a) lo hi input output)
    (hEnd : ContinuationStripFullEndJets u δ)
    (hRef : ∃ C : RetainedNativeChart (Z := Jet) family δ lo hi lower upper input output,
      C.centreParameter = a ∧ C.centre.map = u.map ∧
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
                ContinuousLinearMap.id ℝ _))
    {C : RetainedNativeChart (Z := Jet) family δ lo hi lower upper input output}
    {x : StripW1p δ C.planes 4}
    (g : ChartReadoutGeometry incl C)
    (hx : x ∈ C.tube.core) (hMap : C.tube.map x = u.map)
    (hOnto : Surjective (fderiv ℝ (fun q ↦ C.sectionMap (q,a)) x))
    (hZero : (fderiv ℝ (fun q ↦ C.sectionMap (q,a)) x).index = 0) :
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
        (stripJetOperator 0 C.planes 4 (stripDirectionalSymbol N α)).IsInvertible := by
  obtain ⟨C',hParameter,hCentre,⟨g'⟩,hReference⟩ := hRef
  have hMap' : C'.tube.map 0 = u.map := C'.centre_map.trans hCentre
  have hOnto' : Surjective C'.stateLinearization := by
    have h := (continuationReadout_originalDerivative_surjective_iff
      hω.isNondegenerate g g' hx C'.tube.zero_mem_core u hMap hMap' hEnd hδ).2 hOnto
    have hAt : fderiv ℝ (fun q ↦ C'.sectionMap (q,a)) 0 = C'.stateLinearization := by
      simpa only [hParameter] using C'.state_derivative.fderiv
    rwa [hAt] at h
  obtain ⟨M₀,hM₀,_,_,hReferenceAll⟩ := hReference hOnto'
  obtain ⟨N,N',hN,hN',hD,_,hLong,_,hCompare⟩ :=
    exists_continuationReadout_directionalCoefficients hω.isNondegenerate
      g g' hx C'.tube.zero_mem_core u hMap hMap' hEnd hδ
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
    rw [hValueZero]
    exact fderivWithin_const_apply (0 : Fibre)
  have hActualCoefficient : N' = M₀ := by
    apply Lp.ext
    filter_upwards [hN',hM₀] with z hn hm
    apply ContinuousLinearMap.ext
    intro j
    rw [hn,hm,hDerivativeZero z,hValue z]
    simp only [spatialCoefficientFirstJet,zero_apply,map_zero,add_zero,
      ContinuationSectionCoefficients.statePrincipal,
      ContinuationSectionCoefficients.statePotential,hParameter]
  have hOntoN : Surjective (stripJetOperator δ C.planes 4 N) := by
    rw [← hD]
    exact hOnto
  refine ⟨N,hN,hD,hLong,?_⟩
  rw [hD] at hZero
  apply directional_inverse_of_index_zero C.planes N hδ hLong hZero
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

end JainFirst.Unconditional.ContinuationActualIndexAttachment
