module

public import JainFirst.Unconditional.MovingCompositionInverse.Directional
public import JainFirst.Unconditional.MovingCompositionInverse.Readout

/-! The actual chart centred at a moving solution supplies all the signed comparison operators. -/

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

local instance movingReferenceGeometryBaseNormedGroup : NormedAddCommGroup Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingReferenceGeometryBaseNormedSpace : NormedSpace ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingReferenceGeometryFeatureNormedSpace : NormedSpace ℝ Feature :=
  Prod.normedSpace
local instance movingReferenceGeometryFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance movingReferenceGeometryJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

local instance movingReferenceGeometryFeatureComplete : CompleteSpace Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  exact FiniteDimensional.completeSpace ℝ Feature

local instance movingReferenceGeometryJetProper : ProperSpace Jet := by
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


theorem moving_reference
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
  obtain ⟨C,hpar,hcen,hgeom⟩ :=
    exists_actualMovingContinuation_retainedRegularChart_withGeometry W forward hω family a₀
      j₀ j₁ K₀ hj₀ hLower hUpper hLag₀ hLag₁ hZeroPos hZeroNeg input output u hPos hNeg
      hSpecPos hSpecNeg hEnd hAllEnd hFree hFreeNonempty hFreeCore hVisit
  refine ⟨C,hpar,hcen,moving_readout W forward j₀ j₁ K₀ u.map C hgeom,?_⟩
  subst a₀
  obtain ⟨F,T,c,Raw,hv₀,hv₁,hPlanes,_,_,_,_,_,_,hc,hbg,hRead,hRotation⟩ := hgeom
  exact moving_state_directional_rightInverse W forward hω family C.centreParameter
    j₀ j₁ K₀ hj₀ hLower hUpper hLag₀ hLag₁ hZeroPos hZeroNeg input output u hPos hNeg
    hSpecPos hSpecNeg hEnd C.tube C.coefficients F T hRotation c hc C.full_sides
    C.lower_tangent C.upper_tangent hv₀ hv₁ hPlanes hbg hRead

end JainFirst.Unconditional.ContinuationActualIndexAttachment
