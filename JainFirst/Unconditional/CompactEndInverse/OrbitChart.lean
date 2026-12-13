module
public import JainFirst.Unconditional.CompactEndInverse.OrbitModel
public import JainFirst.Unconditional.CompactEndInverse.MatrixBound
public import JainFirst.Unconditional.CompactEndInverse.Onto
public import JainFirst.Unconditional.CompactEndInverse.JetAt
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactActual
public import JainFirst.Unconditional.FixedContinuationChain.CompactOrdinary
public import JainFirst.Pairwise.NativeCompactPhysicalOriginalDirectional
public import JainFirst.Unconditional.CompactCompositionInverse.JointChart
import all JainFirst.Floer.StripDomain
import all JainFirst.Native.BlockF2TraceBound

public import JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometry
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityData
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsCompactAttachment
public import JainFirst.Pairwise.NativeSelectedContinuationUniversal
public import JainFirst.Pairwise.NativeSelectedContinuationUniversalReadout
public import JainFirst.Unconditional.ContinuationActualIndex.CompactChartReadout

/-! Pass from the regularity of an actual compact strip to its physical model with a full directional interval. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationRegularity

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2 Unconditional.ContinuationData Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeSelectedContinuationSection JainFirst.Pairwise.NativeSelectedContinuationFredholm
open JainFirst.Pairwise.NativeSelectedContinuationZeroCharts JainFirst.Pairwise.NativeSelectedContinuationUniversal

open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge

open JainFirst.Unconditional.RelativeIdentityRegularity
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.FixedContinuationChain.Compact
  JainFirst.Unconditional.ContinuationActualIndexAttachment

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4096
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

local instance compactAutonomyOrbitChartFeatureFinite : FiniteDimensional ℝ Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  infer_instance

local instance compactAutonomyOrbitChartFeatureComplete : CompleteSpace Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  exact FiniteDimensional.completeSpace ℝ Feature

local instance compactAutonomyOrbitChartJetProper : ProperSpace Jet := by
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

local notation "hω" => sphereProductForm_isSymplectic D
variable {D₀ : ContinuationData (sphereProductForm D)} {Pminus Pplus : StripData (sphereProductForm D)}
  {K : Set ModelTarget[D]}


local notation "Base" => CobordismFixedBoundaryFeatures Fibre A
local notation "Y" => StripLp (E := Fibre) 4
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Triple" => (Fibre × Fibre × Fibre)
local notation "Symbol" => Lp (Triple →L[ℝ] Fibre) ∞ ν

variable {P : StripData (sphereProductForm D)} {δ : ℝ}
  {j₀ : SmoothEmbedding I₀ (sphereProductModel D) ∞ N₀ (D → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere)}
  {planes : Bool → ℝ → Submodule ℝ (D → EuclideanSpace ℝ (Fin 2))}
  {i o : HamiltonianChord P (range j₀) (range j₁)}


theorem compact_orbit_in_chart (v : Strip P i o)
    (hLag₀ : (hω).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hLag₁ : (hω).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    {gp gm : ℝ} (hPos : AdmissibleWeight δ gp) (hNeg : AdmissibleWeight δ gm)
    (hSpecPos : EndSpectralRealization P (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow P 0) i gp)
    (hSpecNeg : EndSpectralRealization P (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) (chordFlow P 0) o gm)
    (hv : v.Nonstationary) (hj : ContinuationStripFullEndJets v.toContinuation δ)
    (hreg : ActualStripStateRegular (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) δ v)
    (Q : AdmissibleContinuationFamily (ContinuationData.ofStripData P) P P univ univ)
    (hQ : Q.data 0 = ContinuationData.ofStripData P)
    (u : ContinuationStrip (Q.data 0) (fun _ ↦ range j₀) (fun _ ↦ range j₁) i.val o.val)
    (hm : u.map = v.map) (hEnd : ContinuationStripFullEndJets u δ) :
    CompactOrbitModel (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) v δ := by
  obtain ⟨planes,S,Ψ,L,B,hMap,_,hSides,hSide₀,hSide₁,hSmooth,_,hL,_,hLin,_,hCore,_,
      F,T,l,C,hPlanes,hTube,_,hZeroFrame,hl,hbg,hRead,Ft,hCert,hFrame⟩ :=
    exists_fixedSphereProduct_nativeContinuationSection_withGeometry j₀ j₁
      (hω).isNondegenerate Q 0 u hPos.1.le hEnd
  subst F
  obtain ⟨hFred,hAtt⟩ := actualCompactRetainedChart_attached Q 0 j₀ j₁ hLag₀ hLag₁
    i o u hPos hNeg hSpecPos hSpecNeg hEnd S C Ft hCert T l hl
    hMap hZeroFrame hPlanes hbg hRead
  have hOnto : Surjective L := by
    rw [← hL.fderiv]
    refine compact_orbit_onto v hreg hPos.1 T S hTube (hMap.trans hm) hSide₀ hSide₁ _ ?_ ?_ ?_
    · exact hSmooth.comp (contDiffOn_id.prodMk contDiffOn_const) fun b hb ↦ ⟨hb,mem_univ _⟩
    · intro b hb
      filter_upwards [(hCore b hb 0).2] with z hz
      rw [hz,hQ,identity_residual]
    · rwa [hL.fderiv]
  obtain ⟨N,ha,hD,hds,hDir⟩ := actualCompactRetainedChart_directional_rightInverse
    (hω) Q 0 j₀ j₁ hLag₀ hLag₁ i o u hPos hNeg hSpecPos hSpecNeg hEnd S C Ft hCert T l hl
    hSides hSide₀ hSide₁ hOnto hPlanes hbg hRead
  obtain ⟨r,hr,hbound⟩ := compact_feature_bound (continuationRetainedCertFrameSphereProduct u.map Ft)
    u.smooth l hl C.background hbg
  have hPhys : IsPhysicalState S (Q.data 0) L := hLin
  rw [hQ] at hPhys
  exact compact_orbit_from_jet v hv hPos.1 hj S hm
    (continuationRetainedCertFrameSphereProduct u.map Ft) hZeroFrame hMap hPlanes hr hbound
    hSide₀ hSide₁ L hPhys hAtt N (compact_orbit_jet hQ S C N ha) hD hds hDir

end JainFirst.Pairwise.NativeSelectedContinuationRegularity
