module
public import JainFirst.Unconditional.CompactEndInverse.Weighted
public import JainFirst.Unconditional.CompactEndInverse.Decay
public import JainFirst.Unconditional.CompactEndInverse.OrbitImage
public import JainFirst.Unconditional.MovingEndInverse.Location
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

/-! Represent a nonconstant compact Floer strip, its infinitesimal translation and its index in one tube. -/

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

local instance compactAutonomyOrbitModelFeatureFinite : FiniteDimensional ℝ Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  infer_instance

local instance compactAutonomyOrbitModelFeatureComplete : CompleteSpace Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  exact FiniteDimensional.completeSpace ℝ Feature

local instance compactAutonomyOrbitModelJetProper : ProperSpace Jet := by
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


def CompactOrbitModel (low high : BraneData I Target) {L₀ L₁ : Set Target}
    {input output : HamiltonianChord P L₀ L₁} (v : Strip P input output) (δ : ℝ) : Prop :=
  ∃ (C : StripLocation incl Base δ v.toContinuation (fun _ ↦ low) (fun _ ↦ high))
    (ξ : Point → Fibre) (u : StripW1p δ C.planes 4),
    ContDiffOn ℝ ∞ ξ Floer.openStrip ∧ (∀ q ∈ Floer.openStrip,
      ξ q = C.tube.frame C.state q (mfderiv 𝓘(ℝ,Point) I (stripMap v.map) q (1,0))) ∧
    ((fun z ↦ (u.val z).1) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) • ξ z) ∧
    stripJetOperator δ C.planes 4 C.coefficient u = 0 ∧
    HasIndex low high P P input.val output.val v.map
      (stripJetOperator δ C.planes 4 C.coefficient).index ∧
    ∀ α, |α| ≤ δ → (stripJetOperator 0 C.planes 4
      (stripDirectionalSymbol C.coefficient α)).IsFredholm ∧
      ∃ Q : Y →L[ℝ] StripW1p 0 C.planes 4,
        (stripJetOperator 0 C.planes 4 (stripDirectionalSymbol C.coefficient α)).comp Q =
          ContinuousLinearMap.id ℝ _

theorem compact_orbit_from_jet
    (v : Strip P i o) (hv : v.Nonstationary)
    (hδ : 0 < δ) (hEnd : ContinuationStripFullEndJets v.toContinuation δ)
    (S : SpatialStripTube I (M := Target) δ planes)
    {m : C(Square, Target)} (hm : m = v.map) (F : CobordismFixedBoundaryAmbientFrame incl m)
    (hFrame : ∀ w a (h0 : (0 : Fibre) ∈ ball 0 S.radius),
      ((S.tube_frame w 0 h0).symm a : Fibre) = (F.frame (stripParameter w.1, chordParameter w.2) a : Fibre))
    (hMap : S.map 0 = m)
    {hl₀ : ∀ s, m (s,chordStart) ∈ range j₀} {hl₁ : ∀ s, m (s,chordFinish) ∈ range j₁}
    (hp : planes = cobordismFixedBoundaryTracePlanes j₀ j₁ m F.frame hl₀ hl₁)
    {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap (cobordismFixedBoundaryFeature incl m F.matrix)) Floer.closedStrip z‖ ≤ B)
    (hLower : ∀ b ∈ S.core, ∀ s a, S.frame b (s,0) a ∈ planes false s ↔
      (cobordismFixedBoundary_embeddingBrane j₀).TangentAt (stripMap (S.map b) (s,0)) a)
    (hUpper : ∀ b ∈ S.core, ∀ s a, S.frame b (s,1) a ∈ planes true s ↔
      (cobordismFixedBoundary_embeddingBrane j₁).TangentAt (stripMap (S.map b) (s,1)) a)
    (L : StripW1p δ planes 4 →L[ℝ] Y) (hL : IsPhysicalState S (ContinuationData.ofStripData P) L)
    (hIdx : HasIndex (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) P P i.val o.val m L.index)
    (N : Symbol) (hjet : ∀ᵐ z ∂ν, ∀ j : Triple, N z j = S.shiftedPairFirstJet
      (memberPointModel (ContinuationData.ofStripData P) z) (S.fullBoundedValue 0) z j)
    (hD : stripJetOperator δ planes 4 N = L)
    (hds : ∀ᵐ z ∂ν, ∀ a : Fibre, N z (0,a,0) = a)
    (hDir : ∀ α, |α| ≤ δ → (stripJetOperator 0 planes 4 (stripDirectionalSymbol N α)).IsFredholm ∧
      ∃ Q : Y →L[ℝ] StripW1p 0 planes 4,
        (stripJetOperator 0 planes 4 (stripDirectionalSymbol N α)).comp Q = ContinuousLinearMap.id ℝ _) :
    CompactOrbitModel (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) v δ := by
  subst m
  subst L
  let C : StripLocation incl Base δ v.toContinuation
      (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₀)
      (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₁) :=
    ⟨planes,S,0,S.zero_mem_core,hMap,hLower 0 S.zero_mem_core,hUpper 0 S.zero_mem_core,
      compactOrbitImage F B,_,compact_orbit_represents S F hFrame hMap hbound v.smooth,N,hjet,hds⟩
  let ξ := cobordismFixedBoundary_longitudinalField v.map F.frame
  obtain ⟨r,hr,b,_,hdec⟩ := compact_velocity_decay incl v F hδ.le hEnd hB hbound
  obtain ⟨X,hX,hXs⟩ := compact_spatial_hamiltonian P
  have hx (f : Target → A) (hf : f = sphereProductInclusion D) :
      ∀ t x, X (t,f x) = mfderiv I 𝓘(ℝ,A) f x
        ((sphereProductForm D).hamiltonianVectorField (fun y ↦ P.hamiltonian (t,y)) x) := by
    subst f
    exact hX
  obtain ⟨u,_,hRaw,_,_,hker⟩ := compact_weighted_translation (i := incl) (j₀ := j₀) (j₁ := j₁)
    v hv X (hx incl (by rw [cobordismFixedBoundary_sphereProductInclusion,
      SmoothEmbedding.coe_ofIsSmoothEmbedding]))
    (by simpa only [cobordismFixedBoundary_sphereProductInclusion,
      SmoothEmbedding.coe_ofIsSmoothEmbedding] using hXs) F v.atLower v.atUpper S hMap hFrame hp _ hL (R := 0) hr (fun z hz _ ↦ hdec z hz)
  refine ⟨C,ξ,u,?_,?_,?_,hker,hIdx,hDir⟩
  · exact (contDiffOn_cobordismFixedBoundary_longitudinalField incl v.map F v.smooth).mono
      (fun _ hz ↦ Ioo_subset_Icc_self hz)
  · intro z hz
    have he : ((S.frame 0 z).symm : Fibre ≃L[ℝ] Fibre) =
        (F.frame (stripParameter z.1,chordParameter z.2) : Fibre ≃L[ℝ] Fibre) :=
      DFunLike.ext _ _ (compact_orbit_frame S F hFrame (Ioo_subset_Icc_self hz))
    rw [show ξ z = _ from cobordismFixedBoundary_longitudinalField_eq_open v.map F.frame hz]
    exact DFunLike.congr_fun (congrArg ContinuousLinearEquiv.symm he.symm) _
  · filter_upwards [hRaw,ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz hOpen
    rw [hz]
    change Real.exp (δ * |z.1|) • _ = _
    rw [show ξ z = _ from cobordismFixedBoundary_longitudinalField_eq_open v.map F.frame hOpen]

end JainFirst.Pairwise.NativeSelectedContinuationRegularity
