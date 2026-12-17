module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmMovingActual

/-! Realize the published moving continuation section and retain Fredholmness
of its exact fixed-parameter derivative at the unchanged weight. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2 Unconditional.ContinuationData Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "FeatureBase" => CobordismFixedBoundaryFeatures Fibre A
local notation "Feature" => Point × (ℝ × FeatureBase)
local notation "Jet" => Feature × (Point →L[ℝ] Feature)

local instance fredholmMovingExistenceRetainedFeatureBaseNormedGroup : NormedAddCommGroup FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance fredholmMovingExistenceRetainedFeatureBaseNormedSpace : NormedSpace ℝ FeatureBase := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance fredholmMovingExistenceRetainedFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance fredholmMovingExistenceRetainedFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance fredholmMovingExistenceRetainedFeatureJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

-- Use the same concrete normed feature-jet spaces as the retained producer,
-- so typeclass search does not unfold the dependent section repeatedly.
set_option synthInstance.maxHeartbeats 160000 in
local instance fredholmMovingExistenceContinuationEndFeatureJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "Width" => Icc (0 : ℝ) 1
local notation "face" p => ite (p = true) chordFinish chordStart
local notation "tail" p => ite (p = true) (atTop : Filter ℝ) atBot
local notation "Sclosed" => Floer.closedStrip
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

variable {form : SmoothTwoForm (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D)) (CobordismFixedBoundaryAmbient (D → UnitSphere))} {D₀ : ContinuationData form} {Pminus Pplus : StripData form}
  {O K : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}

theorem exists_actualMovingContinuationSection_fredholm
    (hω : form.IsSymplectic) (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
    (a₀ : HilbertParameters) (j₀ : SmoothEmbedding I₀ I ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ I ∞ N₁ Target)
    (K₀ : Set ((UnitSphere × UnitSphere) × (D → UnitSphere)))
    (hj₀ : range j₀ = cobordismFixedBoundaryLower W.outgoingProfile K₀)
    (hLower : ∀ a, (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀) chordStart a).support = cobordismFixedBoundaryLower (NativeCylindricalSelectedComparison.movingProfile W forward a) K₀)
    (hUpper : ∀ a, (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁) chordFinish a).support = range j₁)
    (hLag₀ : ∀ a, hω.isNondegenerate.IsLagrangianEmbedding I₀
      (fun x : N₀ ↦ planarGaugeDiffeomorph (D := D) W (taperedGaugeClock forward (a,chordStart)) (j₀ x)))
    (hLag₁ : ∀ a, hω.isNondegenerate.IsLagrangianEmbedding I₁
      (fun x : N₁ ↦ planarGaugeDiffeomorph (D := D) W (taperedGaugeClock forward (a,chordFinish)) (j₁ x)))
    (hZeroPlus : ∀ t y, Pplus.hamiltonian (t,y) = 0) (hZeroMinus : ∀ t y, Pminus.hamiltonian (t,y) = 0)
    (input : HamiltonianChord Pplus (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀) chordStart chordFinish).support (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁) chordFinish chordFinish).support)
    (output : HamiltonianChord Pminus (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀) chordStart chordStart).support (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁) chordFinish chordStart).support)
    (u : ContinuationStrip (family.data a₀) (fun a ↦ cobordismFixedBoundaryLower (NativeCylindricalSelectedComparison.movingProfile W forward a) K₀)
      (fun _ ↦ range j₁) input.val output.val)
    {δ gapPlus gapMinus : ℝ} (hWeightPlus : AdmissibleWeight δ gapPlus) (hWeightMinus : AdmissibleWeight δ gapMinus)
    (hSpecPlus : EndSpectralRealization Pplus (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀) chordStart chordFinish) (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁) chordFinish chordFinish)
      (fun _ x ↦ x) input gapPlus)
    (hSpecMinus : EndSpectralRealization Pminus (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀) chordStart chordStart) (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁) chordFinish chordStart)
      (fun _ x ↦ x) output gapMinus)
    (hEnd : ContinuationStripFullEndJets u δ) :
    ∃ (planes : Bool → ℝ → Submodule ℝ Fibre) (S : SpatialStripTube I (M := Target) δ planes)
      (Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := Fibre) 4)
      (L : StripW1p δ planes 4 →L[ℝ] StripLp (E := Fibre) 4)
      (B : HilbertParameters →L[ℝ] StripLp (E := Fibre) 4),
      S.map 0 = u.map ∧ Ψ (0,a₀) = 0 ∧ HasFDerivAt (fun b ↦ Ψ (b,a₀)) L 0 ∧
      HasFDerivAt Ψ (L.coprod B) (0,a₀) ∧
      Nonempty (ContinuationSectionCoefficients (Z := Jet) S family a₀ Ψ L) ∧
      (fderiv ℝ (fun b ↦ Ψ (b,a₀)) 0).IsFredholm := by
  obtain ⟨planes,S,Ψ,L,B,hMap,_,hSides,hSide₀,hSide₁,_,hZero,hL,hB,_,_,_,_,
      F,T,c,Raw,hv₀,hv₁,C,hPlanes,hTube,hRadius,hFrame,hS,hSR,hComp,hc,hbg,hRead,hRotation⟩ :=
    NativeCylindricalSelectedComparison.exists_planarGauge_nativeContinuationSection_withGeometry W forward
      j₀ j₁ K₀ hj₀ hω.isNondegenerate family a₀ u hWeightPlus.1.le hEnd
  have hFred : L.IsFredholm := actualMovingRetainedChart_isFredholm W forward hω family a₀ j₀ j₁ K₀ hj₀ hLower hUpper hLag₀ hLag₁
    hZeroPlus hZeroMinus input output u hWeightPlus hWeightMinus hSpecPlus hSpecMinus hEnd S C F T hRotation c hc hSides hSide₀ hSide₁
    hv₀ hv₁ hPlanes hbg hRead
  refine ⟨planes,S,Ψ,L,B,hMap,hZero,hL,hB,⟨C⟩,?_⟩
  rw [hL.fderiv]
  exact hFred

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationFredholm.exists_actualMovingContinuationSection_fredholm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_actualMovingContinuationSection_fredholm

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
