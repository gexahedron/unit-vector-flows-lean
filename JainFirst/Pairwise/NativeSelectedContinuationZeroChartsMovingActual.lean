module

public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsMovingAttachment
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsMovingTrack
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmMovingActual

/-! Prescribed moving continuation: the same-chart Fredholm input and actual
boundary regularity both use the literally selected planar taper. The section,
both physical endpoints, admissible parameters and weight are not re-selected. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationZeroCharts

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2 Unconditional.ContinuationData Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Pairwise.NativeSelectedContinuationSection JainFirst.Pairwise.NativeSelectedContinuationFredholm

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

local instance movingLocalZeroBaseNormedGroup : NormedAddCommGroup Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingLocalZeroBaseNormedSpace : NormedSpace ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingLocalZeroFeatureNormedSpace : NormedSpace ℝ Feature :=
  Prod.normedSpace
local instance movingLocalZeroFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance movingLocalZeroJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

local instance movingLocalZeroFeatureComplete : CompleteSpace Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  exact FiniteDimensional.completeSpace ℝ Feature

local instance movingLocalZeroJetProper : ProperSpace Jet := by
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

/-- The selected moving-brane original chart carries the literal compact-open
family topology and the Fredholm fixed-state derivative simultaneously. -/
theorem exists_actualMovingContinuation_localZeroChart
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
      (fun _ ↦ range j₁) input.val output.val), ContinuationStripFullEndJets v δ) :
    ∃ (planes : Bool → ℝ → Submodule ℝ Fibre) (S : SpatialStripTube I (M := Target) δ planes)
      (Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := Fibre) 4)
      (L : StripW1p δ planes 4 →L[ℝ] StripLp (E := Fibre) 4)
      (B : HilbertParameters →L[ℝ] StripLp (E := Fibre) 4),
      S.map 0 = u.map ∧ Ψ (0,a₀) = 0 ∧
      ContDiffOn ℝ ∞ Ψ (S.region ×ˢ (univ : Set HilbertParameters)) ∧
      HasFDerivAt (fun b ↦ Ψ (b,a₀)) L 0 ∧ HasFDerivAt Ψ (L.coprod B) (0,a₀) ∧ L.IsFredholm ∧
      Nonempty (ContinuationSectionCoefficients (Z := Jet) S family a₀ Ψ L) ∧
      (∀ x ∈ S.core, ∀ b, Ψ (x,b) = 0 ↔
        ∀ z ∈ Floer.openStrip, continuationNativeResidual (family.data b) (S.map x) z = 0) ∧
      ∃ (N : Set (StripW1p δ planes 4 × HilbertParameters)) (P : Set (HilbertParameters × C(Square,Target))),
        IsOpen N ∧ (0,a₀) ∈ N ∧ IsOpen P ∧ (a₀,u.map) ∈ P ∧
        ∃ e : {x : StripW1p δ planes 4 × HilbertParameters // x ∈ N ∧ Ψ x = 0} ≃ₜ
          {q : HilbertParameters × C(Square,Target) // q ∈ P ∧
            ∃ v : ContinuationStrip (family.data q.1)
              (fun t ↦ cobordismFixedBoundaryLower (NativeCylindricalSelectedComparison.movingProfile W forward t) K₀)
              (fun _ ↦ range j₁) input.val output.val, v.map = q.2},
        ∀ x, (e x).val = (x.val.2, S.map x.val.1) := by
  obtain ⟨planes,S,Ψ,L,B,hMap,hEnds,hSides,hSide₀,hSide₁,hSmooth,hZero,hL,hB,_,_,_,hCoreZero,
      F,T,c,Raw,hv₀,hv₁,C,hPlanes,hTube,_,_,hGauge,_,_,hc,hbg,hRead,hRotation⟩ :=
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
  subst planes
  refine ⟨_,S,Ψ,L,B,hMap,hZero,hSmooth,hL,hB,hFred,⟨C⟩,hCoreZero,?_⟩
  exact exists_movingContinuation_nativeZero_homeomorph_of_retainedChart W forward j₀ j₁ K₀
    hj₀ hω.isNondegenerate family a₀ u F T hv₀ hv₁ c
    hLagUpper g hg hEmb hLag hTrack hPos.1 hEnd hAllEnd
    input.property.2.2.1 output.property.2.2.1 Raw S Ψ L C hMap hTube hGauge hEnds hSides hCoreZero
    hc hbg hRead hFred.isClosed_range hFred.finite_ker

end JainFirst.Pairwise.NativeSelectedContinuationZeroCharts
