module

public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsSelectedHomeomorph
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsSelectedRecovery
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsFixedRegion
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsFixedBoundary
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsFeatureBound
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactChart

/-! Plug the retained witnesses of the original compact sphere-product
continuation constructor into both directions of native zero recovery. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationZeroCharts

open Floer Floer.V4 JainFirst.Analysis JainFirst.Native.StripAnalysis NativeInterface.V2
open JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => ChordInterval × ChordInterval
local notation "Λ" => HilbertParameters

variable {D : Type} [Fintype D]
local notation "CompactTarget[" n "]" => (n → UnitSphere)
local notation "Target" => CompactTarget[D]
local notation "I" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "A" => (D → Vec3)
local notation "Base" => CobordismFixedBoundaryFeatures Fibre A
local notation "Feature" => (ℝ × Base)
local notation "Jet" => (Feature × (Point →L[ℝ] Feature))
local notation "Y" => StripLp (E := Fibre) 4
local notation "i" => cobordismFixedBoundary_sphereProductInclusion D

local instance compactZeroFeatureComplete : CompleteSpace Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  exact FiniteDimensional.completeSpace ℝ Feature

local instance compactZeroJetProper : ProperSpace Jet := by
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
  (j₀ : SmoothEmbedding I₀ (sphereProductModel D) ∞ N₀ CompactTarget[D])
  (j₁ : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ CompactTarget[D])
  {form : SmoothTwoForm (sphereProductModel D) CompactTarget[D]} (hω : form.IsNondegenerate)
  {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set CompactTarget[D]}
  (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (a₀ : Λ)
  {input output : C(ChordInterval, CompactTarget[D])}

local notation "Lower" => (fun _ : ChordInterval ↦ range j₀)
local notation "Upper" => (fun _ : ChordInterval ↦ range j₁)

variable (u : ContinuationStrip (family.data a₀)
    (fun _ : ChordInterval ↦ range j₀) (fun _ : ChordInterval ↦ range j₁) input output)
  (F : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_sphereProductInclusion D) u.map)
  (T : CobordismFixedBoundaryCompactTube (cobordismFixedBoundary_sphereProductInclusion D)
    j₀ j₁ u.map F.matrix)
  (clock : C(ChordInterval,ℝ)) {δ : ℝ}

local notation "Planes" => cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper
local notation "W" => StripW1p δ Planes 4

/-- This consumer accepts the exact metadata of
`exists_fixedSphereProduct_nativeContinuationSection_withGeometry` and the
closed-range/finite-kernel facts for its emitted state operator. Its map is
literal on the original compactified strip and fixed branes. -/
theorem exists_fixedContinuation_nativeZero_homeomorph_of_retainedChart
    (hj₀ : hω.IsLagrangianEmbedding I₀ j₀) (hj₁ : hω.IsLagrangianEmbedding I₁ j₁)
    (hδ : 0 < δ) (hEnd : ContinuationStripFullEndJets u δ)
    (hAllEnd : ∀ a (v : ContinuationStrip (family.data a) Lower Upper input output),
      ContinuationStripFullEndJets v δ)
    (hIn : ContMDiffOn 𝓘(ℝ) I ∞ (input ∘ chordParameter) (Icc 0 1))
    (hOut : ContMDiffOn 𝓘(ℝ) I ∞ (output ∘ chordParameter) (Icc 0 1))
    (S : SpatialStripTube I (M := Target) δ Planes)
    (Ψ : W × Λ → Y) (L : W →L[ℝ] Y) (Cav : ContinuationSectionCoefficients (Z := Jet) S family a₀ Ψ L)
    (hMap : S.map 0 = u.map) (hTube : S.compactTube = T.tube)
    (hEnds : ∀ x t, S.map x (chordStart,t) = output t ∧ S.map x (chordFinish,t) = input t)
    (hSides : ∀ x ∈ S.region, ∀ s,
      S.map x (stripParameter s,chordStart) ∈ range j₀ ∧ S.map x (stripParameter s,chordFinish) ∈ range j₁)
    (hCoreZero : ∀ x ∈ S.core, ∀ a, Ψ (x,a) = 0 ↔
      ∀ z ∈ Floer.openStrip, continuationNativeResidual (family.data a) (S.map x) z = 0)
    (hClock : ∀ s, clock (stripParameter s) = continuationBoundedLength 1 s)
    (hbg : let ℓ : C(Square,ℝ) := ⟨clock ∘ Prod.fst, clock.continuous.comp continuous_fst⟩
      let χ := stripMap (ℓ.prodMk (cobordismFixedBoundaryFeature i u.map F.matrix))
      ∀ z ∈ Floer.closedStrip, Cav.background z = (χ z, fderivWithin ℝ χ Floer.closedStrip z))
    (hRead : ∀ z ∈ Floer.closedStrip, ∀ v ∈ ball (0 : Fibre) S.radius,
      T.smoothReadout (cobordismFixedBoundary_physicalFeatures i u.map F.matrix z,v) = i (S.tube (z,v)))
    (hClosed : IsClosed (L.range : Set Y)) (hFinite : FiniteDimensional ℝ L.ker) :
    ∃ (N : Set (W × Λ)) (P : Set (Λ × C(Square,Target))), IsOpen N ∧ (0,a₀) ∈ N ∧
      IsOpen P ∧ (a₀,u.map) ∈ P ∧
      ∃ e : {x : W × Λ // x ∈ N ∧ Ψ x = 0} ≃ₜ
        {q : Λ × C(Square,Target) // q ∈ P ∧
          ∃ v : ContinuationStrip (family.data q.1) Lower Upper input output, v.map = q.2},
      ∀ x, (e x).val = (x.val.2, S.map x.val.1) := by
  let ℓ : C(Square, ℝ) := ⟨clock ∘ Prod.fst, clock.continuous.comp continuous_fst⟩
  let base : C(Square, Base) := cobordismFixedBoundaryFeature i u.map F.matrix
  let χ : C(Square, Feature) := ℓ.prodMk base
  let p := ContinuousLinearMap.snd ℝ ℝ Base
  have hRawSmooth : ContDiffOn ℝ ∞ (stripMap base) Floer.closedStrip :=
    contDiffOn_cobordismFixedBoundary_physicalFeatures i u.map F u.smooth
  have hClockSmooth : ContDiffOn ℝ ∞ (stripMap ℓ) Floer.closedStrip := by
    change ContDiffOn ℝ ∞ (fun z : Point ↦ clock (stripParameter z.1)) Floer.closedStrip
    simp only [hClock]
    exact ((contDiff_continuationBoundedLength 1).comp contDiff_fst).contDiffOn
  have hχ : ContDiffOn ℝ ∞ (stripMap χ) Floer.closedStrip := hClockSmooth.prodMk hRawSmooth
  have hRawBound : ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (stripMap base) Floer.closedStrip z‖ ≤
      ‖p‖ * ‖Cav.background‖ :=
    continuation_projectedFeature_firstJet_bound (stripMap χ) hχ Cav.background hbg p
  let q : Feature × Fibre → A := fun x ↦ T.smoothReadout (x.1.2,x.2)
  have hq : ContDiff ℝ ∞ q := T.readout_smooth.comp (contDiff_fst.snd.prodMk contDiff_snd)
  let incl : C(Target,A) := ⟨i,(i).contMDiff.continuous⟩
  have hRecover := exists_regionalZero_of_nearby_fixedContinuation family a₀ u F T
    (mul_nonneg (norm_nonneg p) (norm_nonneg Cav.background)) hRawBound S hTube Ψ hCoreZero
    hIn hOut hEnd hAllEnd
  have hReadTopology := T.exists_continuation_continuous_valueReadout S hTube
  let _ : Nonempty Target := ⟨u.map (chordStart,chordStart)⟩
  obtain ⟨Oa,hOa,hiO,_,ρ,hρ,hleft⟩ := (i).exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  have hBoundary (x : W) (hx : x ∈ S.region) (a : Λ)
      (hw : IsWeakCauchyRiemannOn 4 complexClosedStrip
        (fun z v ↦ Cav.principal (a,Cav.background (z.re,z.im),v))
        (fun z v ↦ -Cav.zeroth (a,Cav.background (z.re,z.im),v))
        (fun z ↦ S.fullBoundedValue x (z.re,z.im)))
      (hi : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.map x)) Floer.openStrip) :
      ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.map x)) Floer.closedStrip :=
    fixedContinuation_physicalSmooth_closedStrip S x hx (family.data a) hω
      (fun z v ↦ Cav.principal (a,Cav.background z,v)) (fun z v ↦ Cav.zeroth (a,Cav.background z,v))
      (fun z hz v hv ↦ ⟨Cav.principal_native a z hz v hv,Cav.zeroth_native a z hz v hv⟩)
      hw j₀ j₁ hj₀ hj₁ (hSides x hx) hi
  have hSides' := continuation_selected_compactified_sides (S := S) u hEnds hSides
  have hNative := continuation_native_of_selected_completed_zero u Cav hδ hMap hEnd hIn hOut i ρ
    hOa hρ hiO hleft χ hχ q hq hRead ‖Cav.background‖ (norm_nonneg _)
    (continuation_feature_firstJet_bound (stripMap χ) Cav.background hbg)
    hCoreZero hEnds hSides' hBoundary
  exact exists_continuation_nativeZero_homeomorph_of_sameChart u incl Cav hδ.le hMap hClosed hFinite
    hRecover hNative hReadTopology

end JainFirst.Pairwise.NativeSelectedContinuationZeroCharts
