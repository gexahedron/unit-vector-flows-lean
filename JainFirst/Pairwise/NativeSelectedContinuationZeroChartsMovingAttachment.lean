module

public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsSelectedHomeomorph
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsSelectedRecovery
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsMovingRegion
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsMovingReadout
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsFixedBoundary
public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsFeatureBound
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmMovingChart

/-! Plug the retained witnesses of the original prescribed-moving
continuation constructor into both directions of native zero recovery. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 JainFirst.Analysis JainFirst.Native.StripAnalysis NativeInterface.V2
open JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Pairwise.NativeSelectedContinuationFredholm JainFirst.Pairwise.NativeSelectedContinuationZeroCharts

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => ChordInterval × ChordInterval
local notation "Λ" => HilbertParameters

variable {D : Type} [Fintype D]
local notation "MoverTarget[" n "]" => CobordismFixedBoundaryAmbient (n → UnitSphere)
local notation "Target" => MoverTarget[D]
local notation "MoverModel[" n "]" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel n))
local notation "I" => MoverModel[D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Base" => CobordismFixedBoundaryFeatures Fibre A
local notation "Feature" => (Point × (ℝ × Base))
local notation "Y" => StripLp (E := Fibre) 4
local notation "Jet" => (Feature × (Point →L[ℝ] Feature))
local notation "i" => cobordismFixedBoundary_fullAmbientInclusion D

local instance movingZeroBaseNormedGroup : NormedAddCommGroup Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingZeroBaseNormedSpace : NormedSpace ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingZeroFeatureNormedSpace : NormedSpace ℝ Feature :=
  Prod.normedSpace
local instance movingZeroFeatureDerivativeNormedSpace : NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance movingZeroJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

local instance movingZeroFeatureComplete : CompleteSpace Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  exact FiniteDimensional.completeSpace ℝ Feature

local instance movingZeroJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable {R : ℝ} {hR : 0 < R} (window : NativeCylindricalTestWindow hR) (forward : Bool)

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ MoverModel[D] ∞ N₀ MoverTarget[D])
  (j₁ : SmoothEmbedding I₁ MoverModel[D] ∞ N₁ MoverTarget[D])
  (K₀ : Set ((UnitSphere × UnitSphere) × (D → UnitSphere)))
  (hj₀ : range j₀ = cobordismFixedBoundaryLower window.outgoingProfile K₀)
  {form : SmoothTwoForm MoverModel[D] MoverTarget[D]} (hω : form.IsNondegenerate)
  {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set MoverTarget[D]}
  (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (a₀ : Λ)
  {input output : C(ChordInterval, MoverTarget[D])}

local notation "Lower" => (fun c : ChordInterval ↦ cobordismFixedBoundaryLower (movingProfile window forward c) K₀)
local notation "Upper" => (fun _ : ChordInterval ↦ range j₁)

variable (u : ContinuationStrip (family.data a₀)
    (fun c : ChordInterval ↦ cobordismFixedBoundaryLower (movingProfile window forward c) K₀)
    (fun _ : ChordInterval ↦ range j₁) input output)
  (F : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D)
    (planarGaugePullbackCenter window forward u.map))
  (T : CobordismFixedBoundaryCompactTube (cobordismFixedBoundary_fullAmbientInclusion D)
    j₀ j₁ (planarGaugePullbackCenter window forward u.map) F.matrix)
  (v₀ : ∀ t, planarGaugePullbackCenter window forward u.map (t,chordStart) ∈ range j₀)
  (v₁ : ∀ t, planarGaugePullbackCenter window forward u.map (t,chordFinish) ∈ range j₁)
  (clock : C(ChordInterval,ℝ)) {δ : ℝ}

local notation "Plans" => cobordismFixedBoundaryTracePlanes j₀ j₁
  (planarGaugePullbackCenter window forward u.map) F.frame v₀ v₁
local notation "W" => StripW1p δ Plans 4

include hj₀ in
/-- Feed the exact `exists_planarGauge_nativeContinuationSection_withGeometry`
witnesses into the no-quotient local topology proof. The boundary graph is
the prescribed original lower track, not a respecified fixed lower trace. -/
theorem exists_movingContinuation_nativeZero_homeomorph_of_retainedChart
    (hj₁ : hω.IsLagrangianEmbedding I₁ j₁)
    {V Hv Nv : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace Hv] {Iv : ModelWithCorners ℝ V Hv} [Iv.Boundaryless]
    [TopologicalSpace Nv] [ChartedSpace Hv Nv] [IsManifold Iv ∞ Nv]
    (g : ℝ × Nv → Target) (hg : ContMDiff (𝓘(ℝ).prod Iv) I ∞ g)
    (hEmb : Manifold.IsSmoothEmbedding (𝓘(ℝ).prod Iv) (𝓘(ℝ, ℂ).prod I) ∞ (boundaryTrackGraph g))
    (hLag : ∀ s, hω.IsLagrangianEmbedding Iv (fun p ↦ g (s,p)))
    (hTrack : ∀ s, range (fun p ↦ g (s,p)) = Lower (stripParameter s))
    (hδ : 0 < δ) (hEnd : ContinuationStripFullEndJets u δ)
    (hAllEnd : ∀ a (v : ContinuationStrip (family.data a) Lower Upper input output),
      ContinuationStripFullEndJets v δ)
    (hIn : ContMDiffOn 𝓘(ℝ) I ∞ (input ∘ chordParameter) (Icc 0 1))
    (hOut : ContMDiffOn 𝓘(ℝ) I ∞ (output ∘ chordParameter) (Icc 0 1))
    (Raw S : SpatialStripTube I (M := Target) δ Plans)
    (Ψ : W × Λ → Y) (L : W →L[ℝ] Y) (Cav : ContinuationSectionCoefficients (Z := Jet) S family a₀ Ψ L)
    (hMap : S.map 0 = u.map) (hTube : Raw.compactTube = T.tube)
    (hGauge : S = Raw.postcomposeContinuationGauge (taperedContinuationTubeGauge window forward))
    (hEnds : ∀ x t, S.map x (chordStart,t) = output t ∧ S.map x (chordFinish,t) = input t)
    (hSides : ∀ x ∈ S.region, ∀ s,
      S.map x (stripParameter s,chordStart) ∈ Lower (stripParameter s) ∧ S.map x (stripParameter s,chordFinish) ∈ range j₁)
    (hCoreZero : ∀ x ∈ S.core, ∀ a, Ψ (x,a) = 0 ↔
      ∀ z ∈ Floer.openStrip, continuationNativeResidual (family.data a) (S.map x) z = 0)
    (hClock : ∀ s, clock (stripParameter s) = continuationBoundedLength 1 s)
    (hbg : let χ := stripMap (compactContinuationPhysicalFeature forward clock
        (cobordismFixedBoundaryFeature i (planarGaugePullbackCenter window forward u.map) F.matrix))
      ∀ z ∈ Floer.closedStrip, Cav.background z = (χ z, fderivWithin ℝ χ Floer.closedStrip z))
    (hRead : ∀ z ∈ Floer.closedStrip, ∀ v ∈ ball (0 : Fibre) S.radius,
      continuationPhysicalReadout window T.smoothReadout
        (stripMap (compactContinuationPhysicalFeature forward clock
          (cobordismFixedBoundaryFeature i (planarGaugePullbackCenter window forward u.map) F.matrix)) z,v)
        = i (S.tube (z,v)))
    (hClosed : IsClosed (L.range : Set Y)) (hFinite : FiniteDimensional ℝ L.ker) :
    ∃ (N : Set (W × Λ)) (P : Set (Λ × C(Square,Target))), IsOpen N ∧ (0,a₀) ∈ N ∧
      IsOpen P ∧ (a₀,u.map) ∈ P ∧
      ∃ e : {x : W × Λ // x ∈ N ∧ Ψ x = 0} ≃ₜ
        {q : Λ × C(Square,Target) // q ∈ P ∧
          ∃ v : ContinuationStrip (family.data q.1) Lower Upper input output, v.map = q.2},
      ∀ x, (e x).val = (x.val.2, S.map x.val.1) := by
  let rawMap := planarGaugePullbackCenter window forward u.map
  let base : C(Square, Base) := cobordismFixedBoundaryFeature i rawMap F.matrix
  let χ : C(Square, Feature) := compactContinuationPhysicalFeature forward clock base
  let p : Feature →L[ℝ] Base :=
    (ContinuousLinearMap.snd ℝ ℝ Base).comp (ContinuousLinearMap.snd ℝ Point (ℝ × Base))
  have hRawSmooth : ContDiffOn ℝ ∞ (stripMap base) Floer.closedStrip :=
    contDiffOn_cobordismFixedBoundary_physicalFeatures i rawMap F
      (planarGaugePullbackCenter_smooth window forward u.map u.smooth)
  have hχ : ContDiffOn ℝ ∞ (stripMap χ) Floer.closedStrip :=
    contDiffOn_compactContinuationPhysicalFeature forward clock hClock base hRawSmooth
  have hRawBound : ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (stripMap base) Floer.closedStrip z‖ ≤
      ‖p‖ * ‖Cav.background‖ :=
    continuation_projectedFeature_firstJet_bound (stripMap χ) hχ Cav.background hbg p
  let q : Feature × Fibre → A := continuationPhysicalReadout window T.smoothReadout
  have hq : ContDiff ℝ ∞ q := contDiff_continuationPhysicalReadout window T.readout_smooth
  let incl : C(Target,A) := ⟨i,(i).contMDiff.continuous⟩
  have hRecover := exists_regionalZero_of_nearby_movingContinuation window forward j₀ j₁ K₀ hj₀
    family a₀ u F T v₀ v₁
    (mul_nonneg (norm_nonneg p) (norm_nonneg Cav.background)) hRawBound Raw hTube S hGauge Ψ hCoreZero
    hIn hOut hEnd hAllEnd
  have hReadTopology := exists_gaugedContinuation_continuous_valueReadout u.map Raw S
    (taperedContinuationTubeGauge window forward) hGauge
    (planarGaugePullbackCenter window forward)
    (continuous_planarGaugePullbackCenter window forward)
    (planarGaugePullbackCenter_push window forward)
    (T.exists_continuation_continuous_valueReadout Raw hTube)
  let _ : Nonempty Target := ⟨u.map (chordStart,chordStart)⟩
  obtain ⟨Oa,hOa,hiO,_,ρ,hρ,hleft⟩ := (i).exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  have hBoundary (x : W) (hx : x ∈ S.region) (a : Λ)
      (hw : IsWeakCauchyRiemannOn 4 complexClosedStrip
        (fun z v ↦ Cav.principal (a,Cav.background (z.re,z.im),v))
        (fun z v ↦ -Cav.zeroth (a,Cav.background (z.re,z.im),v))
        (fun z ↦ S.fullBoundedValue x (z.re,z.im)))
      (hi : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.map x)) Floer.openStrip) :
      ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (S.map x)) Floer.closedStrip := by
    let principal : Point → Fibre → Fibre →L[ℝ] Fibre := fun z v ↦ Cav.principal (a,Cav.background z,v)
    let lower : Point → Fibre → Fibre := fun z v ↦ Cav.zeroth (a,Cav.background z,v)
    have hCoeff (w : Point) (hw₀ : w ∈ Floer.openStrip) (v : Fibre) (hv : v ∈ ball (0 : Fibre) S.radius) :
        principal w v = S.continuationPrincipalInFrame (family.data a) w v ∧
          lower w v = S.continuationZerothResidualInFrame (family.data a) w v :=
      ⟨Cav.principal_native a w hw₀ v hv,Cav.zeroth_native a w hw₀ v hv⟩
    have hLower (s : ℝ) :
        ((s : ℂ), stripMap (S.map x) (stripBoundaryPoint false (s : ℂ))) ∈
          range (boundaryTrackGraph g) := by
      have hh : S.map x (stripParameter s,chordStart) ∈ range (fun p ↦ g (s,p)) := by
        rw [hTrack]
        exact (hSides x hx s).1
      obtain ⟨p,hp⟩ := hh
      refine ⟨(s,p),Prod.ext rfl ?_⟩
      rw [stripBoundaryPoint_ofReal]
      have h₀ : chordParameter 0 = chordStart := projIcc_of_mem zero_le_one chordStart.property
      change g (s,p) = S.map x (stripParameter (1 * s),chordParameter 0)
      rw [one_mul,h₀]
      exact hp
    have hUpper (s : ℝ) :
        stripMap (S.map x) (stripBoundaryPoint true (s : ℂ)) ∈ range j₁ := by
      rw [stripBoundaryPoint_ofReal]
      have h₁ : chordParameter 1 = chordFinish := projIcc_of_mem zero_le_one chordFinish.property
      change S.map x (stripParameter ((-1) * s),chordParameter 1) ∈ range j₁
      rw [h₁]
      exact (hSides x hx ((-1) * s)).2
    intro w hw₀
    rcases w with ⟨s,t⟩
    change 0 ≤ t ∧ t ≤ 1 at hw₀
    rcases eq_or_lt_of_le hw₀.1 with h0 | h0
    · subst t
      exact continuation_completed_physicallySmooth_at_track_edge S x hx (family.data a) hω
        principal lower hCoeff hw g hg hEmb hLag false s hLower
    rcases eq_or_lt_of_le hw₀.2 with h1 | h1
    · subst t
      exact continuation_completed_physicallySmooth_at_fixed_edge S x hx (family.data a) hω
        principal lower hCoeff hw j₁ hj₁ true s hUpper
    have h : (s,t) ∈ Floer.openStrip := ⟨h0,h1⟩
    exact ((hi _ h).contMDiffAt ((isOpen_Ioo.preimage continuous_snd).mem_nhds h)).contMDiffWithinAt
  have hSides' := continuation_selected_compactified_sides (S := S) u hEnds hSides
  have hNative := continuation_native_of_selected_completed_zero u Cav hδ hMap hEnd hIn hOut i ρ
    hOa hρ hiO hleft χ hχ q hq hRead ‖Cav.background‖ (norm_nonneg _)
    (continuation_feature_firstJet_bound (stripMap χ) Cav.background hbg)
    hCoreZero hEnds hSides' hBoundary
  exact exists_continuation_nativeZero_homeomorph_of_sameChart u incl Cav hδ.le hMap hClosed hFinite
    hRecover hNative hReadTopology

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
