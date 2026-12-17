module

public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformSections
public import JainFirst.Pairwise.NativeSelectedContinuationSectionMoving
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmMovingActual
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-!
# Framed physical sections on the edge-first ambient with data fixed before the centre (R5)

Blueprint action `continuation-maps--breaking-uniform-frames` (lane `continuation_breaking_frames`),
moving constructor `selectedMoving` (agent `cbf-m`).

The published moving section `exists_planarGauge_nativeContinuationSection` (centred at a solution)
pulls the centre back by the planar gauge (`planarGaugePullbackCenter`), builds a compact native tube
about the pulled-back map (whose lower boundary lies on the FIXED outgoing brane `range j₀`), retains it
in a weighted tube and pushes the tube forward by `taperedContinuationTubeGauge`; the readout is
`continuationPhysicalReadout` and the coefficient feature `compactContinuationPhysicalFeature`. Its tube
radius, readout and coefficient domain are chosen from ONE centre.

`exists_uniformMovingSections` runs the same pipeline with every choice made ONCE from fixed compact
data, before any centre is given, and states its conclusion in STRUCTURED form (the retained
features of every section are literally those of the given frame of the pulled-back centre) (the uniform compact tube `exists_uniformCompactNativeTube` and the
uniform coefficient domain `exists_uniformCoefficientDomain` of UniformTube.lean, which are generic in
the embedding and need no compactness of the ambient): ONE `FixedCoefficients` datum `A` such that every
centre `P` (not necessarily a solution) whose pulled-back map carries an ambient frame with features in
a compact set `KF` of actual features, boundary positions in compact sets `K₀`, `K₁`, ambient position
and frame derivatives bounded by `Bv`, `Bf`, the full ends `output`, `input` and residual vanishing off a
bounded window, has a framed physical section `FramedSectionAt … A P` (restored section, Restored.lean),
with the moving tracks and the published moving branes `movingEndBrane`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeCylindricalSelectedComparison JainFirst.Pairwise.NativeSelectedContinuationFredholm
open JainFirst.Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "S₀" => Floer.closedStrip

section Moving

variable {D : Type} [Fintype D]

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Amb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Base" => CobordismFixedBoundaryFeatures ((ℂ × (R² × R²)) × (D → R²))
  ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Feature" => (Point × (ℝ × CobordismFixedBoundaryFeatures ((ℂ × (R² × R²)) × (D → R²))
  ((ℂ × (Vec3 × Vec3)) × (D → Vec3))))
local notation "Jet" => ((Point × (ℝ × CobordismFixedBoundaryFeatures ((ℂ × (R² × R²)) × (D → R²))
  ((ℂ × (Vec3 × Vec3)) × (D → Vec3)))) × (Point →L[ℝ] (Point × (ℝ × CobordismFixedBoundaryFeatures
    ((ℂ × (R² × R²)) × (D → R²)) ((ℂ × (Vec3 × Vec3)) × (D → Vec3))))))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

local instance movingSectionsBaseNormedGroup : NormedAddCommGroup Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingSectionsBaseNormedSpace : NormedSpace ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance movingSectionsFeatureNormedSpace : NormedSpace ℝ Feature := Prod.normedSpace
local instance movingSectionsFeatureDerivativeNormedSpace :
    NormedSpace ℝ (Point →L[ℝ] Feature) := by
  let _ : SMulCommClass ℝ ℝ Feature := smulCommClass_self ℝ Feature
  exact ContinuousLinearMap.toNormedSpace
local instance movingSectionsJetNormedSpace : NormedSpace ℝ Jet := Prod.normedSpace

set_option synthInstance.maxHeartbeats 160000 in
/-- The derivative space of moving features is finite-dimensional. -/
local instance movingSectionsDerivFinite : FiniteDimensional ℝ (Point →L[ℝ] Feature) := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  exact ContinuousLinearMap.finiteDimensional
local instance movingSectionsDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The moving jet space is proper (finite-dimensional). -/
local instance movingSectionsJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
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

/-- The vertical derivative of the physical readout at the centre of a feature: the derivative of the
planar motion composed with the fibre derivative of the base readout. -/
theorem vertical_continuationPhysicalReadout (readout : Base × Fibre → Amb)
    (hro : ContDiff ℝ ∞ readout) (x : Feature) :
    vertical (continuationPhysicalReadout W readout) (x, 0) =
      (fderiv ℝ (planarGaugeAmbientMotion W x.2.1) (readout (x.2.2, 0))).comp
        (fiberDerivative readout (x.2.2, 0)) := by
  let g := continuationPhysicalReadout W readout
  let m : Amb → Amb := planarGaugeAmbientMotion W x.2.1
  have hv := hasFDerivAt_fiberDerivative readout (hro.differentiable (by simp) (x.2.2, 0))
  have hg := hasFDerivAt_fiberDerivative g
    ((contDiff_continuationPhysicalReadout W hro).differentiable (by simp) (x, 0))
  have hm : ContDiff ℝ ∞ m :=
    (contDiff_planarGaugeAmbientMotion W).comp (contDiff_const.prodMk contDiff_id)
  have hcomp := (hm.differentiable (by simp) (readout (x.2.2, 0))).hasFDerivAt.comp (0 : Fibre) hv
  simpa only [vertical, fiberDerivative] using hg.unique hcomp

/-- **Uniform framed physical sections on the edge-first ambient.** One `FixedCoefficients` datum and
one bounded clock `ℓc`, chosen from the fixed compact data only, carry a framed physical section about
EVERY centre in the controlled class, with the moving tracks and the published moving branes
(STRUCTURED conclusion): the features of the section at a centre `P` whose planar-gauge pullback
carries the ambient frame `Fr` are literally `compactContinuationPhysicalFeature forward ℓc`
of the frame features of `Fr` along the pullback; the frame part of a fixed feature is its last
component and lies in `KF`; the readout is the physical readout `continuationPhysicalReadout W` of a
fixed smooth base readout whose value and vertical derivative at the centre of every feature of `KF`
are its position and frame matrix. -/
theorem exists_uniformMovingSections
    (j₀ : SmoothEmbedding I₀ IM ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ IM ∞ N₁ Target)
    [Nonempty N₀] [Nonempty N₁]
    (K₀ : Set ((UnitSphere × UnitSphere) × (D → UnitSphere)))
    (hj₀ : range j₀ = cobordismFixedBoundaryLower W.outgoingProfile K₀)
    (hLower : ∀ t, (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀)
      chordStart t).support =
        cobordismFixedBoundaryLower (NativeCylindricalSelectedComparison.movingProfile W forward t) K₀)
    (hUpper : ∀ t, (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁)
      chordFinish t).support = range j₁)
    {form : SmoothTwoForm IM Target} (hω : form.IsNondegenerate)
    {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K' : Set Target}
    (family : Unconditional.ContinuationData.AdmissibleContinuationFamily D₀ Pminus Pplus O K')
    (a₀ : Λ) {δ : ℝ} (hδ : 0 ≤ δ)
    {KF : Set Base} (hKF : IsCompact KF) (hKFact : ∀ f ∈ KF, ActualFrameFeature incl f)
    {Λ' : ℝ} (hΛ : ∀ f ∈ KF, ‖f.2.2‖ ≤ Λ')
    {Kb₀ Kb₁ : Set Amb} (hKb₀ : IsCompact Kb₀) (hKb₀i : Kb₀ ⊆ range (incl ∘ j₀))
    (hKb₁ : IsCompact Kb₁) (hKb₁i : Kb₁ ⊆ range (incl ∘ j₁)) (Bv Bf : ℝ) :
    ∃ (A : FixedCoefficients (cobordismFixedBoundary_fullAmbientInclusion D) Feature)
      (ℓc : C(ChordInterval, ℝ)),
      (∀ s, ℓc (stripParameter s) = continuationBoundedLength 1 s) ∧
      (∀ f, A.frameFeature f = f.2.2) ∧ (∀ f ∈ A.featureSet, f.2.2 ∈ KF) ∧
      (∃ readout₀ : Base × Fibre → Amb, ContDiff ℝ ∞ readout₀ ∧
        A.readout = continuationPhysicalReadout W readout₀ ∧
        ∀ f ∈ KF, readout₀ (f, 0) = f.2.1 ∧
          (fderiv ℝ readout₀ (f, 0)).comp (ContinuousLinearMap.inr ℝ Base Fibre) = f.2.2) ∧
      ∀ (P : C(Square, Target))
      (_hP : ContMDiffOn 𝓘(ℝ, Point) IM ∞ (stripMap P) S₀)
      (_h₀ : ∀ c, P (c, chordStart) ∈
        cobordismFixedBoundaryLower (NativeCylindricalSelectedComparison.movingProfile W forward c) K₀)
      (_h₁ : ∀ c, P (c, chordFinish) ∈ range j₁)
      (Fr : CobordismFixedBoundaryAmbientFrame incl (planarGaugePullbackCenter W forward P)),
      (∀ q, cobordismFixedBoundaryFeature incl (planarGaugePullbackCenter W forward P)
        Fr.matrix q ∈ KF) →
      (∀ s, incl (planarGaugePullbackCenter W forward P (s, chordStart)) ∈ Kb₀) →
      (∀ s, incl (planarGaugePullbackCenter W forward P (s, chordFinish)) ∈ Kb₁) →
      (∀ z ∈ S₀, ‖fderivWithin ℝ (fun z ↦
        incl (stripMap (planarGaugePullbackCenter W forward P) z)) S₀ z‖ ≤ Bv) →
      (∀ z ∈ S₀, ‖fderivWithin ℝ (stripMap Fr.matrix) S₀ z‖ ≤ Bf) →
      ∀ (input output : C(ChordInterval, Target)),
      (∀ t, P (chordStart, t) = output t ∧ P (chordFinish, t) = input t) →
      ∀ a b : ℝ, (∀ z ∈ Floer.openStrip, z.1 ∉ Icc a b →
        continuationNativeResidual (family.data a₀) P z = 0) →
      ∃ Wf : FramedSectionAt (family.data a₀) δ
        (fun c ↦ cobordismFixedBoundaryLower
          (NativeCylindricalSelectedComparison.movingProfile W forward c) K₀)
        (fun _ ↦ range j₁)
        (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀) chordStart)
        (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁) chordFinish)
        input output A P,
        Wf.features = compactContinuationPhysicalFeature forward ℓc
          (cobordismFixedBoundaryFeature incl (planarGaugePullbackCenter W forward P) Fr.matrix) := by
  let _ : Nonempty Target := ⟨j₀ (Classical.arbitrary N₀)⟩
  -- the uniform compact tube and readout
  obtain ⟨rT, readout, hrT, hro, hroKF, hTube⟩ :=
    exists_uniformCompactNativeTube incl j₀ j₁ hKF hKFact hΛ hKb₀ hKb₀i hKb₁ hKb₁i
  -- the fixed clocks
  obtain ⟨ℓc, hℓc, _, _⟩ := exists_continuationBoundedLength_compactification (R := 1) zero_le_one
  obtain ⟨BL, _, hBL⟩ := exists_continuationBoundedLength_firstJetBound
  obtain ⟨BR, _, hBR⟩ := exists_taperedGaugeClock_firstJetBound forward
  let Bχ : ℝ := max (max BL 1) (max BR (max 1 (max Bv Bf)))
  -- the physical readout, the clock and the ambient retraction
  let q : Feature × Fibre → Amb := continuationPhysicalReadout W readout
  have hq : ContDiff ℝ ∞ q := contDiff_continuationPhysicalReadout W hro
  obtain ⟨Oa, hOa, hiO, _, ρ, hρ, hleft⟩ := (cobordismFixedBoundary_fullAmbientInclusion D).exists_contMDiffOn_retraction isOpen_univ
    (subset_univ _)
  -- the fixed compact feature and jet sets
  let τc : C(Square, ℝ) := ⟨taperedGaugeClock forward, continuous_taperedGaugeClock forward⟩
  let KFeat : Set Feature :=
    (range ℓc ×ˢ Icc (0 : ℝ) 1) ×ˢ (range τc ×ˢ KF)
  have hKFeat : IsCompact KFeat :=
    ((isCompact_range ℓc.continuous).prod isCompact_Icc).prod
      ((isCompact_range τc.continuous).prod hKF)
  let KJ : Set Jet := KFeat ×ˢ closedBall (0 : Point →L[ℝ] Feature) Bχ
  have hKJ : IsCompact KJ := hKFeat.prod (isCompact_closedBall _ _)
  have hCenter : ∀ x ∈ KJ, Injective (vertical q (x.1, 0)) ∧ q (x.1, 0) ∈ Oa := by
    intro x hx
    obtain ⟨⟨-, -, hf⟩, -⟩ := hx
    rw [vertical_continuationPhysicalReadout W readout hro x.1, (hroKF _ hf).1]
    obtain ⟨y, hy, e, he⟩ := hKFact _ hf
    refine ⟨(injective_fderiv_planarGaugeAmbientMotion W _ _).comp ?_, ?_⟩
    · intro v w hvw
      apply e.injective
      apply (cobordismFixedBoundary_fullAmbientInclusion D).isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) y
      rwa [← he, ← he]
    · change planarGaugeAmbientMotion W x.1.2.1 (readout (x.1.2.2, 0)) ∈ Oa
      rw [(hroKF _ hf).2, ← hy, planarGaugeAmbientMotion_inclusion]
      exact hiO (mem_range_self _)
  obtain ⟨U, r, hU, hKJU, hr, hrle, hDom⟩ := exists_uniformCoefficientDomain q hq hOa hKJ hCenter hrT
  -- the coefficients of the member
  let J := continuationSpatialAmbientStructure incl ρ D₀.complexStructure
  let XH := selectedContinuationAmbientHamiltonian incl ρ family
  let G := principal q Prod.fst J
  let H := zeroth q Prod.fst J XH
  have hJ : ContDiffOn ℝ ∞ J (univ ×ˢ Oa) :=
    contDiffOn_continuationSpatialAmbientStructure incl ρ D₀.complexStructure hOa (cobordismFixedBoundary_fullAmbientInclusion D).contMDiff hρ
  have hXH : ContDiffOn ℝ ∞ XH (univ ×ˢ Oa) :=
    contDiffOn_selectedContinuationAmbientHamiltonian incl ρ family hω (cobordismFixedBoundary_fullAmbientInclusion D).contMDiff hρ
  obtain ⟨hG₀, hH₀⟩ := contDiffOn_coefficients q Prod.fst hq contDiff_fst hJ hXH
  have hBχ0 : (0 : ℝ) ≤ Bχ := zero_le_one.trans ((le_max_right BL 1).trans (le_max_left _ _))
  let A : FixedCoefficients (cobordismFixedBoundary_fullAmbientInclusion D) Feature :=
    { radius := r
      radius_pos := hr
      domain := U
      domain_open := hU
      principal := fun p ↦ G (a₀, p)
      zeroth := fun p ↦ H (a₀, p)
      principal_smooth := (contDiffOn_coeff_freeze a₀ hG₀).mono hDom
      zeroth_smooth := (contDiffOn_coeff_freeze a₀ hH₀).mono hDom
      readout := q
      readout_smooth := hq
      featureSet := KFeat
      featureSet_compact := hKFeat
      frameFeature := ⟨fun x ↦ x.2.2, continuous_snd.comp continuous_snd⟩
      frameNormBound := Λ'
      featureSet_actual := fun f hf ↦ hKFact f.2.2 hf.2.2
      featureSet_frameNorm := fun f hf ↦ hΛ f.2.2 hf.2.2
      readout_injective := fun f hf ↦ (hCenter (f, 0) ⟨hf, mem_closedBall_self hBχ0⟩).1
      jetBound := Bχ
      backgroundSet := KJ
      backgroundSet_eq := rfl
      backgroundSet_compact := hKJ
      backgroundSet_subset := hKJU
      readout_injective_ball := fun f hf w hw ↦ by
        have hm : (((f, 0) : Jet), w) ∈ U ×ˢ ball (0 : Fibre) r :=
          ⟨hKJU ⟨hf, mem_closedBall_self hBχ0⟩, hw⟩
        exact (hDom hm).1 }
  refine ⟨A, ℓc, hℓc, fun _ ↦ rfl, fun f hf ↦ hf.2.2,
    ⟨readout, hro, rfl, fun f hf ↦ ⟨(hroKF f hf).2, (hroKF f hf).1⟩⟩,
    fun P hP h₀ h₁ Fr hfeat hb₀ hb₁ hvd hFd input output hends a b hres ↦ ?_⟩
  let v := planarGaugePullbackCenter W forward P
  have hv : ContMDiffOn 𝓘(ℝ, Point) IM ∞ (stripMap v) S₀ :=
    planarGaugePullbackCenter_smooth W forward P hP
  have hv₀ (c : ChordInterval) : v (c, chordStart) ∈ range j₀ := by
    rw [hj₀]
    exact planarGaugePullbackCenter_lower W forward P c K₀ (h₀ c)
  have hv₁ (c : ChordInterval) : v (c, chordFinish) ∈ range j₁ := by
    change planarGaugePullbackCenter W forward P (c, chordFinish) ∈ range j₁
    rw [planarGaugePullbackCenter_upper]
    exact h₁ c
  -- the uniform compact tube about the pulled-back centre
  obtain ⟨T, hTr, hTro⟩ := hTube v Fr.matrix Fr.frame Fr.matrix_eq hfeat hb₀ hb₁
  obtain ⟨S, hCompact, hRad, hCenterMap, _, hEnds, hSides⟩ :=
    exists_nativeContinuationWeightedTube_retainingCompact incl j₀ j₁ v Fr.matrix Fr.frame
      Fr.matrix_eq hv₀ hv₁ hv Fr.matrix_smooth T r hr (hrle.trans hTr.ge) δ hδ
  let g : ContinuationTubeGauge IM (M := Target) := taperedContinuationTubeGauge W forward
  let S' := S.postcomposeContinuationGauge g
  have hpush (p : Square) : g.action p (v p) = P p := planarGaugePullbackCenter_push W forward P p
  have hRad' : S'.radius = r := hRad
  have hMap' : S'.map 0 = P := by
    refine ContinuousMap.ext fun p ↦ ?_
    rw [show S'.map 0 p = _ from S.postcomposeContinuationGauge_map_apply g 0 p, hCenterMap, hpush]
  have hEnds' (x : StripW1p δ (cobordismFixedBoundaryTracePlanes j₀ j₁ v Fr.frame hv₀ hv₁) 4)
      (t : ChordInterval) : S'.map x (chordStart, t) = output t ∧
        S'.map x (chordFinish, t) = input t := by
    simp only [S', SpatialStripTube.postcomposeContinuationGauge_map_apply, (hEnds x t).1,
      (hEnds x t).2, hpush]
    exact hends t
  have hSides' : ∀ x ∈ S'.region, ∀ s,
      S'.map x (stripParameter s, chordStart) ∈ cobordismFixedBoundaryLower
        (NativeCylindricalSelectedComparison.movingProfile W forward (stripParameter s)) K₀ ∧
      S'.map x (stripParameter s, chordFinish) ∈ range j₁ := by
    intro x hx s
    obtain ⟨hBottom, hTop⟩ := hSides x
      (by simpa only [S', SpatialStripTube.postcomposeContinuationGauge_region] using hx) s
    rw [hj₀] at hBottom
    simp only [S', SpatialStripTube.postcomposeContinuationGauge_map_apply]
    have hBot : g.action (stripParameter s, chordStart) (S.map x (stripParameter s, chordStart)) =
        planarGaugeMotion W (NativeCylindricalSelectedComparison.movingBoundaryClock forward
          (stripParameter s)) (S.map x (stripParameter s, chordStart)) := by
      change planarGaugeMotion W (taperedGaugeClock forward (stripParameter s, chordStart)) _ = _
      simp [taperedGaugeClock]
    have hTopEq : g.action (stripParameter s, chordFinish)
        (S.map x (stripParameter s, chordFinish)) = S.map x (stripParameter s, chordFinish) :=
      planarGaugeMotion_upper W forward _ _
    rw [hBot, hTopEq]
    exact ⟨(planarGaugeMotion_lower_iff W forward _ _ K₀).2 hBottom, hTop⟩
  have hTraces := cobordismFixedBoundary_movingWeightedTube_sideTangents Fr T hv₀ hv₁ hδ S hCompact
    (hRad.trans_le (hrle.trans hTr.ge)) g
  -- the compact feature map of the centre and its uniform jet bound
  let base : C(Square, Base) := cobordismFixedBoundaryFeature incl v Fr.matrix
  let χc : C(Square, Feature) := compactContinuationPhysicalFeature forward ℓc base
  let χ := stripMap χc
  have hBaseSmooth : ContDiffOn ℝ ∞ (stripMap base) S₀ :=
    contDiffOn_cobordismFixedBoundary_physicalFeatures incl v Fr hv
  have hχ : ContDiffOn ℝ ∞ χ S₀ :=
    contDiffOn_compactContinuationPhysicalFeature forward ℓc hℓc base hBaseSmooth
  let tC : C(Square, ℝ) := ⟨fun p ↦ (p.2 : ℝ), continuous_subtype_val.comp continuous_snd⟩
  let ℓC : C(Square, ℝ) := ⟨fun p ↦ ℓc p.1, ℓc.continuous.comp continuous_fst⟩
  let vA : C(Square, Amb) := ⟨fun p ↦ incl (v p), (cobordismFixedBoundary_fullAmbientInclusion D).contMDiff.continuous.comp v.continuous⟩
  have tSmooth : ContDiffOn ℝ ∞ (stripMap tC) S₀ :=
    contDiff_snd.contDiffOn.congr fun z hz ↦ congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have hℓeq : stripMap ℓC = fun z : Point ↦ continuationBoundedLength 1 z.1 :=
    funext fun z ↦ hℓc z.1
  have ℓSmooth : ContDiffOn ℝ ∞ (stripMap ℓC) S₀ := by
    rw [hℓeq]
    exact ((contDiff_continuationBoundedLength 1).comp contDiff_fst).contDiffOn
  have τSmooth : ContDiffOn ℝ ∞ (stripMap τc) S₀ := contDiffOn_taperedGaugeClock forward
  have vASmooth : ContDiffOn ℝ ∞ (stripMap vA) S₀ := ((cobordismFixedBoundary_fullAmbientInclusion D).contMDiff.comp_contMDiffOn hv).contDiffOn
  have htB (z : Point) (hz : z ∈ S₀) : ‖fderivWithin ℝ (stripMap tC) S₀ z‖ ≤ 1 := by
    let L := ContinuousLinearMap.snd ℝ ℝ ℝ
    have hD : HasFDerivWithinAt (stripMap tC) L S₀ z :=
      (L.hasFDerivAt.hasFDerivWithinAt).congr
        (fun w hw ↦ congrArg Subtype.val (projIcc_of_mem zero_le_one hw))
        (congrArg Subtype.val (projIcc_of_mem zero_le_one hz))
    rw [hD.fderivWithin (uniqueDiffOn_closedStrip_sections z hz)]
    exact ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
  have hχB : ∀ z ∈ S₀, ‖fderivWithin ℝ χ S₀ z‖ ≤ Bχ := by
    intro z hz
    have hℓB : ‖fderivWithin ℝ (stripMap ℓC) S₀ z‖ ≤ BL := by
      rw [hℓeq]
      exact hBL z hz
    have h1 := norm_fderivWithin_stripMap_prodMk_le ℓC tC ℓSmooth tSmooth hz hℓB (htB z hz)
    have h2 := norm_fderivWithin_stripMap_prodMk_le vA Fr.matrix vASmooth Fr.matrix_smooth hz
      (hvd z hz) (hFd z hz)
    have h3 := norm_fderivWithin_stripMap_prodMk_le tC (vA.prodMk Fr.matrix) tSmooth
      (vASmooth.prodMk Fr.matrix_smooth) hz (htB z hz) h2
    have h4 := norm_fderivWithin_stripMap_prodMk_le τc (tC.prodMk (vA.prodMk Fr.matrix)) τSmooth
      (tSmooth.prodMk (vASmooth.prodMk Fr.matrix_smooth)) hz (hBR z hz) h3
    have h5 := norm_fderivWithin_stripMap_prodMk_le (ℓC.prodMk tC)
      (τc.prodMk (tC.prodMk (vA.prodMk Fr.matrix))) (ℓSmooth.prodMk tSmooth)
      (τSmooth.prodMk (tSmooth.prodMk (vASmooth.prodMk Fr.matrix_smooth))) hz h1 h4
    have hCombined : (ℓC.prodMk tC).prodMk (τc.prodMk (tC.prodMk (vA.prodMk Fr.matrix))) = χc := rfl
    rw [hCombined] at h5
    exact h5
  obtain ⟨bg, hbgMem, hbg⟩ := exists_jetBackground_mem χc hχ hχB
  have hχcKFeat (p : Square) : χc p ∈ KFeat :=
    ⟨⟨mem_range_self _, p.2.property⟩, ⟨mem_range_self _, hfeat p⟩⟩
  have hbgKJ : ∀ z, bg z ∈ KJ := by
    intro z
    obtain ⟨⟨p, hp⟩, hball⟩ := hbgMem z
    refine ⟨?_, hball⟩
    rw [← hp]
    exact hχcKFeat p
  have hBgSmooth : ContDiffOn ℝ ∞ (fun z ↦ bg z) S₀ :=
    (hχ.prodMk (hχ.fderivWithin (m := ∞) uniqueDiffOn_closedStrip_sections (by simp))).congr hbg
  have hBgDom : bg ∈ boundedCompositionDomain U :=
    mem_boundedCompositionDomain_of_mem hKJ.isClosed hKJU bg hbgKJ
  -- the native identification of the fixed coefficients
  have hRead (z : Point) (_ : z ∈ S₀) (x : Fibre) (hx : x ∈ ball 0 S'.radius) :
      q (χ z, x) = incl (S'.tube (z, x)) := by
    have hTubeEq : ∀ p x, S'.compactTube (p, x) =
        planarGaugeMotion W (taperedGaugeClock forward p) (T.tube (p, x)) := by
      intro p x
      change planarGaugeMotion W (taperedGaugeClock forward p) (S.compactTube (p, x)) = _
      rw [hCompact]
    have h := continuationPhysicalReadout_eq_tube W forward Fr T ℓc S'
      (hRad'.trans_le (hrle.trans hTr.ge)) hTubeEq z hx
    rwa [hTro] at h
  have hClock (z : Point) (hz : z ∈ S₀) : (χ z).1 = (continuationBoundedLength 1 z.1, z.2) :=
    compactContinuationPhysicalFeature_clock forward ℓc hℓc base hz
  have hCoeffs (z : Point) (hz : z ∈ Floer.openStrip) (x : Fibre)
      (hx : x ∈ ball (0 : Fibre) S'.radius) :
      G (a₀, bg z, x) = S'.continuationPrincipalInFrame (family.data a₀) z x ∧
      H (a₀, bg z, x) = S'.continuationZerothResidualInFrame (family.data a₀) z x := by
    have hcZ := Ioo_subset_Icc_self hz
    have hI : Injective (vertical q (χ z, x)) := by
      have hzU : bg z ∈ U := hKJU (hbgKJ z)
      have hx' : x ∈ ball (0 : Fibre) r := by rwa [hRad'] at hx
      have hp : (bg z, x) ∈ domain q Oa := hDom (Set.mem_prod.2 ⟨hzU, hx'⟩)
      have hInjective : Injective (vertical q ((bg z).1, x)) := hp.1
      rw [hbg z hcZ] at hInjective
      exact hInjective
    rw [hbg z hcZ]
    exact coefficients_match_native q Prod.fst S' incl ρ hOa (cobordismFixedBoundary_fullAmbientInclusion D).contMDiff hρ
      (fun p _ ↦ hiO (mem_range_self p)) hleft family χ hχ hq hClock hRead a₀ (z := z) hz
      (x := x) hx hI
  have hGK : ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : Fibre) A.radius,
      A.principal (bg z, x) = S'.continuationPrincipalInFrame (family.data a₀) z x :=
    fun z hz x hx ↦ (hCoeffs z hz x (by rw [hRad']; exact hx)).1
  have hFK : ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : Fibre) A.radius,
      A.zeroth (bg z, x) = S'.continuationZerothResidualInFrame (family.data a₀) z x :=
    fun z hz x hx ↦ (hCoeffs z hz x (by rw [hRad']; exact hx)).2
  -- the offset
  have hcontZ : ContinuousOn (fun y ↦ A.zeroth (y, 0)) KJ :=
    A.zeroth_smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun y hy ↦ ⟨hKJU hy, mem_ball_self A.radius_pos⟩)
  have hres' : ∀ z ∈ Floer.openStrip, z.1 ∉ Icc a b →
      continuationNativeResidual (family.data a₀) (S'.map 0) z = 0 := by
    rw [hMap']
    exact hres
  have hvanish := offset_vanish_of_window S' (family.data a₀) bg A.zeroth
    (fun z hz x hx ↦ hFK z hz x (by rw [hRad'] at hx; exact hx)) a b hres'
  obtain ⟨offset, hOff⟩ := exists_offset_of_window δ bg hKJ hbgKJ A.zeroth hcontZ a b hvanish
  -- forward boundary exactness at fibre points of the trace planes, at the fixed radius: the base
  -- tube is exact on the fixed outgoing lower brane, the tapered gauge moves it onto the moving lower
  -- track at `t = 0` and is the identity at `t = 1`
  have hCh₀ : chordParameter (0 : ℝ) = chordStart := Subtype.ext (by norm_num [projIcc])
  have hCh₁ : chordParameter (1 : ℝ) = chordFinish := Subtype.ext (by norm_num [projIcc])
  have hLowFib : ∀ (s : ℝ) (x : Fibre), x ∈ cobordismFixedBoundaryTracePlanes j₀ j₁ v Fr.frame hv₀ hv₁
      false s → x ∈ ball (0 : Fibre) A.radius → S'.tube ((s, 0), x) ∈ cobordismFixedBoundaryLower
        (NativeCylindricalSelectedComparison.movingProfile W forward (stripParameter s)) K₀ := by
    intro s x hp hx
    have hbase : S.tube ((s, 0), x) ∈ range j₀ := by
      rw [← S.compactTube_pullback, hCompact]
      change T.tube ((stripParameter s, chordParameter (0 : ℝ)), x) ∈ range j₀
      rw [hCh₀]
      exact compactTube_lower_fibre Fr T hv₀ hv₁ s x hp (ball_subset_ball (hrle.trans hTr.ge) hx)
    rw [hj₀] at hbase
    change g.action (stripParameter s, chordParameter (0 : ℝ)) (S.tube ((s, 0), x)) ∈ _
    rw [hCh₀]
    have hBot : g.action (stripParameter s, chordStart) (S.tube ((s, 0), x)) =
        planarGaugeMotion W (NativeCylindricalSelectedComparison.movingBoundaryClock forward
          (stripParameter s)) (S.tube ((s, 0), x)) := by
      change planarGaugeMotion W (taperedGaugeClock forward (stripParameter s, chordStart)) _ = _
      simp [taperedGaugeClock]
    rw [hBot]
    exact (planarGaugeMotion_lower_iff W forward _ _ K₀).2 hbase
  have hUpFib : ∀ (s : ℝ) (x : Fibre), x ∈ cobordismFixedBoundaryTracePlanes j₀ j₁ v Fr.frame hv₀ hv₁
      true s → x ∈ ball (0 : Fibre) A.radius → S'.tube ((s, 1), x) ∈ range j₁ := by
    intro s x hp hx
    have hbase : S.tube ((s, 1), x) ∈ range j₁ := by
      rw [← S.compactTube_pullback, hCompact]
      change T.tube ((stripParameter s, chordParameter (1 : ℝ)), x) ∈ range j₁
      rw [hCh₁]
      exact compactTube_upper_fibre Fr T hv₀ hv₁ s x hp (ball_subset_ball (hrle.trans hTr.ge) hx)
    change g.action (stripParameter s, chordParameter (1 : ℝ)) (S.tube ((s, 1), x)) ∈ _
    rw [hCh₁]
    have hTop : g.action (stripParameter s, chordFinish) (S.tube ((s, 1), x)) =
        S.tube ((s, 1), x) :=
      planarGaugeMotion_upper W forward _ _
    rw [hTop]
    exact hbase
  exact ⟨framedSectionAt_of_restored hδ (family.data a₀) A S' hRad' hMap' hLower hUpper hEnds'
    hSides' hTraces.1 hTraces.2 χc hχcKFeat hχ (fun z hz x hx ↦ hRead z hz x (by rw [hRad']; exact hx))
    bg hbgKJ hbg hBgSmooth hGK hFK offset hOff hLowFib hUpFib, rfl⟩

end Moving

end JainFirst.Unconditional.ContinuationBreakingFrames
