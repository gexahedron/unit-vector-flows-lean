module

public import JainFirst.Unconditional.StageRegularity.Interfaces
public import JainFirst.Unconditional.StageRegularity.Joint.ParameterDerivative
public import JainFirst.Unconditional.StagePerturbation.ConsumerFit
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialSection
public import JainFirst.Native.SpatialRelativeSection
import all JainFirst.Floer.V4.PairExistence.RoundGraphRelativeJointSection
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Floer.V4.PairExistence.SpatialStripGeometricSection
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PairExistence.HeightPairFlow
import all JainFirst.Native.BlockC2Geometry

/-!
# The joint weighted section of the mixed stages (package J)

Mixed-stage port of `RoundGraphRelativeJointSection.lean`
(`exists_roundGraph_relativeJointSection_of_jetBackground`). At a strip `v` of the datum `A rParam`
of a stage, for a family `A` of strip data that is jointly smooth in a Banach parameter, has the
height Hamiltonian of the axes, and is frozen on an open time–target set containing both chord
graphs of `v`: the actual centred spatial tube on the moving planes of the compatible core of `v`,
an open feature domain on which the coefficient maps of **every** parameter are smooth, the realized
section chart at `rParam`, and the joint section `C` in state and parameter (general
`SpatialStripTube.spatialRelativeSection`), with

* `C (·, rParam)` the chart's section near `0`, with state derivative the spatial linearization;
* `C (b, p)` the weighted framed residual of `A p` on the smooth core, for every parameter `p`;
* the parameter derivative at `(0, rParam)` the weighted `roundGraphRelativeParameterValue`.

`jointSectionExists` instantiates it for the height-stage family `fam` of
`HeightStagePerturbation` (frozen chord graphs from `exists_heightStagePerturbation_frozenOpenChords`
and the chord equivalence) and proves the package statement `JointSectionExists`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageRegularity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Unconditional.StagePerturbation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "σ" => sphereProductForm D

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Joint section at a strip of a mixed stage.** Mixed analogue of
`exists_roundGraph_relativeJointSection_of_jetBackground`, for any Banach parameter space `Λ`,
any family `A : Λ → StripData σ` with jointly smooth structures and the height vector field of the
axes, frozen (structure equal to that of `A rParam`) on an open time–target set `N` containing both
chord graphs of the strip `v` of `A rParam`. -/
theorem exists_mixedStage_relativeJointSection_of_jetBackground {Λ : Type}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (axes : Dart E → Vec3) (A : Λ → StripData σ) (rParam : Λ) {stage : Finset E}
    {input output : mixedStageChord G (A rParam) stage} (v : Strip (A rParam) input output)
    (T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G v).straightened axes))
    (hJ : JointStripComplexSmooth (fun param ↦ (A param).complexStructure))
    (hHeight : ∀ param, chordVectorField (A param) =
      fun _ ↦ (σ).hamiltonianVectorField (sphereProductHeight axes))
    {N : Set (ℝ × Pt)} (hN : IsOpen N)
    (hEnd : ∀ t : ChordInterval,
      ((t : ℝ), v.map (chordStart, t)) ∈ N ∧ ((t : ℝ), v.map (chordFinish, t)) ∈ N)
    (hFrozen : ∀ param q, q ∈ N →
      (A param).complexStructure.tangentEndomorphism q =
        (A rParam).complexStructure.tangentEndomorphism q)
    (δ : ℝ) (hδ : 0 < δ) (bg : Point →ᵇ Jets)
    (hJet : ∀ w ∈ Floer.closedStrip,
      bg w = mixedStageCompatibleCoreSpatialJetAt G axes (MixedStageCompatibleCoreMap.ofStrip G v) T w)
    (hCompact : closure (range bg) ⊆ Prod.fst ⁻¹'
      range (mixedStageCompatibleCoreSpatialFeatures G axes (MixedStageCompatibleCoreMap.ofStrip G v) T)) :
    ∃ (S : SpatialStripTube Iₛ (M := Pt) δ
        (mixedStageCompatibleCoreSpatialPlanes G φ axes (MixedStageCompatibleCoreMap.ofStrip G v) T))
      (W : Set Jets) (hW : IsOpen W)
      (hg : ∀ p : Λ, ContDiffOn ℝ ∞
        (mixedStageCompatibleCoreSpatialPrincipal G φ axes (MixedStageCompatibleCoreMap.ofStrip G v)
          (A p).complexStructure)
        (W ×ˢ ball (0 : Fibre) S.radius))
      (hf : ∀ p : Λ, ContDiffOn ℝ ∞
        (mixedStageCompatibleCoreSpatialZerothResidual G φ axes
          (MixedStageCompatibleCoreMap.ofStrip G v) (A p).complexStructure)
        (W ×ˢ ball (0 : Fibre) S.radius)),
      bg ∈ boundedCompositionDomain W ∧
      S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes
        (MixedStageCompatibleCoreMap.ofStrip G v) T ∧
      S.map 0 = v.map ∧
      W ×ˢ ball (0 : Fibre) S.radius ⊆ roundGraphSpatialPrimary ⁻¹'
        mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes (MixedStageCompatibleCoreMap.ofStrip G v) ∧
      (S.spatialSectionChart bg W hW _ _ (hg rParam) (hf rParam) (A rParam) input output).SectionRealized
        (A rParam) input output (graphBranes G φ JainFirst.Floer.V2.Label.vertex)
        (nativeStageBrane stage) ∧
      ∃ (R : Set (StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ axes
            (MixedStageCompatibleCoreMap.ofStrip G v) T) 4))
        (C : StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ axes
            (MixedStageCompatibleCoreMap.ofStrip G v) T) 4 × Λ → StripLp (E := Fibre) 4),
        IsOpen R ∧ 0 ∈ R ∧ R ⊆ S.region ∧ ContDiffOn ℝ ∞ C (R ×ˢ univ) ∧ C (0, rParam) = 0 ∧
        (∀ b ∈ R, C (b, rParam) =
          (S.spatialSectionChart bg W hW _ _ (hg rParam) (hf rParam) (A rParam) input output).sectionMap
            b) ∧
        HasFDerivAt (fun b ↦ C (b, rParam))
          (S.spatialLinearization bg W hW _ _ (hg rParam) (hf rParam)) 0 ∧
        (∀ b ∈ R ∩ S.core, ∀ p : Λ,
          C (b, p) =ᵐ[(volume.restrict Floer.openStrip : Measure Point)] fun w ↦
            Real.exp (δ * |w.1|) • S.frame b w (stripResidual (A p) (S.map b) w)) ∧
        ∃ dParam : Λ →L[ℝ] StripLp (E := Fibre) 4,
          HasFDerivAt (fun p ↦ C (0, p)) dParam rParam ∧
          ∀ q : Λ, dParam q =ᵐ[(volume.restrict Floer.openStrip : Measure Point)] fun w ↦
            Real.exp (δ * |w.1|) • roundGraphRelativeParameterValue S A rParam q w := by
  let u := MixedStageCompatibleCoreMap.ofStrip G v
  obtain ⟨U₀, r₀, hU₀, hr₀, hRange, hProduct⟩ :=
    exists_mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u T
  obtain ⟨S, hRad, hTube, hmap₀, _, hPlanes, hNorm⟩ :=
    exists_mixedStageCompatibleCore_spatialStripTube G φ axes u T δ hδ.le r₀ hr₀
  have hmap : S.map 0 = v.map := hmap₀
  let W : Set Jets := Prod.fst ⁻¹' U₀
  have hW : IsOpen W := hU₀.preimage continuous_fst
  have hB : bg ∈ boundedCompositionDomain W := fun _ b ↦ hRange (hCompact b)
  let g (q : Λ × (Jets × Fibre)) :=
    mixedStageCompatibleCoreSpatialPrincipal G φ axes u (A q.1).complexStructure q.2
  let f (q : Λ × (Jets × Fibre)) :=
    mixedStageCompatibleCoreSpatialZerothResidual G φ axes u (A q.1).complexStructure q.2
  have hDomain : W ×ˢ ball (0 : Fibre) S.radius ⊆
      roundGraphSpatialPrimary ⁻¹' mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u :=
    fun _ h ↦ hProduct ⟨h.1, ball_subset_ball hRad h.2⟩
  have hg : ContDiffOn ℝ ∞ g (univ ×ˢ (W ×ˢ ball (0 : Fibre) S.radius)) :=
    (contDiffOn_mixedStageCompatibleCoreSpatialPrincipal_family G φ axes u _ hJ).mono
      (prod_mono Subset.rfl hDomain)
  have hf : ContDiffOn ℝ ∞ f (univ ×ˢ (W ×ˢ ball (0 : Fibre) S.radius)) :=
    (contDiffOn_mixedStageCompatibleCoreSpatialZerothResidual_family G φ axes u _ hJ).mono
      (prod_mono Subset.rfl hDomain)
  have hgp (p : Λ) : ContDiffOn ℝ ∞
      (mixedStageCompatibleCoreSpatialPrincipal G φ axes u (A p).complexStructure)
      (W ×ˢ ball (0 : Fibre) S.radius) :=
    hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h ↦ ⟨mem_univ _, h⟩)
  have hfp (p : Λ) : ContDiffOn ℝ ∞
      (mixedStageCompatibleCoreSpatialZerothResidual G φ axes u (A p).complexStructure)
      (W ×ˢ ball (0 : Fibre) S.radius) :=
    hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h ↦ ⟨mem_univ _, h⟩)
  have hC (w : Point) (x : Fibre) (hx : x ∈ ball 0 S.radius) :
      (mixedStageCompatibleCoreSpatialFeatureMap G axes u T w, x) ∈
        mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes u :=
    hProduct ⟨hRange (mem_range_self _), ball_subset_ball hRad hx⟩
  have hPG (param : Λ) (w : Point) (hw : w ∈ Floer.openStrip) (x : Fibre)
      (hx : x ∈ ball 0 S.radius) :
      g (param, bg w, x) = S.pairPrincipalInFrame (A param) w x := by
    change mixedStageCompatibleCoreSpatialPrincipal G φ axes u (A param).complexStructure
      (bg w, x) = _
    rw [hJet w (Ioo_subset_Icc_self hw)]
    exact mixedStageCompatibleCoreSpatialPrincipal_eq_pair G φ axes u T S hTube (A param) w
      (Ioo_subset_Icc_self hw) x hx (hC w x hx)
  have hPF (param : Λ) (w : Point) (hw : w ∈ Floer.openStrip) (x : Fibre)
      (hx : x ∈ ball 0 S.radius) :
      f (param, bg w, x) = S.pairZerothResidualInFrame (A param) w x := by
    change mixedStageCompatibleCoreSpatialZerothResidual G φ axes u (A param).complexStructure
      (bg w, x) = _
    rw [hJet w (Ioo_subset_Icc_self hw)]
    exact mixedStageCompatibleCoreSpatialZerothResidual_eq_pair G φ axes u T S hTube (A param)
      (hHeight param) w hw x hx (hC w x hx)
  let g₀ := mixedStageCompatibleCoreSpatialPrincipal G φ axes u (A rParam).complexStructure
  let f₀ := mixedStageCompatibleCoreSpatialZerothResidual G φ axes u (A rParam).complexStructure
  have hg₀ : ContDiffOn ℝ ∞ g₀ (W ×ˢ ball (0 : Fibre) S.radius) := hgp rParam
  have hf₀ : ContDiffOn ℝ ∞ f₀ (W ×ˢ ball (0 : Fibre) S.radius) := hfp rParam
  let c := S.spatialSectionChart bg W hW g₀ f₀ hg₀ hf₀ (A rParam) input output
  have hreal : c.SectionRealized (A rParam) input output
      (graphBranes G φ JainFirst.Floer.V2.Label.vertex) (nativeStageBrane stage) := by
    apply S.spatialSectionChart_realized_of_pairCoefficients (A rParam) v hmap bg W hW
      g₀ f₀ hg₀ hf₀ hB (hPG rParam) (hPF rParam) (graphBranes G φ JainFirst.Floer.V2.Label.vertex)
      (nativeStageBrane stage) (graphBranes_support G φ JainFirst.Floer.V2.Label.vertex)
      (nativeStageBrane_support stage) hδ
    · intro b hb s a
      simpa [mixedStageBoundaryBrane] using hPlanes b (S.core_subset_region hb) false s a
    · intro b hb s a
      simpa [mixedStageBoundaryBrane] using hPlanes b (S.core_subset_region hb) true s a
    · exact hNorm
  have h0 : EqOn (fun w ↦ f₀ (bg w, 0)) (fun _ ↦ 0) Floer.openStrip := by
    intro w hw
    change f (rParam, bg w, 0) = 0
    rw [hPF rParam w hw 0 (mem_ball_self S.radius_pos)]
    exact S.pairZerothResidualInFrame_eq_zero_of_strip (A rParam) v hmap hw
  have hc : ContinuousOn (fun w ↦ f₀ (bg w, 0)) Floer.closedStrip :=
    hf₀.continuousOn.comp (bg.continuous.continuousOn.prodMk continuousOn_const)
      (fun _ _ ↦ ⟨hB (subset_closure (mem_range_self _)), mem_ball_self S.radius_pos⟩)
  have hzero : ∀ w ∈ Floer.closedStrip, f (rParam, bg w, 0) = 0 :=
    h0.of_subset_closure hc continuousOn_const (fun _ hw ↦ Ioo_subset_Icc_self hw)
      JainFirst.Native.Slice.Block.closedStrip_subset_closure
  obtain ⟨Lw, r, _, hr, hTail⟩ := exists_spatialStripTube_uniformEndWindow S hN (by
    rw [hmap]
    exact hEnd)
  let R := S.region ∩ S.fullBoundedValue ⁻¹' ball 0 r
  have hR : IsOpen R :=
    S.region_isOpen.inter (isOpen_ball.preimage S.fullBoundedValue.continuous)
  have h0R : 0 ∈ R :=
    ⟨S.zero_mem_region, by simpa only [mem_preimage, map_zero] using mem_ball_self hr⟩
  let C := S.spatialRelativeSection bg W hW rParam g f hg hf Lw
  have hReference : ∀ b ∈ R, C (b, rParam) = c.sectionMap b := by
    intro b hb
    exact S.spatialRelativeSection_reference bg W hW rParam g f hg hf Lw hB b hb.1
  have hFreeze (b : StripW1p δ (mixedStageCompatibleCoreSpatialPlanes G φ axes u T) 4)
      (hb : b ∈ R) (w : Point) (hw : w ∈ Floer.openStrip) (hL : Lw ≤ |w.1|) (param : Λ) :
      f (param, bg w, S.fullBoundedValue b w) = f (rParam, bg w, S.fullBoundedValue b w) := by
    have hwC := Ioo_subset_Icc_self hw
    have ht := hTail b hb.1 (mem_ball_zero_iff.1 hb.2) w hwC hL
    let x := S.fullBoundedValue b w
    have hy : stripMap (S.map b) w = S.tube (w, x) := by
      rw [S.stripMap_eq_tube hb.1 hwC]
      change _ = S.tube (w, S.fullBoundedValue b w)
      rw [S.fullBoundedValue_apply,
        show closedStripValuePoint w = ⟨w, hwC⟩ from Subtype.ext (closedStripValuePoint_coe hwC)]
    rw [hy] at ht
    change mixedStageCompatibleCoreSpatialZerothResidual G φ axes u (A param).complexStructure
        (bg w, x) =
      mixedStageCompatibleCoreSpatialZerothResidual G φ axes u (A rParam).complexStructure (bg w, x)
    rw [hJet w hwC]
    exact mixedStageCompatibleCoreSpatialZerothResidual_eq_of_tangentEndomorphism G φ axes u _ _
      (mixedStageCompatibleCoreSpatialJetAt G axes u T w, x) (S.tube (w, x))
      (mixedStageCompatibleCoreSpatialAmbient_eq_tube G φ axes u T S hTube w x) (by
        change (A param).complexStructure.tangentEndomorphism
          ((mixedStageCompatibleCoreSpatialFeatureMap G axes u T w).1, S.tube (w, x)) =
          (A rParam).complexStructure.tangentEndomorphism
            ((mixedStageCompatibleCoreSpatialFeatureMap G axes u T w).1, S.tube (w, x))
        rw [mixedStageCompatibleCoreSpatialFeatureMap_time G axes u T hwC]
        exact hFrozen param _ ht)
  refine ⟨S, W, hW, hgp, hfp, hB, hTube, hmap, hDomain, hreal, R, C, hR, h0R, fun _ h ↦ h.1,
    (S.spatialRelativeSection_contDiffOn bg W hW rParam g f hg hf Lw hB).mono
      (prod_mono (fun _ h ↦ h.1) Subset.rfl), ?_, hReference, ?_, ?_, ?_⟩
  · rw [hReference 0 h0R]
    exact S.spatialSection_zero bg W hW g₀ f₀ hg₀ hf₀
  · exact S.spatialRelativeSection_state_at_center bg W hW rParam g f hg hf Lw hB
  · rintro b ⟨hb, hbCore⟩ param
    obtain ⟨ξ, hξ, hjet⟩ := S.core_realized hbCore
    have hcoeff (w : Point) (hw : w ∈ Floer.openStrip) (hL : Lw ≤ |w.1|) :
        f (param, bg w, ξ w) = f (rParam, bg w, ξ w) := by
      rw [← S.fullBoundedValue_smooth ξ b hξ hjet (Ioo_subset_Icc_self hw)]
      exact hFreeze b hb w hw hL param
    have hs := S.spatialRelativeSection_smoothCore bg W hW rParam g f hg hf Lw
      hB hzero ξ b hb.1 param hξ hjet hcoeff
    filter_upwards [hs, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
      with w hw hwS
    exact hw.trans (congrArg (Real.exp (δ * |w.1|) • ·)
      (S.frame_stripResidual_eq_featureCoefficients (A param) bg _ _
        (hPG param) (hPF param) hbCore ξ hξ hjet hwS).symm)
  · obtain ⟨dParam, hDiff, hAE⟩ := S.spatialRelativeSection_parameter_at_center_uncut
      bg W hW rParam g f hg hf Lw hB (by
        intro w hw hL param
        simpa only [map_zero, FunLike.coe_zero, Pi.zero_apply] using
          hFreeze 0 h0R w hw hL param)
    refine ⟨dParam, hDiff, fun a ↦ ?_⟩
    filter_upwards [hAE a, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
      with w hw hwS
    rw [hw]
    change Real.exp (δ * |w.1|) • fderiv ℝ (fun param ↦
      mixedStageCompatibleCoreSpatialZerothResidual G φ axes u (A param).complexStructure
        (bg w, 0)) rParam a = _
    rw [hJet w (Ioo_subset_Icc_self hwS)]
    exact congrArg (Real.exp (δ * |w.1|) • ·)
      (fderiv_mixedStageCompatibleCoreSpatialZerothResidual_parameter G φ axes u T S hTube A rParam
        hJ hHeight w hwS (hC w 0 (mem_ball_self S.radius_pos)) a)

/-- **Package J.** `JointSectionExists` holds: the general joint section at the height-stage family
`fam`, whose structures are jointly smooth (`fam.jointSmooth`), whose data have the literal
Hamiltonian of the reference (`fam.sameHamiltonian`), and which is frozen on one open time–target
set containing every chord graph of every stage (`exists_heightStagePerturbation_frozenOpenChords`,
`HeightStagePerturbation.eq_of_mem_frozen`); the chords of `fam.data p₀` are those of the reference
(`heightStagePerturbation_chordEquiv`). -/
theorem jointSectionExists (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) :
    JointSectionExists G φ := by
  intro a U fam hU p₀ s i o v T δ hδ bg hJet hCompact
  obtain ⟨N, hN, hChords, hOff⟩ := exists_heightStagePerturbation_frozenOpenChords G hU
  have hChord (g : mixedStageChord G (fam.data p₀) s) (t : ChordInterval) :
      ((t : ℝ), g.val t) ∈ N :=
    hChords s ((heightStagePerturbation_chordEquiv G fam p₀ s).symm g) t
  have hEnd (t : ChordInterval) :
      ((t : ℝ), v.map (chordStart, t)) ∈ N ∧ ((t : ℝ), v.map (chordFinish, t)) ∈ N := by
    rw [v.atOutput, v.atInput]
    exact ⟨hChord o t, hChord i t⟩
  exact exists_mixedStage_relativeJointSection_of_jetBackground G φ a fam.data p₀ v T
    fam.jointSmooth (fun p ↦ mixedStageCompatibleCore_chordVectorField a (fam.sameHamiltonian p))
    hN hEnd (fun p q hq ↦ fam.eq_of_mem_frozen hOff p p₀ q hq) δ hδ bg hJet hCompact

end JainFirst.Unconditional.StageRegularity
