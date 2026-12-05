module

public import JainFirst.Pairwise.NativeBaseStageRetainedExteriorInverseGeometry
public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Exterior.Directional

/-!
# Directional Fredholm operators in the actual retained base frames

A cap chosen from the finite original base chord carrier gives both end
inverses at every directional weight of absolute value at most the
retained weight.  Actual base tails give the end frames and decay of the
true zeroth-order linearization in the supplied certified transport.
The original state completion, symbol, datum and weight are unchanged.

The inverse theorem additionally requires surjectivity of that same
completed physical derivative.  This assumption is recorded explicitly;
regularity in an unrelated realized native chart is not substituted.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.NativeBaseStageRetained

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis
open OrdinaryStagePreglue JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.StageGluing.RightInverse
open JainFirst.Unconditional.StageGluing.RightInverse.Retained
open JainFirst.Unconditional.StageGluing.RightInverse.Retained.Exterior
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance baseRetainedExteriorInverseExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Directional Fredholmness at the unchanged base weight, in every
supplied certified frame and for every original full-ended base strip. -/
theorem isFredholm_baseSectionDirectional
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε cap δ : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL)
    (hcap : BaseModelWeightCap G φ ε cap) (hd : δ < cap)
    {i o : mixedStageChord G (P.data ∅) ∅} (u : Strip (P.data ∅) i o)
    (b : Dart E → Vec3) (hH : (P.data ∅).hamiltonian = (mixedStageRoundData b).hamiltonian)
    (C : CompletedPhysicalSection G φ b u δ)
    (hCert : ∀ d : Dart E, SphereStripCertifiedTails
      (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G u).straightened b) d)
      (C.frame.coords d).matrix)
    (a' : ℝ) (ha' : |a'| ≤ δ) :
    (stripJetOperator 0 C.planes 4 (stripDirectionalSymbol (sectionCoefficient C) a')).IsFredholm := by
  obtain ⟨κ, hκ, hTails⟩ := exists_baseStrip_normalizedEnd_tails G φ P
  let A := P.data ∅
  let m := MixedStageCompatibleCoreMap.ofStrip G u
  let T := C.frame
  let planes := mixedStageCompatibleCoreSpatialPlanes G φ b m T
  let g := mixedStageCompatibleCoreSpatialPrincipal G φ b m A.complexStructure
  let f := mixedStageCompatibleCoreSpatialZerothResidual G φ b m A.complexStructure
  let S := C.tube
  let bg := C.background
  let J : ℝ × ℝ → AlmostComplexStructure (Dart E → EuclideanSpace ℝ (Fin 2)) := fun z ↦
    mixedStageCompatibleCoreSpatialCompactCentreComplex G b m T A
      (stripParameter z.1, chordParameter z.2)
  let K := fun z : ℝ × ℝ ↦
    fderiv ℝ (fun x : Dart E → EuclideanSpace ℝ (Fin 2) ↦ f (bg z, x)) 0
  have hZero (z : ℝ × ℝ) (hz : z ∈ Floer.openStrip) : S.pairZerothResidualInFrame A z 0 = 0 :=
    S.pairZerothResidualInFrame_eq_zero_of_strip A u C.map_zero hz
  have hCentre (z : ℝ × ℝ) : S.tube (z, 0) = stripMap u.map z := by
    calc
      S.tube (z, 0) = S.compactTube ((stripParameter z.1, chordParameter z.2), 0) :=
        (S.compactTube_pullback z 0).symm
      _ = m.map (stripParameter z.1, chordParameter z.2) := by
        rw [C.compactTube_eq, mixedStageCompatibleCoreSpatialCompactTube_zero]
      _ = stripMap u.map z := rfl
  have hRound := base_roundEnds G φ P
  have hLocal (positive : Bool) :
      ∃ R ≥ (0 : ℝ), ∃ Fr : StripTransverseLocalFrame planes (stripAlmostComplexPrincipal J) κ,
        {z : ℝ × ℝ | if positive then R < z.1 else z.1 < -R} ⊆ Fr.region ∧
        (stripConstantPrincipal (Fr.model.principal 0) |a'| Fr.model.planes 4).IsInvertible ∧
        (stripConstantPrincipal (Fr.model.principal 0) (-|a'|) Fr.model.planes 4).IsInvertible ∧
        ∃ B ≥ (0 : ℝ), ∀ z ∈ Fr.region ∩ Floer.openStrip, ‖K z‖ ≤ B * Real.exp (-κ * |z.1|) := by
    obtain ⟨N, hinv⟩ := hcap.2 F aL axes P (if positive then i else o)
    let ψ := N.chart
    let c := N.model
    have hStraight : (MixedStageCompatibleCoreMap.ofStrip G u).straightened b =
        chordFlowStraightenedMap
          (sphereProductForm_isSymplectic (Dart E)).isNondegenerate u :=
      MixedStageCompatibleCoreMap.straightened_ofStrip_eq b hH u
    have hend : ∀ t, (MixedStageCompatibleCoreMap.ofStrip G u).straightened b
        (if positive = true then chordFinish else chordStart, t) =
          (if positive then i else o).val chordStart := by
      rw [hStraight]
      cases positive
      · exact chordFlowStraightenedMap_atOutput _ u
      · exact chordFlowStraightenedMap_atInput _ u
    have hu : ψ.toOpenPartialHomeomorph.IsImage
        (chordFlow (mixedStageRoundData b) 0 1 ⁻¹' edgeStage (∅ : Finset E)) c.upperPlane := by
      rw [← mixedStageCompatibleCore_chordFlow_eq b hH]
      exact N.upper_image
    obtain ⟨C', hC', hProfile'⟩ := hTails i o u (!positive) ψ
      (by cases positive <;> exact N.center_mem)
      (by cases positive <;> exact N.center_zero)
    have hProfile : ∀ᶠ x in ite (positive = true) (atTop : Filter ℝ) atBot,
        ∀ t ∈ Icc (0 : ℝ) 1,
          stripMap ((MixedStageCompatibleCoreMap.ofStrip G u).straightened b) (x, t) ∈ ψ.source ∧
          ‖ψ (stripMap ((MixedStageCompatibleCoreMap.ofStrip G u).straightened b) (x, t))‖ +
            ‖fderivWithin ℝ (ψ ∘ stripMap ((MixedStageCompatibleCoreMap.ofStrip G u).straightened b))
              Floer.closedStrip (x, t)‖ ≤ C' * Real.exp (-κ * |x|) := by
      rw [hStraight]
      cases positive <;> exact hProfile'
    obtain ⟨Wr, hW, hChord, hJW⟩ := hRound (if positive then i else o)
    have hChord' : ∀ t ∈ Icc (0 : ℝ) 1,
        (t, (if !positive then o else i).val (chordParameter t)) ∈ Wr := by
      cases positive <;> exact hChord
    obtain ⟨r, _, hEndW⟩ :=
      u.exists_endGraph_mapsTo_of_isOpen (!positive) isCompact_Icc hW hChord'
    have hFar : ∀ᶠ x : ℝ in ite (positive = true) (atTop : Filter ℝ) atBot,
        if !positive then x ≤ -r else r ≤ x := by
      cases positive
      · exact eventually_le_atBot (-r)
      · exact eventually_ge_atTop r
    have hFrozen : ∀ᶠ x in ite (positive = true) (atTop : Filter ℝ) atBot,
        ∀ t ∈ Icc (0 : ℝ) 1, (t, S.tube ((x, t), 0)) ∈ Wr := by
      filter_upwards [hFar] with x hx t ht
      rw [hCentre]
      exact hEndW x t ht hx
    obtain ⟨R, hR, Fr, hModel, hCoverage, -, hK⟩ :=
      exists_mixedStageCompatibleCoreSpatial_endFrame G φ b m T hH hCert S C.compactTube_eq
        positive hend ψ N.center_mem N.center_zero c N.lower_image hu N.principal_eq hκ hC' hProfile hW hJW hFrozen hZero bg C.background_eq
    refine ⟨R, hR, Fr, hCoverage, ?_, ?_, hK⟩
    · rw [hModel]
      exact hinv |a'| (by simpa only [abs_abs] using ha'.trans_lt hd)
    · rw [hModel]
      exact hinv (-|a'|) (by simpa only [abs_neg, abs_abs] using ha'.trans_lt hd)
  obtain ⟨R₀, hR₀, left, hLeft, hLeftPos, hLeftNeg, C₀, _, hK₀⟩ := hLocal false
  obtain ⟨R₁, _, right, hRight, hRightPos, hRightNeg, C₁, _, hK₁⟩ := hLocal true
  let R := max R₀ R₁
  have hR : 0 ≤ R := hR₀.trans (le_max_left _ _)
  have hLeft' : {z : ℝ × ℝ | z.1 < -R} ⊆ left.region := by
    intro z hz
    apply hLeft
    change z.1 < -R at hz
    change z.1 < -R₀
    exact hz.trans_le (neg_le_neg (le_max_left _ _))
  have hRight' : {z : ℝ × ℝ | R < z.1} ⊆ right.region := by
    intro z hz
    apply hRight
    change R < z.1 at hz
    change R₁ < z.1
    exact lt_of_le_of_lt (le_max_right _ _) hz
  have hK : Continuous K := by
    let q : ℝ × ℝ → RoundGraphSpatialJetFeatures E × (Dart E → EuclideanSpace ℝ (Fin 2)) :=
      fun z ↦ (bg z, 0)
    have hq : Continuous q := bg.continuous.prodMk continuous_const
    have hd : MapsTo q univ (C.domain ×ˢ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) S.radius) :=
      fun z _ ↦ ⟨C.background_mem (subset_closure (mem_range_self z)), mem_ball_self S.radius_pos⟩
    have hC := continuousOn_univ.1
      ((S.spatialHadamard_smooth C.domain C.domain_open f C.residual_smooth).continuousOn.comp
        hq.continuousOn hd)
    refine hC.congr fun z ↦ ?_
    exact fiberHadamardFactor_zero f (bg z)
  have hKdec : ∃ B ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip, ‖K z‖ ≤ B * Real.exp (-κ * |z.1|) := by
    apply exists_global_strip_expDecay_of_tailBounds K hK.continuousOn hκ.le (R := R)
      (C₀ := C₀) (C₁ := C₁)
    · intro z hz hzs
      exact slice_norm_le_of_open hK.continuousOn
        (fun t ht ↦ hK₀ (z.1, t) ⟨hLeft' hzs, ht⟩) z.2 hz
    · intro z hz hzs
      exact slice_norm_le_of_open hK.continuousOn
        (fun t ht ↦ hK₁ (z.1, t) ⟨hRight' hzs, ht⟩) z.2 hz
  obtain ⟨Cd, hCd, hKd⟩ := hKdec
  let Ω := StripProductTransport.modelSymplecticForm
    ((MixedStageCompatibleCoreMap.ofStrip G u).straightened b)
  have hLag (q : Bool) (t : ℝ) : Ω.IsLagrangian (planes q t) :=
    mixedStageCompatibleCoreSpatialPlanes_isLagrangian G φ b m T q t
  have hJ : ContDiffOn ℝ ∞ (stripAlmostComplexPrincipal J) Floer.closedStrip :=
    contDiffOn_mixedStageCompatibleCoreSpatialCompactPrincipal_pullback G φ b m T A
  have hComp (z : ℝ × ℝ) (_ : z ∈ Floer.closedStrip) : Ω.Compatible (J z) :=
    mixedStageCompatibleCoreSpatialCompactCentreComplex_compatible G b m T A _
  have hPrincipal (z : ℝ × ℝ) (hz : z ∈ Floer.openStrip) :
      g (bg z, 0) = stripAlmostComplexPrincipal J z := by
    have hc := Ioo_subset_Icc_self hz
    rw [C.background_eq z hc]
    exact mixedStageCompatibleCoreSpatialPrincipal_eq_compactCentreComplex_of_jet G φ b m T A _ _ _
  have hCoeff : ∀ᵐ z ∂(volume.restrict Floer.openStrip),
      ∀ q : (Dart E → EuclideanSpace ℝ (Fin 2)) × (Dart E → EuclideanSpace ℝ (Fin 2)) ×
        (Dart E → EuclideanSpace ℝ (Fin 2)),
      sectionCoefficient C z q = q.2.1 + stripAlmostComplexPrincipal J z q.2.2 + K z q.1 := by
    filter_upwards [S.spatialCentreJetCoefficient_ae bg C.domain C.domain_open g f
        C.principal_smooth C.residual_smooth C.background_mem,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz hstrip q
    exact (hz q).trans (by rw [hPrincipal z hstrip])
  let bgF := fiberFeatureBackground (V := Dart E → EuclideanSpace ℝ (Fin 2)) bg
  let gp := boundedOpenComposition g
    (C.domain ×ˢ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) S.radius)
    C.principal_smooth.continuousOn bgF
  have hBgp := fiberFeatureBackground_mem_domain (V := Dart E → EuclideanSpace ℝ (Fin 2)) bg
    C.background_mem S.radius_pos
  have hJB : ∃ L ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip, ‖stripAlmostComplexPrincipal J z‖ ≤ L := by
    refine ⟨‖gp‖, norm_nonneg _, fun z hz ↦ ?_⟩
    have h := gp.norm_coe_le_norm z
    unfold gp at h
    rw [boundedOpenComposition_apply _ _ _ hBgp, fiberFeatureBackground_apply,
      hPrincipal z hz] at h
    exact h
  exact isFredholm_stripJetOperator_directional_of_variablePrincipal a' right.model Ω
    (planes false 0) (hLag false 0) planes J K hJ hComp (sectionCoefficient C) hCoeff hJB
    hK.continuousOn hκ ⟨Cd, hCd, fun z hz ↦ hKd z (Ioo_subset_Icc_self hz)⟩
    R hR left right hLeft' hRight' (by
      intro c hc
      simp only [mem_insert_iff, mem_singleton_iff] at hc
      rcases hc with h | h | h
      · exact h.symm ▸ ⟨hRightPos, hRightNeg⟩
      · exact h.symm ▸ ⟨hLeftPos, hLeftNeg⟩
      · exact h.symm ▸ ⟨hRightPos, hRightNeg⟩) (by
      intro side t _
      obtain ⟨n, e, hSmooth, hSpan⟩ :=
        exists_mixedStageCompatibleCoreSpatialTraceSpan G φ b m T side
      exact ⟨Fin n, inferInstance, univ, isOpen_univ, mem_univ t, fun t i ↦ e i t,
        fun i ↦ (hSmooth i).contDiffOn, fun t _ ↦ hLag side t, fun t _ ↦ hSpan t⟩)

/-- Actual completed base surjectivity gives a directional right inverse
in the same certified frame, without supplying directional Fredholmness. -/
theorem exists_baseSectionDirectional_rightInverse
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε cap δ : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL)
    (hcap : BaseModelWeightCap G φ ε cap) (hd : δ < cap)
    {i o : mixedStageChord G (P.data ∅) ∅} (u : Strip (P.data ∅) i o)
    (b : Dart E → Vec3) (hH : (P.data ∅).hamiltonian = (mixedStageRoundData b).hamiltonian)
    (C : CompletedPhysicalSection G φ b u δ)
    (hCert : ∀ d : Dart E, SphereStripCertifiedTails
      (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G u).straightened b) d)
      (C.frame.coords d).matrix)
    (hOnto : Surjective C.linearization) (a' : ℝ) (ha' : |a'| ≤ δ) :
    ∃ I : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ] StripW1p 0 C.planes 4,
      (stripJetOperator 0 C.planes 4 (stripDirectionalSymbol (sectionCoefficient C) a')).comp I =
        ContinuousLinearMap.id ℝ _ := by
  have hFred := isFredholm_baseSectionDirectional G φ P hcap hd u b hH C hCert a' ha'
  have hEq : C.linearization = stripJetOperator δ C.planes 4 (sectionCoefficient C) :=
    C.tube.spatialLinearization_eq_centreJetOperator C.background C.domain C.domain_open _ _
      C.principal_smooth C.residual_smooth
  have hOnto' : Surjective (stripJetOperator δ C.planes 4 (sectionCoefficient C)) := by
    rw [← hEq]
    exact hOnto
  have hA : ∀ᵐ z ∂(volume.restrict Floer.openStrip), ∀ w : Dart E → EuclideanSpace ℝ (Fin 2),
      sectionCoefficient C z (0, w, 0) = w := by
    filter_upwards [C.tube.spatialCentreJetCoefficient_ae C.background C.domain C.domain_open _ _
      C.principal_smooth C.residual_smooth C.background_mem] with z hz w
    exact (hz (0, w, 0)).trans (by simp)
  exact exists_stripDirectional_rightInverse δ a' ha' C.planes 4 (by norm_num)
    (sectionCoefficient C) hA hFred hOnto'

end JainFirst.Pairwise.NativeBaseStageRetained
