module

public import JainFirst.Unconditional.DiscFaceIndex.Interfaces
public import JainFirst.Unconditional.StageRegularity.Stationary.Main
import all JainFirst.Native.StripAnalysis.CoordinateChangeEstimates
import all JainFirst.Native.StripAnalysis.FibreDefect
import all JainFirst.Native.BlockF2ActualEndCoefficients

/-!
# Stationary retained sections are invertible (package A of the disc-face index)

`StationaryRetainedIndexZero` (`DiscFaceIndex/Interfaces.lean:83`) needs index zero of the retained
full derivative at every stationary strip. The proof of `stationaryRetainedRegular`
(`StageRegularity/Stationary/Main.lean:78`, node `mixed-regularity`, stationary clause) conjugates
the linearization of every completed physical section `C` of a stationary strip `u` by continuous
linear equivalences `e`, `t` (`frameConjugacy`) to the constant round end model `M` of the weight,
which is invertible by the second clause of `HeightChordAdmissible`:
`C.linearization ∘ e = t ∘ M`. That proof only exported surjectivity. Here the same steps are run
verbatim and the conclusion is the stronger one: `C.linearization = t ∘ M ∘ e⁻¹` is a continuous
linear equivalence.

* `isInvertible_linearization_of_not_nonstationary`: the general statement for a datum (same
  hypotheses as `surjective_linearization_of_not_nonstationary`).
* `selectedSection_fderiv_eq_linearization`: the full derivative at `0` of the retained chart is the
  retained linearization (its `HasFDerivAt` witness).
* `stationaryRetainedLinearizationInvertible`, `stationaryRetainedInvertible`,
  `stationaryRetainedBijective`: for every member, weight, stage `s ≠ ∅` and stationary strip, the
  retained linearization, equivalently the full derivative at `0` of the retained chart, is a
  continuous linear equivalence (in particular bijective).
* `stationaryRetainedIndex_eq_zero`: its index is zero.
* `chordStationaryStrip_not_nonstationary`: the actual stationary strip at a chord is stationary.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric MeasureTheory Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscFaceIndex

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity
open JainFirst.Native.Slice.Block (stripConstantPrincipal stripConstantPrincipal_ae
  stripChartZerothOrder)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)

local instance stationaryIndexZeroExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Stationary strips: invertible linearization.** For a datum `A` with the height Hamiltonian and
round chord ends at the stage `s`, a weight `δ > 0` admissible for the input chord `i`
(`HeightChordAdmissible`; only its second clause, the invertible constant end model in a
normalized chart, is used), and a stationary strip `u` from `i` to `o`, the linearization of
**every** completed physical section of `u` is a continuous linear equivalence. The steps are those
of `surjective_linearization_of_not_nonstationary`; only the last one is strengthened. -/
theorem isInvertible_linearization_of_not_nonstationary {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : Dart E → Vec3)
    {A : StripData (sphereProductForm (Dart E))}
    (hH : A.hamiltonian = (mixedStageRoundData a).hamiltonian) {s : Finset E}
    {i o : mixedStageChord G A s} (u : Strip A i o) (hu : ¬ u.Nonstationary)
    (hRound : MixedStageCompatibleCoreRoundEnds G A s) {δ : ℝ} (hδ : 0 < δ)
    (hAdm : HeightChordAdmissible G φ A s i δ) (C : CompletedPhysicalSection G φ a u δ) :
    C.linearization.IsInvertible := by
  classical
  let m := MixedStageCompatibleCoreMap.ofStrip G u
  let x₀ := i.val chordStart
  have hStraight : ∀ q, m.straightened a q = x₀ := stationary_straightened_eq G a hH u hu
  let T₀ := constantStripProductTransport hStraight
  obtain ⟨bg, hJet, hCompact⟩ := constantCore_exists_background a m hStraight
  obtain ⟨U₀, r, hU₀, hr, hRange, hProduct⟩ :=
    exists_mixedStageCompatibleCoreSpatialCoefficientDomain G φ a m T₀
  obtain ⟨S, hRad, hTube, hmap, -, -, -⟩ :=
    exists_mixedStageCompatibleCore_spatialStripTube G φ a m T₀ δ hδ.le r hr
  let W₀ : Set (RoundGraphSpatialJetFeatures E) := Prod.fst ⁻¹' U₀
  have hW₀ : IsOpen W₀ := hU₀.preimage continuous_fst
  have hDom : W₀ ×ˢ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) S.radius ⊆
      roundGraphSpatialPrimary ⁻¹' mixedStageCompatibleCoreSpatialCoefficientDomain G φ a m :=
    fun _ h ↦ hProduct ⟨h.1, ball_subset_ball hRad h.2⟩
  have hg := (contDiffOn_mixedStageCompatibleCoreSpatialPrincipal G φ a m
    A.complexStructure).mono hDom
  have hf := (contDiffOn_mixedStageCompatibleCoreSpatialZerothResidual G φ a m
    A.complexStructure).mono hDom
  have hBg : bg ∈ boundedCompositionDomain W₀ := fun _ hb ↦ hRange (hCompact hb)
  have hMap : S.map 0 = u.map := hmap
  obtain ⟨e, t, hConj⟩ := frameConjugacy G φ a A hH m u hδ T₀ bg hJet S hTube W₀ hW₀ hDom hg hf
    hBg 0 S.zero_mem_core hMap C
  rw [(S.spatialSection_hasFDerivAt_zero bg W₀ hW₀ _ _ hg hf hBg).fderiv] at hConj
  -- The end chart of the weight at the input chord, and roundness near the chord graph.
  obtain ⟨ψ, hψx, c, hψ0, hl, hu₁, hc, hinv⟩ := hAdm.2.1
  have hu₁' : ψ.toOpenPartialHomeomorph.IsImage
      (chordFlow (mixedStageRoundData a) 0 1 ⁻¹' edgeStage s) c.upperPlane := by
    rwa [mixedStageCompatibleCore_chordFlow_eq a hH] at hu₁
  obtain ⟨W, hWo, hChord, hJW⟩ := hRound i
  have hMapQ (z : Point) :
      m.map (stripParameter z.1, chordParameter z.2) = i.val (chordParameter z.2) :=
    stationary_map_eq_input G u hu _
  have hCentreW (z : Point) (hz : z ∈ Floer.closedStrip) :
      (((chordParameter z.2 : ChordInterval) : ℝ), m.map (stripParameter z.1, chordParameter z.2))
        ∈ W := by
    have ht : (chordParameter z.2 : ℝ) = z.2 :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
    rw [hMapQ z, ht]
    exact hChord z.2 hz
  -- The rotation chart parameter is constant.
  have hParam (q q' : ChordInterval × ChordInterval) :
      mixedStageCompatibleCoreRotationChartParameter G a m T₀ q =
        mixedStageCompatibleCoreRotationChartParameter G a m T₀ q' := by
    unfold mixedStageCompatibleCoreRotationChartParameter
    rw [hStraight q, hStraight q', constantStripProductTransport_matrixMap,
      constantStripProductTransport_matrixMap]
  -- The principal coefficient is the reference structure.
  let Jr := (mixedStageCompatibleCoreSpatialReferenceComplex G a m).toLinearMap.toContinuousLinearMap
  have hPrincipal (z : Point) (hz : z ∈ Floer.openStrip) :
      mixedStageCompatibleCoreSpatialPrincipal G φ a m A.complexStructure (bg z, 0) = Jr := by
    have hzc : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
    rw [hJet z hzc]
    refine (mixedStageCompatibleCoreSpatialPrincipal_eq_compactCentreComplex_of_jet G φ a m T₀ A
      (stripParameter z.1, chordParameter z.2) _ _).trans ?_
    rw [mixedStageCompatibleCoreSpatialCompactCentreComplex_of_round G a m T₀ A _
      (hJW _ (hCentreW z hzc))]
  -- The derivative of the zeroth-order residual vanishes.
  have hZeroth (z : Point) (hz : z ∈ Floer.openStrip) :
      fderiv ℝ (fun x ↦ mixedStageCompatibleCoreSpatialZerothResidual G φ a m A.complexStructure
        (bg z, x)) 0 = 0 := by
    have hzc : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
    have hSource : ∀ w ∈ (univ : Set Point) ∩ Floer.openStrip,
        stripMap (m.straightened a) w ∈ ψ.source := fun w _ ↦ by
      rw [show stripMap (m.straightened a) w = x₀ from hStraight _]
      exact hψx
    have hTubeAt : S.tube (z, 0) = m.map (stripParameter z.1, chordParameter z.2) := by
      rw [← S.compactTube_pullback, hTube, mixedStageCompatibleCoreSpatialCompactTube_zero]
    have hz₀ : (z.2, S.tube (z, 0)) ∈ W := by
      rw [hTubeAt, hMapQ z]
      exact hChord z.2 hzc
    have h := fderiv_mixedStageCompatibleCoreSpatialZerothResidual_eq_endChart G φ a m T₀ hH S hTube
      ψ isOpen_univ hSource hWo hJW ⟨mem_univ z, hz⟩ hz₀
      (S.pairZerothResidualInFrame_eq_zero_of_strip A u hMap hz) (hJet z hzc)
    dsimp only at h
    rw [h]
    have hKc : (fun w : Point ↦ mixedStageCompatibleCoreRotationChartTransition G a m ψ
        (mixedStageCompatibleCoreRotationChartParameter G a m T₀
          (stripParameter w.1, chordParameter w.2))) = fun _ ↦
        mixedStageCompatibleCoreRotationChartTransition G a m ψ
          (mixedStageCompatibleCoreRotationChartParameter G a m T₀
            (stripParameter 0, chordParameter 0)) :=
      funext fun w ↦ by rw [hParam]
    have hψc : (ψ ∘ stripMap (m.straightened a)) = fun _ ↦ ψ x₀ :=
      funext fun w ↦ by
        rw [Function.comp_apply, show stripMap (m.straightened a) w = x₀ from hStraight _]
    have hZ : stripEndChartZerothOrder (potentialProductStructure (Dart E)) ψ
        (stripMap (m.straightened a)) z = 0 := by
      unfold stripEndChartZerothOrder stripChartZerothOrder
      rw [hψc, (hasFDerivWithinAt_const (ψ x₀) z Floer.closedStrip).fderivWithin
        (stationary_uniqueDiffOn_closedStrip z hzc)]
      simp
    unfold stripPullbackZerothOrder stripFibreCRCorrection
    rw [hZ, hKc, fderiv_const_apply]
    simp
  -- The spatial linearization of `S₀` is the constant round model on the planes of `T₀`.
  let planes := mixedStageCompatibleCoreSpatialPlanes G φ a m T₀
  have hModel : S.spatialLinearization bg W₀ hW₀ _ _ hg hf = stripConstantPrincipal Jr δ planes 4 := by
    ext1 b
    apply Lp.ext
    filter_upwards [S.spatialLinearization_ae bg W₀ hW₀ _ _ hg hf hBg b,
      stripConstantPrincipal_ae Jr δ planes 4 b,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z h₁ h₂ hz
    rw [h₁, h₂, hPrincipal z hz, hZeroth z hz, zero_apply, add_zero]
  -- The constant chart transition conjugates the model to the chart's end model.
  let z₀ : Point := (0, 0)
  have hz₀ψ : stripMap (m.straightened a) z₀ ∈ ψ.source := by
    rw [show stripMap (m.straightened a) z₀ = x₀ from hStraight _]
    exact hψx
  let K₀ : (Dart E → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2)) :=
    (T₀.tangentFromModel (stripParameter z₀.1, chordParameter z₀.2)).trans
      (partialChartFrame ψ (stripMap (m.straightened a) z₀) hz₀ψ)
  have hField : mixedStageCompatibleCoreRotationChartField G a m T₀ ψ z₀ =
      K₀.toContinuousLinearMap :=
    mixedStageCompatibleCoreRotationChartField_eq_equiv G a m T₀ ψ hz₀ψ
  have hTrans (q : ChordInterval × ChordInterval) :
      mixedStageCompatibleCoreRotationChartTransition G a m ψ
        (mixedStageCompatibleCoreRotationChartParameter G a m T₀ q) = K₀.toContinuousLinearMap := by
    rw [← hField]
    unfold mixedStageCompatibleCoreRotationChartField
    rw [hParam q (stripParameter z₀.1, chordParameter z₀.2)]
  have hPlanes : (fun (b : Bool) (s' : ℝ) ↦ (planes b s').map K₀.toLinearMap) = c.planes := by
    funext b s'
    have hq : m.straightened a (stripParameter s', if b = true then chordFinish else chordStart) ∈
        ψ.source := by
      rw [hStraight]
      exact hψx
    have h := mixedStageCompatibleCoreRotationChartTransition_maps_planes G φ a m T₀ ψ hl hu₁' b s'
      hq
    dsimp only at h
    rw [hTrans] at h
    cases b
    · exact h
    · exact h
  have hJ (w : Dart E → EuclideanSpace ℝ (Fin 2)) : K₀ (Jr w) = c.principal 0 (K₀ w) := by
    have h := mixedStageCompatibleCoreRotationChartField_intertwines G a m T₀ ψ hz₀ψ w
    dsimp only at h
    rw [hField] at h
    have hP : stripEndChartPrincipal (potentialProductStructure (Dart E)) ψ
        (stripMap (m.straightened a)) z₀ = c.principal 0 := by
      change (potentialProductStructure (Dart E)).chartPushforward ψ.toOpenPartialHomeomorph
        (ψ (stripMap (m.straightened a) z₀)) = _
      rw [show stripMap (m.straightened a) z₀ = x₀ from hStraight _, hψ0, hc]
    rw [hP, ← mixedStageCompatibleCoreSpatialReferenceComplex_matrix G a m] at h
    exact h.symm
  have hProps := stripConstantPrincipal_properties_of_constantFibreEquiv K₀ Jr (c.principal 0) hJ δ
    planes 4
  dsimp only at hProps
  rw [hPlanes] at hProps
  have hInvModel : (stripConstantPrincipal Jr δ planes 4).IsInvertible :=
    hProps.2.2.2 (hinv δ (abs_of_pos hδ).le)
  -- Conclusion (strengthened): `C.linearization = t ∘ M ∘ e⁻¹` with `M` the invertible model.
  obtain ⟨L, hL⟩ := hInvModel
  have hM := hModel.trans hL.symm
  refine ⟨(e.symm.trans L).trans t, ?_⟩
  ext1 y
  have h := DFunLike.congr_fun hConj (e.symm y)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at h
  rw [h, hM]
  rfl

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The full derivative at `0` of the retained chart is the retained linearization (the
`HasFDerivAt` witness of the retained section). -/
theorem selectedSection_fderiv_eq_linearization {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o) :
    fderiv ℝ (selectedSection G φ P hw hs u).chart.sectionMap 0 =
      (selectedSection G φ P hw hs u).linearization :=
  (selectedSection G φ P hw hs u).hasFDerivAt.fderiv

/-- **Package A, invertibility of the retained linearization.** For every member `P`, every weight
`δ` with `StageWeight G φ P δ`, every stage `s ≠ ∅` and every stationary strip `u` of `P.data s`,
the linearization of the retained section `selectedSection G φ P hw hs u` is a continuous linear
equivalence. Inputs exactly those of `stationaryRetainedRegular`: `P.height`, `P.ends_round`, the
second clause of `HeightChordAdmissible` in `StageWeight`; the full stage with disjoint final
supports has no chords (`StageWeight`, third part). -/
theorem stationaryRetainedLinearizationInvertible (axes : Dart E → Vec3) {εL : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily εL) (aL : HilbertParameters)
    (P : OrdinaryStageFamily G φ axes F aL) (δ : ℝ) (hw : StageWeight G φ P δ) (s : Finset E)
    (hs : s ≠ ∅) (i o : mixedStageChord G (P.data s) s) (u : Strip (P.data s) i o)
    (hu : ¬ u.Nonstationary) :
    (selectedSection G φ P hw hs u).linearization.IsInvertible := by
  by_cases h : HeightStage G s
  · exact isInvertible_linearization_of_not_nonstationary G φ axes (P.height s h) u hu
      (P.ends_round s h s) hw.1 (hw.2.1 s h i o).1.1 _
  · exfalso
    have hfull : s = Finset.univ ∧ FinalDisjoint G := by
      by_contra h'
      exact h ⟨hs, h'⟩
    obtain ⟨rfl, hd⟩ := hfull
    exact @IsEmpty.false _ (hw.2.2 hd) i

/-- **Package A, exported invertibility.** The retained full derivative
`fderiv ℝ (selectedSection G φ P hw hs u).chart.sectionMap 0` at a stationary strip of a stage
`s ≠ ∅` is a continuous linear equivalence. -/
theorem stationaryRetainedInvertible (axes : Dart E → Vec3) {εL : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily εL) (aL : HilbertParameters)
    (P : OrdinaryStageFamily G φ axes F aL) (δ : ℝ) (hw : StageWeight G φ P δ) (s : Finset E)
    (hs : s ≠ ∅) (i o : mixedStageChord G (P.data s) s) (u : Strip (P.data s) i o)
    (hu : ¬ u.Nonstationary) :
    (fderiv ℝ (selectedSection G φ P hw hs u).chart.sectionMap 0).IsInvertible := by
  rw [selectedSection_fderiv_eq_linearization G φ P hw hs u]
  exact stationaryRetainedLinearizationInvertible G φ axes F aL P δ hw s hs i o u hu

/-- **Package A, exported bijectivity.** The retained full derivative at a stationary strip of a
stage `s ≠ ∅` is bijective. -/
theorem stationaryRetainedBijective (axes : Dart E → Vec3) {εL : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily εL) (aL : HilbertParameters)
    (P : OrdinaryStageFamily G φ axes F aL) (δ : ℝ) (hw : StageWeight G φ P δ) (s : Finset E)
    (hs : s ≠ ∅) (i o : mixedStageChord G (P.data s) s) (u : Strip (P.data s) i o)
    (hu : ¬ u.Nonstationary) :
    Bijective (fderiv ℝ (selectedSection G φ P hw hs u).chart.sectionMap 0) := by
  obtain ⟨L, hL⟩ := stationaryRetainedInvertible G φ axes F aL P δ hw s hs i o u hu
  rw [← hL]
  exact L.bijective

/-- **Package A, index zero.** The retained full index at a stationary strip of a stage `s ≠ ∅` is
zero. -/
theorem stationaryRetainedIndex_eq_zero (axes : Dart E → Vec3) {εL : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily εL) (aL : HilbertParameters)
    (P : OrdinaryStageFamily G φ axes F aL) (δ : ℝ) (hw : StageWeight G φ P δ) (s : Finset E)
    (hs : s ≠ ∅) (i o : mixedStageChord G (P.data s) s) (u : Strip (P.data s) i o)
    (hu : ¬ u.Nonstationary) :
    (fderiv ℝ (selectedSection G φ P hw hs u).chart.sectionMap 0).index = 0 :=
  ContinuousLinearMap.index_eq_zero_of_bijective _
    (stationaryRetainedBijective G φ axes F aL P δ hw s hs i o u hu)

/-- The actual stationary strip at a chord is stationary in the translation coordinate. -/
theorem chordStationaryStrip_not_nonstationary {A : StripData (sphereProductForm (Dart E))}
    {s : Finset E} (z : mixedStageChord G A s) :
    ¬ (chordStationaryStrip A z).Nonstationary := by
  rintro ⟨_, _, _, h⟩
  exact h rfl

end JainFirst.Unconditional.DiscFaceIndex
