module

public import JainFirst.Unconditional.StageRegularity.Stationary.ConstantFrame
public import JainFirst.Unconditional.StageRegularity.Frame.ConjugacyCentred
public import JainFirst.Native.StripAnalysis.StripConstantFibreIndex
import all JainFirst.Native.StripAnalysis.CoordinateChangeEstimates
import all JainFirst.Native.StripAnalysis.FibreDefect
import all JainFirst.Native.BlockF2ActualEndCoefficients

/-!
# Stationary retained sections are regular (package S)

`StationaryRetainedRegular` (`Interfaces.lean:145`): for every member `P` of the class
`OrdinaryStageFamily`, every weight `δ` with `StageWeight G φ P δ`, every stage `s ≠ ∅` and every
**stationary** strip `u` of `P.data s`, the linearization of the retained section
`selectedSection G φ P hw hs u` is onto.

Route (constant frame, frame conjugacy, the weight's end-model clause), for a stationary strip `u`
of a datum `A` with the height Hamiltonian and round chord ends:

1. The straightened compatible core of `u` is the constant point `x₀ = i.val chordStart`; take its
   identity rotation transport `T₀`, the jet background `bg₀` with compact range and the canonical
   tube `S₀` on the moving planes of `T₀` (`ConstantFrame.lean`,
   `exists_mixedStageCompatibleCoreSpatialCoefficientDomain`,
   `exists_mixedStageCompatibleCore_spatialStripTube`).
2. `frameConjugacy` (package T2) with `m₀ = core u`, `S₀` and `b = 0` conjugates the linearization
   of **any** completed physical section `C` of `u` (in particular the retained one) to the
   derivative of the section of `S₀` at `0`, its spatial linearization.
3. That linearization is the constant round model `∂ₛ + J_ref ∂ₜ` on the planes of `T₀`
   (`constantCore_spatialLinearization_eq`): the principal coefficient is the reference complex
   structure because `A` is round on a neighbourhood of the chord graph, and the derivative of the
   zeroth-order residual vanishes (`fderiv_mixedStageCompatibleCoreSpatialZerothResidual_eq_endChart`:
   every coefficient of the end-chart formula is constant).
4. The end chart `ψ` of the second clause of `HeightChordAdmissible` for the chord `i` is centred at
   `x₀`; its rotation chart transition is one constant isomorphism `K₀`, which maps the planes of
   `T₀` onto the chart planes and intertwines `J_ref` with the chart structure
   (`mixedStageCompatibleCoreRotationChartTransition_maps_planes`,
   `mixedStageCompatibleCoreRotationChartField_intertwines`). Hence the model is conjugate to the
   chart's constant end model, invertible at `δ` by that clause
   (`stripConstantPrincipal_properties_of_constantFibreEquiv`).

* `surjective_linearization_of_not_nonstationary`: the general statement for a datum.
* `stationaryRetainedRegular : StationaryRetainedRegular G φ`.
* `surjective_selectedSection_of_retainedRegular`: with `RetainedRegular` (nonstationary strips),
  every strip of every stage `s ≠ ∅` has an onto retained linearization.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric MeasureTheory Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageRegularity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection
open JainFirst.Native.Slice.Block (stripConstantPrincipal stripConstantPrincipal_ae
  stripChartZerothOrder)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Stationary strips.** For a datum `A` with the height Hamiltonian and round chord ends at the
stage `s`, a weight `δ > 0` admissible for the input chord `i` (`HeightChordAdmissible`; only its
second clause, the invertible constant end model in a normalized chart, is used), and a stationary
strip `u` from `i` to `o`, the linearization of **every** completed physical section of `u` is
onto. -/
theorem surjective_linearization_of_not_nonstationary {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : Dart E → Vec3)
    {A : StripData (sphereProductForm (Dart E))}
    (hH : A.hamiltonian = (mixedStageRoundData a).hamiltonian) {s : Finset E}
    {i o : mixedStageChord G A s} (u : Strip A i o) (hu : ¬ u.Nonstationary)
    (hRound : MixedStageCompatibleCoreRoundEnds G A s) {δ : ℝ} (hδ : 0 < δ)
    (hAdm : HeightChordAdmissible G φ A s i δ) (C : CompletedPhysicalSection G φ a u δ) :
    Surjective C.linearization := by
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
  -- Step 3: the principal coefficient is the reference structure.
  let Jr := (mixedStageCompatibleCoreSpatialReferenceComplex G a m).toLinearMap.toContinuousLinearMap
  have hPrincipal (z : Point) (hz : z ∈ Floer.openStrip) :
      mixedStageCompatibleCoreSpatialPrincipal G φ a m A.complexStructure (bg z, 0) = Jr := by
    have hzc : z ∈ Floer.closedStrip := Ioo_subset_Icc_self hz
    rw [hJet z hzc]
    refine (mixedStageCompatibleCoreSpatialPrincipal_eq_compactCentreComplex_of_jet G φ a m T₀ A
      (stripParameter z.1, chordParameter z.2) _ _).trans ?_
    rw [mixedStageCompatibleCoreSpatialCompactCentreComplex_of_round G a m T₀ A _
      (hJW _ (hCentreW z hzc))]
  -- Step 3: the derivative of the zeroth-order residual vanishes.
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
  -- Step 3: the spatial linearization of `S₀` is the constant round model on the planes of `T₀`.
  let planes := mixedStageCompatibleCoreSpatialPlanes G φ a m T₀
  have hModel : S.spatialLinearization bg W₀ hW₀ _ _ hg hf = stripConstantPrincipal Jr δ planes 4 := by
    ext1 b
    apply Lp.ext
    filter_upwards [S.spatialLinearization_ae bg W₀ hW₀ _ _ hg hf hBg b,
      stripConstantPrincipal_ae Jr δ planes 4 b,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z h₁ h₂ hz
    rw [h₁, h₂, hPrincipal z hz, hZeroth z hz, zero_apply, add_zero]
  -- Step 4: the constant chart transition conjugates the model to the chart's end model.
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
  -- Conclusion: onto through the conjugacy.
  have hOnto : Surjective (S.spatialLinearization bg W₀ hW₀ _ _ hg hf) := by
    rw [hModel]
    obtain ⟨L, hL⟩ := hInvModel
    rw [← hL]
    exact L.surjective
  intro y
  obtain ⟨x, hx⟩ := hOnto (t.symm y)
  refine ⟨e x, ?_⟩
  have h := DFunLike.congr_fun hConj x
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h
  rw [h, hx, ContinuousLinearEquiv.apply_symm_apply]

/-- **Package S: `StationaryRetainedRegular`.** For every member `P` of the class, every weight `δ`
with `StageWeight G φ P δ`, every stage `s ≠ ∅` and every stationary strip `u` of `P.data s`, the
linearization of the retained section `selectedSection G φ P hw hs u` is onto. Height stages: the
height Hamiltonian (`P.height`), the round chord ends (`P.ends_round`) and the second clause of
`HeightChordAdmissible` for the input chord (`StageWeight`, second part). The full stage with
disjoint final supports has no chords (`StageWeight`, third part). -/
theorem stationaryRetainedRegular {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : StationaryRetainedRegular G φ := by
  intro a εL F aL P δ hw s hs i o u hu
  by_cases h : HeightStage G s
  · exact surjective_linearization_of_not_nonstationary G φ a (P.height s h) u hu
      (P.ends_round s h s) hw.1 (hw.2.1 s h i o).1.1 _
  · exfalso
    have hfull : s = Finset.univ ∧ FinalDisjoint G := by
      by_contra h'
      exact h ⟨hs, h'⟩
    obtain ⟨rfl, hd⟩ := hfull
    exact @IsEmpty.false _ (hw.2.2 hd) i

/-- With the stationary clause, `RetainedRegular` (nonstationary strips) gives an onto retained
linearization at **every** strip of every stage `s ≠ ∅` of the member. -/
theorem surjective_selectedSection_of_retainedRegular {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) {a : Dart E → Vec3}
    {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    (h : RetainedRegular G φ P hw) (s : Finset E) (hs : s ≠ ∅)
    (i o : mixedStageChord G (P.data s) s) (u : Strip (P.data s) i o) :
    Surjective (selectedSection G φ P hw hs u).linearization := by
  by_cases hu : u.Nonstationary
  · exact h s hs i o u hu
  · exact stationaryRetainedRegular G φ a F aL P δ hw s hs i o u hu

end JainFirst.Unconditional.StageRegularity
