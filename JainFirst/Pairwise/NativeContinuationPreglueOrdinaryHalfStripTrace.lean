module

public import JainFirst.Pairwise.NativeContinuationPreglueOrdinaryRecoveryTrace
public import JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryHalfStrip

/-!
# The same ordinary recovery reads both actual preglue boundary edges

UNCOMPILED RESEARCH CANDIDATE. One canonical recovery Q is selected once,
together with its full original construction and regional certificates.
The actual preglue boundary values on the complete ordinary half-strips
belong to the fixed endpoint branes by the original full collars.
The matched endpoint estimates then place these values inside the one
retained boundary recovery radius.

The conclusion uses the original ordinary planes at s+R or s-R.
No width-one splice identity is extended to a half-strip. No globally
zero preglue residual, new ordinary chart, completed frame map, or
weighted translation isometry is asserted.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationPreglueResidual
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.SelectedSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "σ" => sphereProductForm D
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ι" => sphereProductInclusion D
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u

private theorem recoveryTrace_boundary_shift_square (side : Bool) (s shift : ℝ) :
    (stripParameter (((s, if side then 1 else 0) : Point) + (shift, 0)).1,
      chordParameter (((s, if side then 1 else 0) : Point) + (shift, 0)).2) =
        (stripParameter (s + shift), if side then chordFinish else chordStart) := by
  simp only [Prod.fst_add, Prod.snd_add, add_zero]
  refine Prod.ext rfl ?_
  cases side
  · exact projIcc_of_mem (show (0 : ℝ) ≤ 1 by norm_num) chordStart.property
  · exact projIcc_of_mem (show (0 : ℝ) ≤ 1 by norm_num) chordFinish.property

variable {P : Floer.StripData (I := (sphereProductModel (Dart E))) (M := (Dart E → UnitSphere)) (sphereProductForm (Dart E))} {stage : Finset E} {δ : ℝ}
  {F X : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {middle outer : mixedStageChord G P stage}
  {coordinates : ChordFlowCoordinates (I := (sphereProductModel (Dart E))) (M := (Dart E → UnitSphere)) (form := (sphereProductForm (Dart E)))
    P G.vertexConstraint (edgeStage stage) middle.val X}
  {K : Floer.ContinuationData (I := (sphereProductModel (Dart E))) (M := (Dart E → UnitSphere)) (sphereProductForm (Dart E))}
  {lower upper : ChordInterval → Set (Dart E → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}

local instance halfStripRecoveryJetProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

/-- Choose the original recovery once and attach both actual negative
boundary edges on the complete ordinary half-strip. Every original
global and regional certificate remains attached to that literal Q;
the common ambient rate remains strictly above the original weight. -/
theorem exists_negative_actualOrdinary_halfStripRecoveryTrace
    {input : C(ChordInterval, Pt)}
    {w : Floer.ContinuationStrip K lower upper input middle.val} {u : Floer.Strip P middle outer}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (C : CompletedPhysicalSection G φ axes u δ)
    (hRate : EndpointRateSupplier P G.vertexConstraint (edgeStage stage) δ)
    (hcol : NegativeExactCollar K lower upper P G.vertexConstraint (edgeStage stage)) :
    ∃ (ρ : ℝ) (U : Set Features) (Q : Features × Ambient → Fibre) (B ε : ℝ),
      0 < ρ ∧ IsOpen U ∧
      range (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame) ⊆ U ∧
      ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Ambient) ρ) ∧
      (∀ q : Square,
        Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q, 0) = 0) ∧
      (∀ (q : Square) (y : Pt),
        ‖ι y - ι ((core u).map q)‖ < ρ →
        Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q,
          ι y - ι ((core u).map q)) ∈ ball (0 : Fibre) C.tube.radius ∧
        mixedStageCompatibleCoreSpatialCompactTube G φ axes (core u) C.frame
          (q, Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q,
            ι y - ι ((core u).map q))) = y) ∧
      0 < B ∧ 0 < ε ∧ ε ≤ ρ / 2 ∧
      (∀ (shift : ℝ) (e : Point → Ambient) (z : Point),
        z ∈ Floer.openStrip → ContDiffAt ℝ ∞ e z → ‖e z‖ ≤ ρ / 2 →
        let ξ := ordinaryRecoveryCoordinates G φ axes u C Q shift e
        ContDiffAt ℝ ∞ ξ z ∧
          (‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ B * (‖e z‖ + ‖fderiv ℝ e z‖)) ∧
          ∀ y : Pt, e z = ι y - ι (stripMap u.map (z + (shift, 0))) →
            ξ z ∈ ball (0 : Fibre) C.tube.radius ∧
              C.tube.tube (z + (shift, 0), ξ z) = y) ∧
      (∀ (side : Bool) (s : ℝ) (y : Pt),
        y ∈ (mixedStageBoundaryBrane G φ stage side).support →
        let q : Square := (stripParameter s, if side then chordFinish else chordStart)
        ‖ι y - ι ((core u).map q)‖ < ε →
        Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q,
          ι y - ι ((core u).map q)) ∈ C.planes side s) ∧
      ∃ rate > (0 : ℝ), δ < rate ∧ ∃ Bambient > (0 : ℝ),
        ∀ᶠ R in atTop, ∀ _hR : T.start ≤ R,
          (∀ z ∈ Floer.closedStrip, z.1 ≤ -(R / 4) →
            ‖negativeOrdinaryAmbientDifference coordinates w u ι R z‖ ≤
              Bambient * Real.exp (-(rate * (R / 4)))) ∧
          (∀ z ∈ Floer.openStrip, z.1 ≤ -(R / 4) →
            ‖negativeOrdinaryAmbientDifference coordinates w u ι R z‖ +
              ‖fderiv ℝ (negativeOrdinaryAmbientDifference coordinates w u ι R) z‖ ≤
                Bambient * Real.exp (-(rate * (R / 4)))) ∧
          (∀ (side : Bool) (s : ℝ), s ≤ -(R / 4) →
            ordinaryRecoveryCoordinates G φ axes u C Q R
              (negativeOrdinaryAmbientDifference coordinates w u ι R)
              (s, if side then 1 else 0) ∈ C.planes side (s + R)) := by
  obtain ⟨ρ, U, Q, B, ε, hρ, hU, hKU, hQ, hZero, hRecover,
      hB, hε, hεhalf, hRecovery, hTrace⟩ :=
    exists_originalOrdinary_regionalRecovery_withTrace G φ axes u C
  obtain ⟨rate, hrate, hgap, Bambient, hBambient, hAmbient⟩ :=
    exists_negative_ordinaryAmbientDifference_halfStrip coordinates w u incl
      T.preglue_at hRate hcol
  have hAmbient' : ∀ᶠ R in atTop,
      (∀ z ∈ Floer.closedStrip, z.1 ≤ -(R / 4) →
        ‖negativeOrdinaryAmbientDifference coordinates w u ι R z‖ ≤
          Bambient * Real.exp (-(rate * (R / 4)))) ∧
      (∀ z ∈ Floer.openStrip, z.1 ≤ -(R / 4) →
        ‖negativeOrdinaryAmbientDifference coordinates w u ι R z‖ +
          ‖fderiv ℝ (negativeOrdinaryAmbientDifference coordinates w u ι R) z‖ ≤
            Bambient * Real.exp (-(rate * (R / 4)))) := by
    simpa only [cobordismFixedBoundary_sphereProductInclusion,
      SmoothEmbedding.coe_ofIsSmoothEmbedding] using hAmbient
  have hquarter : Tendsto (fun R : ℝ ↦ R / 4) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hexp : Tendsto (fun R : ℝ ↦ Bambient * Real.exp (-(rate * (R / 4))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hquarter.const_mul_atTop hrate)).const_mul Bambient
  refine ⟨ρ, U, Q, B, ε, hρ, hU, hKU, hQ, hZero, hRecover,
    hB, hε, hεhalf, hRecovery, hTrace, rate, hrate, hgap,
    Bambient, hBambient, ?_⟩
  filter_upwards [hAmbient', hexp.eventually (Iio_mem_nhds hε)] with R hAmbientR hsmall
  intro hR
  refine ⟨hAmbientR.1, hAmbientR.2, ?_⟩
  intro side s hs
  have hFour : (4 : ℝ) ≤ R := T.preglue_at.four_le.trans hR
  have hsCollar : s ≤ 0 := by linarith
  have hc : NegativeCollarPoint (stripParameter s) := Or.inr ⟨s, hsCollar, rfl⟩
  let z : Point := (s, if side then 1 else 0)
  let y : Pt := stripMap ((T.frames R hR).tube.map 0) z
  let q : Square := (stripParameter (s + R), if side then chordFinish else chordStart)
  have hz : z ∈ Floer.closedStrip := by cases side <;> simp [z, Floer.closedStrip]
  have hy : y ∈ (mixedStageBoundaryBrane G φ stage side).support := by
    change stripMap ((T.frames R hR).tube.map 0) z ∈ _
    rw [(T.frames R hR).centre_map]
    cases side
    · change negativeBreakingPreglue coordinates w u R
        (stripParameter s, chordParameter 0) ∈
          (graphBranes G φ Floer.V2.Label.vertex).support
      rw [graphBranes_support]
      change negativeBreakingPreglue coordinates w u R
        (stripParameter s, chordParameter 0) ∈ G.vertexConstraint
      rw [show chordParameter 0 = chordStart from projIcc_of_mem _ chordStart.property]
      have h := (T.preglue_at.at_length R hR).atLower (stripParameter s)
      rw [hcol.lower_eq _ hc] at h
      exact h
    · change negativeBreakingPreglue coordinates w u R
        (stripParameter s, chordParameter 1) ∈ (nativeStageBrane stage).support
      rw [nativeStageBrane_support]
      rw [show chordParameter 1 = chordFinish from projIcc_of_mem _ chordFinish.property]
      have h := (T.preglue_at.at_length R hR).atUpper (stripParameter s)
      rw [hcol.upper_eq _ hc] at h
      exact h
  have hq :
      (stripParameter (z + (R, 0)).1, chordParameter (z + (R, 0)).2) = q :=
    recoveryTrace_boundary_shift_square side s R
  have hDifference : negativeOrdinaryAmbientDifference coordinates w u ι R z =
      ι y - ι ((core u).map q) := by
    change ι (stripMap (negativeBreakingPreglue coordinates w u R) z) -
      ι (stripMap u.map (z + (R, 0))) = _
    dsimp only [y]
    rw [(T.frames R hR).centre_map]
    change ι (stripMap (negativeBreakingPreglue coordinates w u R) z) -
      ι (u.map (stripParameter (z + (R, 0)).1, chordParameter (z + (R, 0)).2)) =
        ι (stripMap (negativeBreakingPreglue coordinates w u R) z) - ι (u.map q)
    rw [hq]
  have hNear : ‖ι y - ι ((core u).map q)‖ < ε := by
    rw [← hDifference]
    exact (hAmbientR.1 z hz hs).trans_lt hsmall
  have hRead := hTrace side (s + R) y hy hNear
  change Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame
      (stripParameter (z + (R, 0)).1, chordParameter (z + (R, 0)).2),
    negativeOrdinaryAmbientDifference coordinates w u ι R z) ∈ C.planes side (s + R)
  rw [hq, hDifference]
  exact hRead

/-- Choose the original recovery once and attach both actual positive
boundary edges on the complete ordinary half-strip. Every original
global and regional certificate remains attached to that literal Q;
the common ambient rate remains strictly above the original weight. -/
theorem exists_positive_actualOrdinary_halfStripRecoveryTrace
    {output : C(ChordInterval, Pt)}
    {w : Floer.ContinuationStrip K lower upper middle.val output} {u : Floer.Strip P outer middle}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (C : CompletedPhysicalSection G φ axes u δ)
    (hRate : EndpointRateSupplier P G.vertexConstraint (edgeStage stage) δ)
    (hcol : PositiveExactCollar K lower upper P G.vertexConstraint (edgeStage stage)) :
    ∃ (ρ : ℝ) (U : Set Features) (Q : Features × Ambient → Fibre) (B ε : ℝ),
      0 < ρ ∧ IsOpen U ∧
      range (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame) ⊆ U ∧
      ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Ambient) ρ) ∧
      (∀ q : Square,
        Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q, 0) = 0) ∧
      (∀ (q : Square) (y : Pt),
        ‖ι y - ι ((core u).map q)‖ < ρ →
        Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q,
          ι y - ι ((core u).map q)) ∈ ball (0 : Fibre) C.tube.radius ∧
        mixedStageCompatibleCoreSpatialCompactTube G φ axes (core u) C.frame
          (q, Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q,
            ι y - ι ((core u).map q))) = y) ∧
      0 < B ∧ 0 < ε ∧ ε ≤ ρ / 2 ∧
      (∀ (shift : ℝ) (e : Point → Ambient) (z : Point),
        z ∈ Floer.openStrip → ContDiffAt ℝ ∞ e z → ‖e z‖ ≤ ρ / 2 →
        let ξ := ordinaryRecoveryCoordinates G φ axes u C Q shift e
        ContDiffAt ℝ ∞ ξ z ∧
          (‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ B * (‖e z‖ + ‖fderiv ℝ e z‖)) ∧
          ∀ y : Pt, e z = ι y - ι (stripMap u.map (z + (shift, 0))) →
            ξ z ∈ ball (0 : Fibre) C.tube.radius ∧
              C.tube.tube (z + (shift, 0), ξ z) = y) ∧
      (∀ (side : Bool) (s : ℝ) (y : Pt),
        y ∈ (mixedStageBoundaryBrane G φ stage side).support →
        let q : Square := (stripParameter s, if side then chordFinish else chordStart)
        ‖ι y - ι ((core u).map q)‖ < ε →
        Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame q,
          ι y - ι ((core u).map q)) ∈ C.planes side s) ∧
      ∃ rate > (0 : ℝ), δ < rate ∧ ∃ Bambient > (0 : ℝ),
        ∀ᶠ R in atTop, ∀ _hR : T.start ≤ R,
          (∀ z ∈ Floer.closedStrip, R / 4 ≤ z.1 →
            ‖positiveOrdinaryAmbientDifference coordinates w u ι R z‖ ≤
              Bambient * Real.exp (-(rate * (R / 4)))) ∧
          (∀ z ∈ Floer.openStrip, R / 4 ≤ z.1 →
            ‖positiveOrdinaryAmbientDifference coordinates w u ι R z‖ +
              ‖fderiv ℝ (positiveOrdinaryAmbientDifference coordinates w u ι R) z‖ ≤
                Bambient * Real.exp (-(rate * (R / 4)))) ∧
          (∀ (side : Bool) (s : ℝ), R / 4 ≤ s →
            ordinaryRecoveryCoordinates G φ axes u C Q (-R)
              (positiveOrdinaryAmbientDifference coordinates w u ι R)
              (s, if side then 1 else 0) ∈ C.planes side (s - R)) := by
  obtain ⟨ρ, U, Q, B, ε, hρ, hU, hKU, hQ, hZero, hRecover,
      hB, hε, hεhalf, hRecovery, hTrace⟩ :=
    exists_originalOrdinary_regionalRecovery_withTrace G φ axes u C
  obtain ⟨rate, hrate, hgap, Bambient, hBambient, hAmbient⟩ :=
    exists_positive_ordinaryAmbientDifference_halfStrip coordinates w u incl
      T.preglue_at hRate hcol
  have hAmbient' : ∀ᶠ R in atTop,
      (∀ z ∈ Floer.closedStrip, R / 4 ≤ z.1 →
        ‖positiveOrdinaryAmbientDifference coordinates w u ι R z‖ ≤
          Bambient * Real.exp (-(rate * (R / 4)))) ∧
      (∀ z ∈ Floer.openStrip, R / 4 ≤ z.1 →
        ‖positiveOrdinaryAmbientDifference coordinates w u ι R z‖ +
          ‖fderiv ℝ (positiveOrdinaryAmbientDifference coordinates w u ι R) z‖ ≤
            Bambient * Real.exp (-(rate * (R / 4)))) := by
    simpa only [cobordismFixedBoundary_sphereProductInclusion,
      SmoothEmbedding.coe_ofIsSmoothEmbedding] using hAmbient
  have hquarter : Tendsto (fun R : ℝ ↦ R / 4) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hexp : Tendsto (fun R : ℝ ↦ Bambient * Real.exp (-(rate * (R / 4))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hquarter.const_mul_atTop hrate)).const_mul Bambient
  refine ⟨ρ, U, Q, B, ε, hρ, hU, hKU, hQ, hZero, hRecover,
    hB, hε, hεhalf, hRecovery, hTrace, rate, hrate, hgap,
    Bambient, hBambient, ?_⟩
  filter_upwards [hAmbient', hexp.eventually (Iio_mem_nhds hε)] with R hAmbientR hsmall
  intro hR
  refine ⟨hAmbientR.1, hAmbientR.2, ?_⟩
  intro side s hs
  have hFour : (4 : ℝ) ≤ R := T.preglue_at.four_le.trans hR
  have hsCollar : 1 ≤ s := by linarith
  have hc : PositiveCollarPoint (stripParameter s) := Or.inr ⟨s, hsCollar, rfl⟩
  let z : Point := (s, if side then 1 else 0)
  let y : Pt := stripMap ((T.frames R hR).tube.map 0) z
  let q : Square := (stripParameter (s - R), if side then chordFinish else chordStart)
  have hz : z ∈ Floer.closedStrip := by cases side <;> simp [z, Floer.closedStrip]
  have hy : y ∈ (mixedStageBoundaryBrane G φ stage side).support := by
    change stripMap ((T.frames R hR).tube.map 0) z ∈ _
    rw [(T.frames R hR).centre_map]
    cases side
    · change positiveBreakingPreglue coordinates w u R
        (stripParameter s, chordParameter 0) ∈
          (graphBranes G φ Floer.V2.Label.vertex).support
      rw [graphBranes_support]
      change positiveBreakingPreglue coordinates w u R
        (stripParameter s, chordParameter 0) ∈ G.vertexConstraint
      rw [show chordParameter 0 = chordStart from projIcc_of_mem _ chordStart.property]
      have h := (T.preglue_at.at_length R hR).atLower (stripParameter s)
      rw [hcol.lower_eq _ hc] at h
      exact h
    · change positiveBreakingPreglue coordinates w u R
        (stripParameter s, chordParameter 1) ∈ (nativeStageBrane stage).support
      rw [nativeStageBrane_support]
      rw [show chordParameter 1 = chordFinish from projIcc_of_mem _ chordFinish.property]
      have h := (T.preglue_at.at_length R hR).atUpper (stripParameter s)
      rw [hcol.upper_eq _ hc] at h
      exact h
  have hq :
      (stripParameter (z + (-R, 0)).1, chordParameter (z + (-R, 0)).2) = q := by
    simpa only [z, q, sub_eq_add_neg] using recoveryTrace_boundary_shift_square side s (-R)
  have hDifference : positiveOrdinaryAmbientDifference coordinates w u ι R z =
      ι y - ι ((core u).map q) := by
    change ι (stripMap (positiveBreakingPreglue coordinates w u R) z) -
      ι (stripMap u.map (z - (R, 0))) = _
    rw [show z - (R, 0) = z + (-R, 0) by
      simp only [sub_eq_add_neg, Prod.neg_mk, neg_zero]]
    dsimp only [y]
    rw [(T.frames R hR).centre_map]
    change ι (stripMap (positiveBreakingPreglue coordinates w u R) z) -
      ι (u.map (stripParameter (z + (-R, 0)).1, chordParameter (z + (-R, 0)).2)) =
        ι (stripMap (positiveBreakingPreglue coordinates w u R) z) - ι (u.map q)
    rw [hq]
  have hNear : ‖ι y - ι ((core u).map q)‖ < ε := by
    rw [← hDifference]
    exact (hAmbientR.1 z hz hs).trans_lt hsmall
  have hRead := hTrace side (s - R) y hy hNear
  change Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame
      (stripParameter (z + (-R, 0)).1, chordParameter (z + (-R, 0)).2),
    positiveOrdinaryAmbientDifference coordinates w u ι R z) ∈ C.planes side (s - R)
  rw [hq, hDifference]
  exact hRead

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
