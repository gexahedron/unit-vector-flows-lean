module

public import JainFirst.Unconditional.ContinuationPreglueResidual.AmbientOrdinaryDifference
public import JainFirst.Unconditional.SelectedSection.Interfaces
public import JainFirst.Unconditional.StageRegularity.Frame.SpatialRecoveryEstimate
public import JainFirst.Unconditional.ContinuationBreakingFrames.Interfaces
public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.Coefficients
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Recover the actual splice in the original ordinary tube

UNCOMPILED SOURCE CANDIDATE. Outside production and contribution manifests.

Production recovery is instantiated at exactly C.tube.radius for the
literal retained ordinary section. Matched endpoint jets derive ambient
value and first-jet smallness; no such estimate is added as a hypothesis.
One recovery map and one bound precede every admissible neck.

The result concerns the original width-two splice window in Floer.openStrip.
It is not a global completed coordinate change or a trace-plane theorem.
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
open JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison (mem_coefficientDomain_of_tube)
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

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

variable {P : Floer.StripData (I := (sphereProductModel (Dart E))) (M := (Dart E → UnitSphere)) (sphereProductForm (Dart E))} {stage : Finset E}
  {i o : mixedStageChord G P stage} (u : Floer.Strip P i o) {δ : ℝ}

/-- Evaluate one finite recovery in the original ordinary features,
at the literal translated ordinary source and actual ambient difference. -/
def ordinaryRecoveryCoordinates
    {P : Floer.StripData (I := Iₛ) (M := Pt) σ} {stage : Finset E}
    {i o : mixedStageChord G P stage} (u : Floer.Strip P i o)
    (C : CompletedPhysicalSection G φ axes u δ)
    (Q : Features × Ambient → Fibre) (shift : ℝ) (e : Point → Ambient) (z : Point) : Fibre :=
  Q (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame (z + (shift, 0)), e z)

/-- The original canonical recovery yields one locally smooth coordinate
with a regional first-jet bound and exact physical readback. The allowed
fibre ball is the whole original C.tube.radius. -/
theorem exists_originalOrdinary_regionalRecovery
    {P : Floer.StripData (I := Iₛ) (M := Pt) σ} {stage : Finset E}
    {i o : mixedStageChord G P stage} (u : Floer.Strip P i o)
    (C : CompletedPhysicalSection G φ axes u δ) :
    ∃ ρ > (0 : ℝ), ∃ Q : Features × Ambient → Fibre, ∃ B > (0 : ℝ),
      ∀ (shift : ℝ) (e : Point → Ambient) (z : Point),
        z ∈ Floer.openStrip → ContDiffAt ℝ ∞ e z → ‖e z‖ ≤ ρ / 2 →
        let ξ := ordinaryRecoveryCoordinates G φ axes u C Q shift e
        ContDiffAt ℝ ∞ ξ z ∧
          (‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ B * (‖e z‖ + ‖fderiv ℝ e z‖)) ∧
          ∀ y : Pt, e z = ι y - ι (stripMap u.map (z + (shift, 0))) →
            ξ z ∈ ball (0 : Fibre) C.tube.radius ∧
              C.tube.tube (z + (shift, 0), ξ z) = y := by
  obtain ⟨ρ, U, Q, hρ, hU, hKU, hQ, hZero, hRecover⟩ :=
    exists_mixedStageCompatibleCoreSpatialRecovery G φ axes (core u) C.frame C.tube.radius_pos
  let κ := mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame
  let χ := mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
  have hK : IsCompact (range κ) := isCompact_range κ.continuous
  obtain ⟨B, hB, hBound⟩ := exists_regional_fiberDifference_firstJet_bound
    Q U hU hρ hQ (range κ) hK hKU (r := ρ / 2) (A := 2 * ‖C.background‖)
    (half_pos hρ).le (half_lt_self hρ) (by positivity)
  refine ⟨ρ, hρ, Q, B, hB, fun shift e z hz he hsmall ↦ ?_⟩
  let a : Point → Features := fun q ↦ χ (q + (shift, 0))
  have hShift (q : Point) (hq : q ∈ Floer.closedStrip) : q + (shift, 0) ∈ Floer.closedStrip := by
    change q.2 ∈ Icc (0 : ℝ) 1 at hq
    change (q + (shift, 0)).2 ∈ Icc (0 : ℝ) 1
    simpa only [Prod.snd_add, add_zero] using hq
  have hzShift : z + (shift, 0) ∈ Floer.openStrip := by
    change z.2 ∈ Ioo (0 : ℝ) 1 at hz
    change (z + (shift, 0)).2 ∈ Ioo (0 : ℝ) 1
    simpa only [Prod.snd_add, add_zero] using hz
  have haOn : ContDiffOn ℝ ∞ a Floer.closedStrip :=
    (contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame).comp
      (contDiff_id.add contDiff_const).contDiffOn hShift
  have ha : ContDiffAt ℝ ∞ a z := haOn.contDiffAt (stripClosed_mem_nhds hz)
  have haK : a z ∈ range κ :=
    mem_range_self (stripParameter (z + (shift, 0)).1, chordParameter (z + (shift, 0)).2)
  have hDa : ‖fderiv ℝ a z‖ ≤ 2 * ‖C.background‖ := by
    have hD : fderiv ℝ a z = fderiv ℝ χ (z + (shift, 0)) :=
      fderiv_comp_add_right (shift, 0)
    rw [hD, ← fderivWithin_of_mem_nhds (stripClosed_mem_nhds hzShift)]
    exact norm_fderivWithin_mixedStageCompatibleCoreSpatialFeatureMap_le G axes (core u)
      C.frame C.background C.background_eq (Ioo_subset_Icc_self hzShift)
  have hp : (a z, e z) ∈ U ×ˢ ball (0 : Ambient) ρ :=
    ⟨hKU haK, mem_ball_zero_iff.mpr (hsmall.trans_lt (half_lt_self hρ))⟩
  have hξ : ContDiffAt ℝ ∞ (ordinaryRecoveryCoordinates G φ axes u C Q shift e) z :=
    (hQ.contDiffAt ((hU.prod isOpen_ball).mem_nhds hp)).comp z (ha.prodMk he)
  have hJet := hBound a e z (ha.differentiableAt (by simp))
    (he.differentiableAt (by simp)) haK hsmall hDa
  have hEq : (fun q : Point ↦ Q (a q, e q) - Q (a q, 0)) =
      ordinaryRecoveryCoordinates G φ axes u C Q shift e := by
    funext q
    have h0 : Q (a q, 0) = 0 := by
      change Q (mixedStageCompatibleCoreSpatialFeatures G axes (core u) C.frame
        (stripParameter (q + (shift, 0)).1, chordParameter (q + (shift, 0)).2), 0) = 0
      exact hZero
        (stripParameter (q + (shift, 0)).1, chordParameter (q + (shift, 0)).2)
    rw [h0, sub_zero]
    rfl
  change ‖(fun q : Point ↦ Q (a q, e q) - Q (a q, 0)) z‖ +
    ‖fderiv ℝ (fun q : Point ↦ Q (a q, e q) - Q (a q, 0)) z‖ ≤ _ at hJet
  rw [hEq] at hJet
  refine ⟨hξ, hJet, fun y hPhysical ↦ ?_⟩
  let q : Square :=
    (stripParameter (z + (shift, 0)).1, chordParameter (z + (shift, 0)).2)
  have hy : ‖ι y - ι ((core u).map q)‖ < ρ := by
    change ‖ι y - ι (stripMap u.map (z + (shift, 0)))‖ < ρ
    rw [← hPhysical]
    exact hsmall.trans_lt (half_lt_self hρ)
  have hRec := hRecover q y hy
  change Q (κ q, e z) ∈ ball (0 : Fibre) C.tube.radius ∧
    C.tube.tube (z + (shift, 0), Q (κ q, e z)) = y
  rw [hPhysical]
  refine ⟨hRec.1, ?_⟩
  have hPull := C.tube.compactTube_pullback (z + (shift, 0))
    (Q (κ q, ι y - ι ((core u).map q)))
  rw [C.compactTube_eq] at hPull
  exact hPull.symm.trans hRec.2

omit [DecidableEq E] in
private theorem ambient_translatedDifference_contDiffAt
    (m n : C(Square, Pt))
    (hm : ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞ (stripMap m) Floer.closedStrip)
    (hn : ContMDiffOn 𝓘(ℝ, Point) Iₛ ∞ (stripMap n) Floer.closedStrip)
    (shift : ℝ) {z : Point} (hz : z ∈ Floer.openStrip) :
    ContDiffAt ℝ ∞
      (fun q : Point ↦ ι (stripMap m q) - ι (stripMap n (q + (shift, 0)))) z := by
  have hmA : ContDiffOn ℝ ∞ (ι ∘ stripMap m) Floer.closedStrip :=
    ((sphereProductInclusion_contMDiff D).comp_contMDiffOn hm).contDiffOn
  have hnA : ContDiffOn ℝ ∞ (ι ∘ stripMap n) Floer.closedStrip :=
    ((sphereProductInclusion_contMDiff D).comp_contMDiffOn hn).contDiffOn
  have hShift (q : Point) (hq : q ∈ Floer.closedStrip) : q + (shift, 0) ∈ Floer.closedStrip := by
    change q.2 ∈ Icc (0 : ℝ) 1 at hq
    change (q + (shift, 0)).2 ∈ Icc (0 : ℝ) 1
    simpa only [Prod.snd_add, add_zero] using hq
  exact (hmA.sub (hnA.comp (contDiff_id.add contDiff_const).contDiffOn hShift)).contDiffAt
    (stripClosed_mem_nhds hz)

section Breakings

variable {F X : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {middle outer : mixedStageChord G P stage}
  {coordinates : ChordFlowCoordinates (I := (sphereProductModel (Dart E))) (M := (Dart E → UnitSphere)) (form := (sphereProductForm (Dart E)))
    P G.vertexConstraint (edgeStage stage) middle.val X}
  {K : Floer.ContinuationData (I := (sphereProductModel (Dart E))) (M := (Dart E → UnitSphere)) (sphereProductForm (Dart E))}
  {lower upper : ChordInterval → Set (Dart E → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)}

local instance ordinaryRecoveryJetProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

/-- The actual negative splice is recovered at an exponentially small
off-centre coordinate of the original ordinary tube, with its whole
original radius, literal preglue centre and original weight. -/
theorem exists_negative_actualOrdinary_spliceRecovery
    {input : C(ChordInterval, Pt)}
    {w : Floer.ContinuationStrip K lower upper input middle.val} {u : Floer.Strip P middle outer}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (C : CompletedPhysicalSection G φ axes u δ)
    (hRate : EndpointRateSupplier P G.vertexConstraint (edgeStage stage) δ)
    (hcol : NegativeExactCollar K lower upper P G.vertexConstraint (edgeStage stage)) :
    ∃ Q : Features × Ambient → Fibre, ∃ rate > (0 : ℝ), δ < rate ∧ ∃ B > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ hR : T.start ≤ R, ∀ z ∈ Floer.openStrip, |z.1 + R / 2| ≤ 1 →
        let ξ := ordinaryRecoveryCoordinates G φ axes u C Q R
          (negativeOrdinaryAmbientDifference coordinates w u ι R)
        ξ z ∈ ball (0 : Fibre) C.tube.radius ∧
          (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
            (z + (R, 0)), ξ z) ∈ mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes (core u) ∧
          C.tube.tube (z + (R, 0), ξ z) = stripMap ((T.frames R hR).tube.map 0) z ∧
          ((fun q ↦ C.tube.tube (q + (R, 0), ξ q)) =ᶠ[𝓝 z]
            stripMap ((T.frames R hR).tube.map 0)) ∧
          ContDiffAt ℝ ∞ ξ z ∧
          ‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ B * Real.exp (-(rate * (R / 2))) := by
  obtain ⟨ρ, hρ, Q, Brecovery, hBrecovery, hRecovery⟩ :=
    exists_originalOrdinary_regionalRecovery G φ axes u C
  obtain ⟨rate, hrate, hgap, Bambient, hBambient, hAmbient⟩ :=
    exists_negative_ordinaryAmbientDifference_exp_of_original_weight coordinates w u incl
      T.preglue_at hRate hcol
  have hAmbient' : ∀ᶠ R in atTop, ∀ z ∈ Floer.openStrip, |z.1 + R / 2| ≤ 1 →
      ‖negativeOrdinaryAmbientDifference coordinates w u ι R z‖ +
        ‖fderiv ℝ (negativeOrdinaryAmbientDifference coordinates w u ι R) z‖ ≤
          Bambient * Real.exp (-(rate * (R / 2))) := by
    simpa only [cobordismFixedBoundary_sphereProductInclusion,
      SmoothEmbedding.coe_ofIsSmoothEmbedding] using hAmbient
  have hhalf : Tendsto (fun R : ℝ ↦ R / 2) atTop atTop :=
    tendsto_id.atTop_div_const two_pos
  have hexp : Tendsto (fun R : ℝ ↦ Bambient * Real.exp (-(rate * (R / 2))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hhalf.const_mul_atTop hrate)).const_mul Bambient
  refine ⟨Q, rate, hrate, hgap, Brecovery * Bambient, mul_pos hBrecovery hBambient, ?_⟩
  filter_upwards [hAmbient', hexp.eventually (Iio_mem_nhds (half_pos hρ))] with R hAmbientR hsmall
  intro hR z hz hwindow
  let e := negativeOrdinaryAmbientDifference coordinates w u ι R
  have he : ContDiffAt ℝ ∞ e z :=
    ambient_translatedDifference_contDiffAt (E := E)
      (negativeBreakingPreglue coordinates w u R) u.map
      (T.preglue_at.at_length R hR).smooth u.smooth R hz
  have hSize := hAmbientR z hz hwindow
  have heSmall : ‖e z‖ ≤ ρ / 2 :=
    ((le_add_of_nonneg_right (norm_nonneg _)).trans hSize).trans hsmall.le
  obtain ⟨hSmooth, hJet, hPhysical⟩ := hRecovery R e z hz he heSmall
  have hDifference : e z =
      ι (stripMap ((T.frames R hR).tube.map 0) z) - ι (stripMap u.map (z + (R, 0))) := by
    rw [(T.frames R hR).centre_map]
    rfl
  obtain ⟨hBall, hRead⟩ := hPhysical _ hDifference
  have hDomain := mem_coefficientDomain_of_tube G φ axes (core u) C.frame C.tube
    C.compactTube_eq (z + (R, 0)) _ hBall
  have hStrict : ‖e z‖ < ρ / 2 :=
    ((le_add_of_nonneg_right (norm_nonneg _)).trans hSize).trans_lt hsmall
  have hNearSmall : ∀ᶠ q in 𝓝 z, ‖e q‖ < ρ / 2 :=
    he.continuousAt.norm.eventually (Iio_mem_nhds hStrict)
  have hGerm : (fun q ↦ C.tube.tube (q + (R, 0),
      ordinaryRecoveryCoordinates G φ axes u C Q R e q)) =ᶠ[𝓝 z]
      stripMap ((T.frames R hR).tube.map 0) := by
    filter_upwards [hNearSmall, (isOpen_Ioo.preimage continuous_snd).mem_nhds hz]
      with q hqSmall hqOpen
    have heq : ContDiffAt ℝ ∞ e q :=
      ambient_translatedDifference_contDiffAt (E := E)
        (negativeBreakingPreglue coordinates w u R) u.map
        (T.preglue_at.at_length R hR).smooth u.smooth R hqOpen
    obtain ⟨_, _, hReadq⟩ := hRecovery R e q hqOpen heq hqSmall.le
    have hDifferenceq : e q =
        ι (stripMap ((T.frames R hR).tube.map 0) q) -
          ι (stripMap u.map (q + (R, 0))) := by
      rw [(T.frames R hR).centre_map]
      rfl
    exact (hReadq _ hDifferenceq).2
  refine ⟨hBall, hDomain, hRead, hGerm, hSmooth, ?_⟩
  exact hJet.trans ((mul_le_mul_of_nonneg_left hSize hBrecovery.le).trans_eq (by ring))

/-- The positive splice has the corresponding actual recovery in the
same original ordinary tube, with the production -R shift and rate >δ. -/
theorem exists_positive_actualOrdinary_spliceRecovery
    {output : C(ChordInterval, Pt)}
    {w : Floer.ContinuationStrip K lower upper middle.val output} {u : Floer.Strip P outer middle}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ coordinates w u)
    (C : CompletedPhysicalSection G φ axes u δ)
    (hRate : EndpointRateSupplier P G.vertexConstraint (edgeStage stage) δ)
    (hcol : PositiveExactCollar K lower upper P G.vertexConstraint (edgeStage stage)) :
    ∃ Q : Features × Ambient → Fibre, ∃ rate > (0 : ℝ), δ < rate ∧ ∃ B > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ hR : T.start ≤ R, ∀ z ∈ Floer.openStrip, |z.1 - R / 2| ≤ 1 →
        let ξ := ordinaryRecoveryCoordinates G φ axes u C Q (-R)
          (positiveOrdinaryAmbientDifference coordinates w u ι R)
        ξ z ∈ ball (0 : Fibre) C.tube.radius ∧
          (mixedStageCompatibleCoreSpatialFeatureMap G axes (core u) C.frame
            (z - (R, 0)), ξ z) ∈ mixedStageCompatibleCoreSpatialCoefficientDomain G φ axes (core u) ∧
          C.tube.tube (z - (R, 0), ξ z) = stripMap ((T.frames R hR).tube.map 0) z ∧
          ((fun q ↦ C.tube.tube (q - (R, 0), ξ q)) =ᶠ[𝓝 z]
            stripMap ((T.frames R hR).tube.map 0)) ∧
          ContDiffAt ℝ ∞ ξ z ∧
          ‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ B * Real.exp (-(rate * (R / 2))) := by
  obtain ⟨ρ, hρ, Q, Brecovery, hBrecovery, hRecovery⟩ :=
    exists_originalOrdinary_regionalRecovery G φ axes u C
  obtain ⟨rate, hrate, hgap, Bambient, hBambient, hAmbient⟩ :=
    exists_positive_ordinaryAmbientDifference_exp_of_original_weight coordinates w u incl
      T.preglue_at hRate hcol
  have hAmbient' : ∀ᶠ R in atTop, ∀ z ∈ Floer.openStrip, |z.1 - R / 2| ≤ 1 →
      ‖positiveOrdinaryAmbientDifference coordinates w u ι R z‖ +
        ‖fderiv ℝ (positiveOrdinaryAmbientDifference coordinates w u ι R) z‖ ≤
          Bambient * Real.exp (-(rate * (R / 2))) := by
    simpa only [cobordismFixedBoundary_sphereProductInclusion,
      SmoothEmbedding.coe_ofIsSmoothEmbedding] using hAmbient
  have hhalf : Tendsto (fun R : ℝ ↦ R / 2) atTop atTop :=
    tendsto_id.atTop_div_const two_pos
  have hexp : Tendsto (fun R : ℝ ↦ Bambient * Real.exp (-(rate * (R / 2))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hhalf.const_mul_atTop hrate)).const_mul Bambient
  refine ⟨Q, rate, hrate, hgap, Brecovery * Bambient, mul_pos hBrecovery hBambient, ?_⟩
  filter_upwards [hAmbient', hexp.eventually (Iio_mem_nhds (half_pos hρ))] with R hAmbientR hsmall
  intro hR z hz hwindow
  let e := positiveOrdinaryAmbientDifference coordinates w u ι R
  have he : ContDiffAt ℝ ∞ e z := by
    change ContDiffAt ℝ ∞ (fun r : Point ↦
      ι (stripMap (positiveBreakingPreglue coordinates w u R) r) -
        ι (stripMap u.map (r - (R, 0)))) z
    simpa only [sub_eq_add_neg, Prod.neg_mk, neg_zero] using
      ambient_translatedDifference_contDiffAt (E := E)
        (positiveBreakingPreglue coordinates w u R) u.map
        (T.preglue_at.at_length R hR).smooth u.smooth (-R) hz
  have hSize := hAmbientR z hz hwindow
  have heSmall : ‖e z‖ ≤ ρ / 2 :=
    ((le_add_of_nonneg_right (norm_nonneg _)).trans hSize).trans hsmall.le
  obtain ⟨hSmooth, hJet, hPhysical⟩ := hRecovery (-R) e z hz he heSmall
  have hDifference : e z =
      ι (stripMap ((T.frames R hR).tube.map 0) z) - ι (stripMap u.map (z + (-R, 0))) := by
    rw [(T.frames R hR).centre_map]
    simp only [e, positiveOrdinaryAmbientDifference, sub_eq_add_neg, Prod.neg_mk, neg_zero]
  obtain ⟨hBall, hRead⟩ := hPhysical _ hDifference
  have hDomain := mem_coefficientDomain_of_tube G φ axes (core u) C.frame C.tube
    C.compactTube_eq (z + (-R, 0)) _ hBall
  have hStrict : ‖e z‖ < ρ / 2 :=
    ((le_add_of_nonneg_right (norm_nonneg _)).trans hSize).trans_lt hsmall
  have hNearSmall : ∀ᶠ q in 𝓝 z, ‖e q‖ < ρ / 2 :=
    he.continuousAt.norm.eventually (Iio_mem_nhds hStrict)
  have hGerm : (fun q ↦ C.tube.tube (q - (R, 0),
      ordinaryRecoveryCoordinates G φ axes u C Q (-R) e q)) =ᶠ[𝓝 z]
      stripMap ((T.frames R hR).tube.map 0) := by
    filter_upwards [hNearSmall, (isOpen_Ioo.preimage continuous_snd).mem_nhds hz]
      with q hqSmall hqOpen
    have heq : ContDiffAt ℝ ∞ e q := by
      change ContDiffAt ℝ ∞ (fun r : Point ↦
        ι (stripMap (positiveBreakingPreglue coordinates w u R) r) -
          ι (stripMap u.map (r - (R, 0)))) q
      simpa only [sub_eq_add_neg, Prod.neg_mk, neg_zero] using
        ambient_translatedDifference_contDiffAt (E := E)
          (positiveBreakingPreglue coordinates w u R) u.map
          (T.preglue_at.at_length R hR).smooth u.smooth (-R) hqOpen
    obtain ⟨_, _, hReadq⟩ := hRecovery (-R) e q hqOpen heq hqSmall.le
    have hDifferenceq : e q =
        ι (stripMap ((T.frames R hR).tube.map 0) q) -
          ι (stripMap u.map (q + (-R, 0))) := by
      rw [(T.frames R hR).centre_map]
      simp only [e, positiveOrdinaryAmbientDifference, sub_eq_add_neg, Prod.neg_mk, neg_zero]
    simpa only [sub_eq_add_neg, Prod.neg_mk, neg_zero] using (hReadq _ hDifferenceq).2
  refine ⟨hBall, ?_, ?_, hGerm, hSmooth, ?_⟩
  · simpa only [sub_eq_add_neg, Prod.neg_mk, neg_zero] using hDomain
  · simpa only [sub_eq_add_neg, Prod.neg_mk, neg_zero] using hRead
  · exact hJet.trans ((mul_le_mul_of_nonneg_left hSize hBrecovery.le).trans_eq (by ring))

end Breakings

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
