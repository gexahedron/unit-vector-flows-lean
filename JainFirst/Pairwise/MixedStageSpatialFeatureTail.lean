module

public import JainFirst.Pairwise.MixedStageSpatialCoefficientDomain
public import JainFirst.Pairwise.MixedStageEndC1
public import JainFirst.Floer.V4.PairExistence.StripProductTransportTailC1
public import JainFirst.Floer.V4.PairExistence.StripJetFeatureBackground
import all JainFirst.Pairwise.MixedStageSpatialTube
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.Strip
import all JainFirst.Pairwise.StageBraneGeometry
import all JainFirst.NativeInterface.V2.Application

/-!
# Bounded mixed-stage feature jets from genuine geometric end decay

The explicit position and rotation fields have bounded cylindrical
derivatives, while time contributes the constant second projection. The
background has the exact three readouts in the finite nonlinear feature
domain.
-/

public noncomputable section

open Filter Function Manifold Matrix Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

variable {V E W : Type} [Fintype E] [NormedAddCommGroup W] [NormedSpace ℝ W]
  (G : Graph V E) (axes : Dart E → Vec3)
  {stage : Finset E} {i o : mixedStageChord G (mixedStageRoundData axes) stage}
  (u : Strip (I := sphereProductModel (Dart E)) (mixedStageRoundData axes) i o)
  (T : StripProductTransport (chordFlowStraightenedMap
    (sphereProductForm_isSymplectic (Dart E)).isNondegenerate u))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Point" => (ℝ × ℝ)
local notation "S" => Floer.closedStrip
local notation "Width" => Icc (0 : ℝ) 1
local notation "EndCoord" b => (ite (b = true) chordFinish chordStart)
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "Straight" => chordFlowStraightenedMap (SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)) u
local notation "feature" => mixedStageSpatialFeatureMap G axes u T

/-- A genuine centered chart on either actual end bounds the full spatial
feature derivative, including the exact time coordinate. -/
theorem exists_mixedStageSpatialFeature_fderivWithin_bound_of_chart
    (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate Straight d) (T.coords d).matrix)
    (positive : Bool) {a : P} (ha : ∀ t, Straight (EndCoord positive, t) = a)
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, W) P W ∞) (hs : a ∈ ψ.source) (hzero : ψ a = 0)
    {κ C : ℝ} (hκ : 0 < κ) (hC : 0 < C)
    (hProfile : ∀ᶠ s in tail positive, ∀ t ∈ Width,
      stripMap Straight (s, t) ∈ ψ.source ∧
      ‖ψ (stripMap Straight (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ stripMap Straight) S (s, t)‖ ≤
        C * Real.exp (-κ * |s|)) :
    ∃ B : ℝ, ∀ᶠ s in tail positive, ∀ t ∈ Width,
      ContinuousLinearMap.opNorm (fderivWithin ℝ feature S (s, t)) ≤ B := by
  let ρ := fun s : ℝ ↦ Real.exp (-κ * |s|)
  have habs : Tendsto (fun s : ℝ ↦ |s|) (tail positive) atTop := by
    cases positive
    · exact tendsto_abs_atBot_atTop
    · exact tendsto_abs_atTop_atTop
  have hρ : Tendsto ρ (tail positive) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (habs.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))
  have hρ₀ : ∀ᶠ s in tail positive, 0 ≤ ρ s := Eventually.of_forall fun _ ↦ Real.exp_nonneg _
  have hu := chordFlowStraightenedMap_smooth (sphereProductForm_isSymplectic D).isNondegenerate u
  obtain ⟨_, B, hB, hBound⟩ := T.exists_certified_end_C1_of_chart
    hCert hu positive ha ψ hs hzero hρ hρ₀ hC hProfile
  let R := fun z : Point ↦ fun d : D ↦ ofLp (stripMap Straight z d : Vec3)
  let J := stripMap T.matrixMap
  have hR : ContDiffOn ℝ ∞ R S := by
    apply contDiffOn_pi.2
    intro d
    have hd : ContMDiff Iₛ (𝓡 2) ∞ (fun q : P ↦ q d) := contMDiff_apply (i := d)
    exact ((contMDiff_unitSphere_raw.comp hd).comp_contMDiffOn hu).contDiffOn
  have hJ : ContDiffOn ℝ ∞ J S := T.matrixMap_smooth
  have hEq : EqOn feature (fun z : Point ↦ (z.2, R z, J z)) S := by
    intro z hz
    apply Prod.ext
    · exact mixedStageSpatialFeatureMap_time G axes u T hz
    · rfl
  refine ⟨max 1 B, ?_⟩
  filter_upwards [hBound] with s hs
  intro t ht
  let z : Point := (s, t)
  let A := fderivWithin ℝ R S z
  let B' := fderivWithin ℝ J S z
  have hD : fderivWithin ℝ feature S z = (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (A.prod B') := by
    rw [fderivWithin_congr' hEq ht]
    exact (hasFDerivAt_snd.hasFDerivWithinAt.prodMk
      (((hR.differentiableOn (by simp)) z ht).hasFDerivWithinAt.prodMk
        ((hJ.differentiableOn (by simp)) z ht).hasFDerivWithinAt)).fderivWithin
          (uniqueDiffOn_closedStrip z ht)
  have hBρ : B * ρ s ≤ B := mul_le_of_le_one_right hB.le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) (abs_nonneg _)))
  have hAB : ‖A‖ + ‖B'‖ ≤ B * ρ s := by
    have h := hs t ht
    change ‖R z - (fun d ↦ ofLp (a d : Vec3))‖ + ‖A‖ +
      ‖J z - T.matrixMap (EndCoord positive, stripTransportMidpoint)‖ + ‖B'‖ ≤ B * ρ s at h
    linarith only [h, norm_nonneg (R z - (fun d ↦ ofLp (a d : Vec3))),
      norm_nonneg (J z - T.matrixMap (EndCoord positive, stripTransportMidpoint))]
  have hA : ‖A‖ ≤ B := (le_add_of_nonneg_right (norm_nonneg B')).trans (hAB.trans hBρ)
  have hB' : ‖B'‖ ≤ B := (le_add_of_nonneg_left (norm_nonneg A)).trans (hAB.trans hBρ)
  change ‖fderivWithin ℝ feature S z‖ ≤ max 1 B
  rw [hD, ContinuousLinearMap.opNorm_prod, Prod.norm_def,
    ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  exact max_le_max (ContinuousLinearMap.norm_snd_le ..) (max_le hA hB')

/-- The actual graph spatial background follows from centered chart
profiles on the two selected ends, with the original compact position image. -/
theorem exists_mixedStageSpatialJetBackground_of_chart_tails
    {U : Set (RoundGraphSpatialFeature E)}
    (hU : range (mixedStageSpatialFeatures G axes u T) ⊆ U)
    (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate Straight d) (T.coords d).matrix)
    {κ : ℝ} (hκ : 0 < κ)
    (hEnd : ∀ positive : Bool, ∃ (a : P) (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, W) P W ∞),
      (∀ t, Straight (EndCoord positive, t) = a) ∧ a ∈ ψ.source ∧ ψ a = 0 ∧
      ∃ C > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Width,
        stripMap Straight (s, t) ∈ ψ.source ∧
        ‖ψ (stripMap Straight (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ stripMap Straight) S (s, t)‖ ≤
          C * Real.exp (-κ * |s|)) :
    ∃ (b : Point →ᵇ RoundGraphSpatialJetFeatures E),
      b ∈ boundedCompositionDomain (U ×ˢ (univ : Set (RoundGraphSpatialFeature E × RoundGraphSpatialFeature E))) ∧
      closure (range b) ⊆ Prod.fst ⁻¹' range (mixedStageSpatialFeatures G axes u T) ∧
        ∀ z ∈ S, b z = mixedStageSpatialJetAt G axes u T z := by
  have hBound (positive : Bool) : ∃ B : ℝ, ∀ᶠ s in tail positive, ∀ t ∈ Width,
      ContinuousLinearMap.opNorm (fderivWithin ℝ feature S (s, t)) ≤ B := by
    obtain ⟨a, ψ, ha, hs, hzero, C, hC, hProf⟩ := hEnd positive
    exact exists_mixedStageSpatialFeature_fderivWithin_bound_of_chart G axes u T
      hCert positive ha ψ hs hzero hκ hC hProf
  exact exists_stripJetFeatureBackground_mem_domain (mixedStageSpatialFeatures G axes u T)
    ((contDiffOn_mixedStageSpatialFeatureMap G axes u T).of_le (by simp))
    hU (hBound false) (hBound true)


private theorem mixedStage_closedStrip_eq_product : S = Set.prod (univ : Set ℝ) Width := by
  ext z
  exact ⟨fun hz ↦ ⟨mem_univ _, hz⟩, fun hz ↦ hz.2⟩

variable [Fintype V] [DecidableEq E] (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The selected height datum's genuine transverse end estimates give a
bounded background for its actual nonstationary or stationary strip. No
coefficient bounds or abstract background are supplied. -/
theorem exists_mixedStageSpatialJetBackground_of_strip
    (hnd : NondegeneratePair
      (I₀ := ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))) (I₁ := nativeStageModel stage)
      (mixedStageRoundData axes) (sphereProductForm_isSymplectic D).isNondegenerate
      (vertexBraneParam G φ) (nativeStageParam stage) (chordFlow (mixedStageRoundData axes) 0))
    (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate Straight d) (T.coords d).matrix)
    {U : Set (RoundGraphSpatialFeature E)} (hU : range (mixedStageSpatialFeatures G axes u T) ⊆ U) :
    ∃ (b : Point →ᵇ RoundGraphSpatialJetFeatures E),
      b ∈ boundedCompositionDomain
        (U ×ˢ (univ : Set (RoundGraphSpatialFeature E × RoundGraphSpatialFeature E))) ∧
      closure (range b) ⊆ Prod.fst ⁻¹' range (mixedStageSpatialFeatures G axes u T) ∧
      ∀ z ∈ S, b z = mixedStageSpatialJetAt G axes u T z := by
  obtain ⟨ψ₀, hx₀, hzero₀, γ₀, hγ₀, h₀⟩ :=
    exists_mixedStage_commonEndC1 G φ axes hnd o true
  obtain ⟨ψ₁, hx₁, hzero₁, γ₁, hγ₁, h₁⟩ :=
    exists_mixedStage_commonEndC1 G φ axes hnd i false
  let κ := min γ₀ γ₁ / 2
  have hκ : 0 < κ := half_pos (lt_min hγ₀ hγ₁)
  have hκ₀ : κ < γ₀ := (half_lt_self (lt_min hγ₀ hγ₁)).trans_le (min_le_left _ _)
  have hκ₁ : κ < γ₁ := (half_lt_self (lt_min hγ₀ hγ₁)).trans_le (min_le_right _ _)
  obtain ⟨B₀, hB₀, hProfile₀⟩ := h₀ i u κ hκ hκ₀
  obtain ⟨B₁, hB₁, hProfile₁⟩ := h₁ o u κ hκ hκ₁
  apply exists_mixedStageSpatialJetBackground_of_chart_tails G axes u T hU hCert hκ
    (W := BoundaryCoordinates (Module.finrank ℝ (V → Fin 3 → ℝ)))
  have hMap : (chordFlowStraightenedStrip (sphereProductForm_isSymplectic D) u).map = Straight := rfl
  intro side
  cases side
  · refine ⟨o.val chordStart, ψ₀, ?_, hx₀, hzero₀, B₀, hB₀, ?_⟩
    · exact chordFlowStraightenedMap_atOutput (sphereProductForm_isSymplectic D).isNondegenerate u
    · simpa only [hMap, mixedStage_closedStrip_eq_product, Bool.false_eq_true, ite_false, ite_true] using hProfile₀
  · refine ⟨i.val chordStart, ψ₁, ?_, hx₁, hzero₁, B₁, hB₁, ?_⟩
    · exact chordFlowStraightenedMap_atInput (sphereProductForm_isSymplectic D).isNondegenerate u
    · simpa only [hMap, mixedStage_closedStrip_eq_product, Bool.false_eq_true, ite_false, ite_true] using hProfile₁

end JainFirst.Pairwise
