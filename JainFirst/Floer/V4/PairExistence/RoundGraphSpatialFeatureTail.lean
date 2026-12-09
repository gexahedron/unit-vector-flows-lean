module

public import JainFirst.Floer.V4.PairExistence.StripProductTransportTailC1
public import JainFirst.Floer.V4.PairExistence.StripJetFeatureBackground
import all JainFirst.Floer.V4.PairExistence.RoundGraphStripSpatialFormula
import all JainFirst.Native.BlockF2TraceBound

/-!
# Bounded graph-strip feature jets from genuine geometric end decay

The explicit position and rotation fields have bounded cylindrical
derivatives, while time contributes the constant second projection. The
background has the exact three readouts in the finite nonlinear feature
domain.
-/

public noncomputable section

open Filter Function Manifold Matrix Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

variable {V E W : Type} [Fintype V] [Fintype E] [NormedAddCommGroup W] [NormedSpace ℝ W] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Point" => (ℝ × ℝ)
local notation "S" => Floer.closedStrip
local notation "Width" => Icc (0 : ℝ) 1
local notation "side" b => (ite (b = true) chordFinish chordStart)
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "v" => heightGraphStripStraightenedMap G X Y φ u
local notation "feature" => roundGraphSpatialFeatureMap G φ u T

/-- A genuine centered chart on either actual end bounds the full spatial
feature derivative, including the exact time coordinate. -/
theorem exists_roundGraphSpatialFeature_fderivWithin_bound_of_chart
    (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate v d) (T.coords d).matrix)
    (positive : Bool) {a : P} (ha : ∀ t, v (side positive, t) = a)
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, W) P W ∞) (hs : a ∈ ψ.source) (hzero : ψ a = 0)
    {κ C : ℝ} (hκ : 0 < κ) (hC : 0 < C)
    (hProfile : ∀ᶠ s in tail positive, ∀ t ∈ Width,
      stripMap v (s, t) ∈ ψ.source ∧
      ‖ψ (stripMap v (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ stripMap v) S (s, t)‖ ≤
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
  have hu := heightGraphStripStraightenedMap_smooth G X Y φ u
  obtain ⟨_, B, hB, hBound⟩ := T.exists_certified_end_C1_of_chart
    hCert hu positive ha ψ hs hzero hρ hρ₀ hC hProfile
  let R := fun z : Point ↦ fun d : D ↦ ofLp (stripMap v z d : Vec3)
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
    · exact roundGraphSpatialFeatureMap_time G φ u T hz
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
      ‖J z - T.matrixMap (side positive, stripTransportMidpoint)‖ + ‖B'‖ ≤ B * ρ s at h
    linarith only [h, norm_nonneg (R z - (fun d ↦ ofLp (a d : Vec3))),
      norm_nonneg (J z - T.matrixMap (side positive, stripTransportMidpoint))]
  have hA : ‖A‖ ≤ B := (le_add_of_nonneg_right (norm_nonneg B')).trans (hAB.trans hBρ)
  have hB' : ‖B'‖ ≤ B := (le_add_of_nonneg_left (norm_nonneg A)).trans (hAB.trans hBρ)
  change ‖fderivWithin ℝ feature S z‖ ≤ max 1 B
  rw [hD, ContinuousLinearMap.opNorm_prod, Prod.norm_def,
    ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  exact max_le_max (ContinuousLinearMap.norm_snd_le ..) (max_le hA hB')

/-- The actual graph spatial background follows from centered chart
profiles on the two selected ends, with the original compact position image. -/
theorem exists_roundGraphSpatialJetBackground_of_chart_tails
    {U : Set (RoundGraphSpatialFeature E)}
    (hU : range (roundGraphSpatialFeatures G φ u T) ⊆ U)
    (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate v d) (T.coords d).matrix)
    {κ : ℝ} (hκ : 0 < κ)
    (hEnd : ∀ positive : Bool, ∃ (a : P) (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, W) P W ∞),
      (∀ t, v (side positive, t) = a) ∧ a ∈ ψ.source ∧ ψ a = 0 ∧
      ∃ C > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Width,
        stripMap v (s, t) ∈ ψ.source ∧
        ‖ψ (stripMap v (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ stripMap v) S (s, t)‖ ≤
          C * Real.exp (-κ * |s|)) :
    ∃ (b : Point →ᵇ RoundGraphSpatialJetFeatures E),
      b ∈ boundedCompositionDomain (U ×ˢ (univ : Set (RoundGraphSpatialFeature E × RoundGraphSpatialFeature E))) ∧
      closure (range b) ⊆ Prod.fst ⁻¹' range (roundGraphSpatialFeatures G φ u T) ∧
        ∀ z ∈ S, b z = roundGraphSpatialJetAt G φ u T z := by
  have hBound (positive : Bool) : ∃ B : ℝ, ∀ᶠ s in tail positive, ∀ t ∈ Width,
      ContinuousLinearMap.opNorm (fderivWithin ℝ feature S (s, t)) ≤ B := by
    obtain ⟨a, ψ, ha, hs, hzero, C, hC, hProf⟩ := hEnd positive
    exact exists_roundGraphSpatialFeature_fderivWithin_bound_of_chart G φ u T
      hCert positive ha ψ hs hzero hκ hC hProf
  exact exists_roundGraphSpatialJetBackground G φ u T hU (hBound false) (hBound true)

end JainFirst.Floer.V4
