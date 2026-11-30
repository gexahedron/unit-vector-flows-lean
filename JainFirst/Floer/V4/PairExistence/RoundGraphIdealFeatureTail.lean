module

public import JainFirst.Floer.V4.PairExistence.RoundGraphFeatureTailReadout
import all JainFirst.Floer.V4.PairExistence.RoundGraphStripSpatialFormula

/-! The actual chord first jet is an affine time profile with a
constant limiting rotation and boundary value. -/

public noncomputable section

open Filter Function Manifold Matrix Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000

variable {V E W : Type} [Fintype V] [Fintype E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "side" b => (ite (b = true) chordFinish chordStart)
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "v" => heightGraphStripStraightenedMap G X Y φ u
local notation "f" => roundGraphSpatialFeatureMap G φ u T
local notation "c" => roundGraphSpatialFeatures G φ u T
local notation "Features" => RoundGraphSpatialFeature E

/-- Extend the true compactified end feature in its exact time slot. -/
@[expose] def roundGraphIdealFeature (b : Bool) (t : ℝ) : Features :=
  (t,(c (side b,stripTransportMidpoint)).2)

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
theorem contDiff_roundGraphIdealFeature (b : Bool) : ContDiff ℝ ∞ (roundGraphIdealFeature G φ u T b) :=
  contDiff_id.prodMk contDiff_const

theorem fderiv_roundGraphIdealFeature_comp_snd (b : Bool) (t : ℝ) :
    (fderiv ℝ (roundGraphIdealFeature G φ u T b) t).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) =
      roundGraphIdealFeatureDerivative E := by
  have hD : HasFDerivAt (roundGraphIdealFeature G φ u T b)
      ((ContinuousLinearMap.id ℝ ℝ).prod 0) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const _ _)
  rw [hD.fderiv]
  apply ContinuousLinearMap.ext
  intro z
  rfl

/-- Certified tails give arbitrary uniform first-jet closeness to
the exact affine profile. The returned plateau equality uses the
same rotations and endpoint features as the finite splice. -/
theorem exists_roundGraphIdealFeature_tail_readback
    (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate v d) (T.coords d).matrix)
    (b : Bool) {a : P} (ha : ∀ t, v (side b,t) = a)
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ,W) P W ∞) (hψ : a ∈ ψ.source) (hψ₀ : ψ a = 0)
    {κ C : ℝ} (hκ : 0 < κ) (hC : 0 < C)
    (hProfile : ∀ᶠ s in tail b, ∀ t ∈ Width,
      stripMap v (s,t) ∈ ψ.source ∧
      ‖ψ (stripMap v (s,t))‖ + ‖fderivWithin ℝ (ψ ∘ stripMap v) closedStrip (s,t)‖ ≤ C*Real.exp (-κ*|s|)) :
    (∀ t, T.matrixMap (side b,t) = T.matrixMap (side b,stripTransportMidpoint)) ∧
    (∀ t : ChordInterval, roundGraphIdealFeature G φ u T b t = c (side b,t)) ∧
    ∀ ε > (0 : ℝ), ∀ᶠ s : ℝ in tail b, ∀ t ∈ Width,
      ‖f (s,t)-roundGraphIdealFeature G φ u T b t‖ < ε ∧
      ‖fderivWithin ℝ f closedStrip (s,t)-
        (fderiv ℝ (roundGraphIdealFeature G φ u T b) t).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)‖ < ε := by
  let ρ (s : ℝ) := Real.exp (-κ*|s|)
  have hAbs : Tendsto (fun s : ℝ ↦ |s|) (tail b) atTop := by
    cases b
    · exact tendsto_abs_atBot_atTop
    · exact tendsto_abs_atTop_atTop
  have hρ : Tendsto ρ (tail b) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hAbs.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))
  obtain ⟨hEnd,K,hK,hBounds⟩ := exists_roundGraphSpatialFeature_tail_jet_of_chart
    G φ u T hCert b ha ψ hψ hψ₀ hρ (Eventually.of_forall fun _ ↦ Real.exp_nonneg _) hC hProfile
  have hExact (t : ChordInterval) : roundGraphIdealFeature G φ u T b t = c (side b,t) := by
    change ((t : ℝ),(fun d ↦ ofLp (v (side b,stripTransportMidpoint) d : Vec3)),
      T.matrixMap (side b,stripTransportMidpoint)) =
      ((t : ℝ),(fun d ↦ ofLp (v (side b,t) d : Vec3)),T.matrixMap (side b,t))
    rw [ha t,ha stripTransportMidpoint,hEnd t]
  refine ⟨hEnd,hExact,fun ε hε ↦ ?_⟩
  have hDecay : Tendsto (fun s ↦ K*ρ s) (tail b) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hρ
  filter_upwards [hBounds,hDecay.eventually (gt_mem_nhds hε)] with s hs hSmall t ht
  rw [fderiv_roundGraphIdealFeature_comp_snd]
  let τ : ChordInterval := ⟨t,ht⟩
  have h := (hs τ).trans_lt hSmall
  rw [← hExact τ] at h
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans_lt h,
    (le_add_of_nonneg_left (norm_nonneg _)).trans_lt h⟩

end JainFirst.Floer.V4
