module

public import JainFirst.Analysis.StripExponentialLp
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialJetRegularity
public import JainFirst.Floer.V4.PairExistence.StripProductTransportTailC1
import all JainFirst.Floer.Strip
import all JainFirst.Floer.V4.PairExistence.RoundGraphStripSpatialFormula
import all JainFirst.Native.BlockF2TraceBound

/-!
# Longitudinal square integrability of the actual round graph features

The longitudinal derivative kills the time coordinate. The raw sphere
coordinates and the certified product rotations both have exponentially
decaying derivatives. Continuity controls the middle portion of the strip.
-/

public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer JainFirst.Analysis
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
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
local notation "feature" => roundGraphSpatialFeatureMap G φ u T
local notation "raw" => (fun z : Point ↦ fun d : D ↦ ofLp (stripMap v z d : Vec3))
local notation "rotation" => stripMap T.matrixMap

/-- The first two readouts of the selected bounded background are the
actual smooth feature map and its longitudinal derivative. -/
theorem roundGraphSpatialJetBackground_value_and_longitudinal
    (b : Point →ᵇ RoundGraphSpatialJetFeatures E)
    (hJet : ∀ w ∈ closedStrip, b w = roundGraphSpatialJetAt G φ u T w) :
    EqOn (fun w ↦ (b w).1) feature closedStrip ∧
      EqOn (fun w ↦ (b w).2.1)
        (fun w ↦ fderivWithin ℝ feature closedStrip w (1, 0)) closedStrip := by
  exact ⟨fun w hw ↦ congrArg Prod.fst (hJet w hw),
    fun w hw ↦ congrArg (fun q ↦ q.2.1) (hJet w hw)⟩

/-- Every finite-strip feature value belongs to the actual compactified
feature image of the same transport. -/
theorem roundGraphSpatialFeatureMap_range_subset :
    range feature ⊆ range (roundGraphSpatialFeatures G φ u T) := by
  rintro _ ⟨w, rfl⟩
  exact ⟨(stripParameter w.1, chordParameter w.2), rfl⟩

/-- In the longitudinal direction the finite feature derivative has zero
time component, with the two remaining components the genuine derivatives
of the straightened sphere positions and their certified rotations. -/
theorem roundGraphSpatialFeatureMap_fderivWithin_longitudinal {w : Point}
    (hw : w ∈ closedStrip) :
    fderivWithin ℝ feature closedStrip w (1, 0) =
      (0, fderivWithin ℝ raw closedStrip w (1, 0),
        fderivWithin ℝ rotation closedStrip w (1, 0)) := by
  have hu := heightGraphStripStraightenedMap_smooth G X Y φ u
  have hR : ContDiffOn ℝ ∞ raw closedStrip := by
    apply contDiffOn_pi.2
    intro d
    have hd : ContMDiff Iₛ (𝓡 2) ∞ (fun q : P ↦ q d) := contMDiff_apply (i := d)
    exact ((contMDiff_unitSphere_raw.comp hd).comp_contMDiffOn hu).contDiffOn
  have hJ : ContDiffOn ℝ ∞ rotation closedStrip := T.matrixMap_smooth
  have hEq : EqOn feature (fun z : Point ↦ (z.2, raw z, rotation z)) closedStrip := by
    intro z hz
    exact Prod.ext (roundGraphSpatialFeatureMap_time G φ u T hz) rfl
  let A := fderivWithin ℝ raw closedStrip w
  let B := fderivWithin ℝ rotation closedStrip w
  have hD : fderivWithin ℝ feature closedStrip w = (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (A.prod B) := by
    rw [fderivWithin_congr' hEq hw]
    exact (hasFDerivAt_snd.hasFDerivWithinAt.prodMk
      (((hR.differentiableOn (by simp)) w hw).hasFDerivWithinAt.prodMk
        ((hJ.differentiableOn (by simp)) w hw).hasFDerivWithinAt)).fderivWithin
          (uniqueDiffOn_closedStrip w hw)
  exact DFunLike.congr_fun hD (1, 0)

section ChartTails

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A genuine C¹ chart profile yields the same exponential rate for the
longitudinal feature derivative at the selected end. -/
theorem exists_roundGraphSpatialFeature_longitudinal_decay_of_chart
    (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate v d) (T.coords d).matrix)
    (positive : Bool) {a : P} (ha : ∀ t, v (side positive, t) = a)
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, W) P W ∞) (hs : a ∈ ψ.source) (hzero : ψ a = 0)
    {κ C : ℝ} (hκ : 0 < κ) (hC : 0 < C)
    (hProfile : ∀ᶠ s in tail positive, ∀ t ∈ Width,
      stripMap v (s, t) ∈ ψ.source ∧
      ‖ψ (stripMap v (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ stripMap v) closedStrip (s, t)‖ ≤
        C * Real.exp (-κ * |s|)) :
    ∃ B > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Width,
      ‖fderivWithin ℝ feature closedStrip (s, t) (1, 0)‖ ≤ B * Real.exp (-κ * |s|) := by
  let ρ := fun s : ℝ ↦ Real.exp (-κ * |s|)
  have habs : Tendsto (fun s : ℝ ↦ |s|) (tail positive) atTop := by
    cases positive
    · exact tendsto_abs_atBot_atTop
    · exact tendsto_abs_atTop_atTop
  have hρ : Tendsto ρ (tail positive) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (habs.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))
  have hρ₀ : ∀ᶠ s in tail positive, 0 ≤ ρ s :=
    Eventually.of_forall fun _ ↦ Real.exp_nonneg _
  obtain ⟨_, B, hB, hTail⟩ := T.exists_certified_end_C1_of_chart hCert
    (heightGraphStripStraightenedMap_smooth G X Y φ u) positive ha ψ hs hzero hρ hρ₀ hC hProfile
  refine ⟨B, hB, ?_⟩
  filter_upwards [hTail] with s hs
  intro t ht
  let z : Point := (s, t)
  let A := fderivWithin ℝ raw closedStrip z
  let J := fderivWithin ℝ rotation closedStrip z
  let e : Point := (1, 0)
  have he : ‖e‖ = 1 := by simp [e, Prod.norm_def]
  have hA : ‖A e‖ ≤ ‖A‖ := by
    simpa only [he, mul_one] using A.le_opNorm e
  have hJ : ‖J e‖ ≤ ‖J‖ := by
    simpa only [he, mul_one] using J.le_opNorm e
  have hAJ : ‖A‖ + ‖J‖ ≤ B * ρ s := by
    have h := hs t ht
    change ‖raw z - (fun d ↦ ofLp (a d : Vec3))‖ + ‖A‖ +
      ‖rotation z - T.matrixMap (side positive, stripTransportMidpoint)‖ + ‖J‖ ≤ B * ρ s at h
    linarith only [h, norm_nonneg (raw z - (fun d ↦ ofLp (a d : Vec3))),
      norm_nonneg (rotation z - T.matrixMap (side positive, stripTransportMidpoint))]
  have hz : z ∈ closedStrip := ht
  change ‖fderivWithin ℝ feature closedStrip z e‖ ≤ B * ρ s
  rw [roundGraphSpatialFeatureMap_fderivWithin_longitudinal G φ u T hz]
  have hnorm : ‖((0 : ℝ), A e, J e)‖ ≤ ‖A‖ + ‖J‖ := by
    simp only [Prod.norm_def, norm_zero]
    exact max_le (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (max_le (hA.trans (le_add_of_nonneg_right (norm_nonneg J)))
        (hJ.trans (le_add_of_nonneg_left (norm_nonneg A))))
  exact hnorm.trans hAJ

/-- Two checked chart profiles and the compact middle control the actual
longitudinal derivative in L² on the physical strip measure. -/
theorem memLp_roundGraphSpatialFeature_longitudinal_two_of_chart_tails
    (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate v d) (T.coords d).matrix)
    {κ : ℝ} (hκ : 0 < κ)
    (hEnd : ∀ positive : Bool, ∃ (a : P) (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, W) P W ∞),
      (∀ t, v (side positive, t) = a) ∧ a ∈ ψ.source ∧ ψ a = 0 ∧
      ∃ C > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Width,
        stripMap v (s, t) ∈ ψ.source ∧
        ‖ψ (stripMap v (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ stripMap v) closedStrip (s, t)‖ ≤
          C * Real.exp (-κ * |s|)) :
    MemLp (fun w ↦ fderivWithin ℝ feature closedStrip w (1, 0)) 2
      (volume.restrict openStrip) := by
  let f : Point → RoundGraphSpatialFeature E := fun w ↦ fderivWithin ℝ feature closedStrip w (1, 0)
  have hTail (positive : Bool) :
      ∃ B > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Width, ‖f (s, t)‖ ≤ B * Real.exp (-κ * |s|) := by
    obtain ⟨a, ψ, ha, hs, hzero, C, hC, hProfile⟩ := hEnd positive
    exact exists_roundGraphSpatialFeature_longitudinal_decay_of_chart G φ u T
      hCert positive ha ψ hs hzero hκ hC hProfile
  obtain ⟨cL, _, hL⟩ := hTail false
  obtain ⟨cR, _, hR⟩ := hTail true
  obtain ⟨sL, hL⟩ := eventually_atBot.1 hL
  obtain ⟨sR, hR⟩ := eventually_atTop.1 hR
  have hD : ContDiffOn ℝ ∞ (fderivWithin ℝ feature closedStrip) closedStrip :=
    ((contDiffOn_infty_iff_fderivWithin uniqueDiffOn_closedStrip).1
      (contDiffOn_roundGraphSpatialFeatureMap G φ u T)).2
  have hf : ContinuousOn f closedStrip :=
    (hD.clm_apply (contDiffOn_const (c := (1, 0)))).continuousOn
  refine memLp_strip_of_exp_decay hf hκ (C := max cL cR) (R := max (-sL) sR) ?_ 2
  intro w hw hlarge
  rcases le_or_gt 0 w.1 with hs | hs
  · have hs' : sR ≤ w.1 := (le_max_right _ _).trans ((abs_of_nonneg hs) ▸ hlarge)
    simpa only [neg_mul] using (hR w.1 hs' w.2 hw).trans
      (mul_le_mul_of_nonneg_right (le_max_right cL cR) (Real.exp_pos _).le)
  · have hs' : w.1 ≤ sL := by
      rw [abs_of_neg hs] at hlarge
      linarith only [hlarge, le_max_left (-sL) sR]
    simpa only [neg_mul] using (hL w.1 hs' w.2 hw).trans
      (mul_le_mul_of_nonneg_right (le_max_left cL cR) (Real.exp_pos _).le)

end ChartTails

end JainFirst.Floer.V4
