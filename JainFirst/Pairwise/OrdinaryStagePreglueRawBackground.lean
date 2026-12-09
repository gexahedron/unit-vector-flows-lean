module

public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
public import JainFirst.Floer.V4.PairExistence.StripProductTransportTailC1
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialFeatureTail
import all JainFirst.Floer.V4.PairExistence.StripJetFeatureBackground
import all JainFirst.Native.BlockF2TraceBound

/-!
# Actual spatial backgrounds from the original finite-product tails

Factorwise endpoint estimates suffice: no simultaneous whole-product
nondegeneracy or chosen whole-product end chart is needed. The certified
rotation construction is applied to the same geometric core, and every
first-jet readout is retained in the original maximum norm.
-/

public noncomputable section

open Filter Function Manifold Matrix Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.OrdinaryStagePreglue

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 180000

variable {V E : Type} [Fintype E] (G : Graph V E) (axes : Dart E → Vec3)
  {s : Finset E} (m : MixedStageCompatibleCoreMap G s)
  (T : StripProductTransport (m.straightened axes))

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "S" => Floer.closedStrip
local notation "End" => (fun b : Bool ↦ ite (b = true) chordFinish chordStart)
local notation "Tail" => (fun b : Bool ↦ ite (b = true) (atTop : Filter ℝ) atBot)
local notation "q" => m.straightened axes
local notation "feature" => mixedStageCompatibleCoreSpatialFeatureMap G axes m T

/-- Construct the true bounded spatial first-jet background from the
literal finitely indexed coordinate profiles of the same preglue. -/
theorem exists_jetBackground_of_raw_tails
    (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate q d) (T.coords d).matrix)
    {κ : ℝ} (hκ : 0 < κ)
    (hEnd : ∀ positive : Bool, ∃ a : Pt,
      (∀ t, q (End positive, t) = a) ∧
      ∀ d : D, ∃ C > (0 : ℝ), ∀ᶠ x in Tail positive, ∀ t ∈ Width,
        DifferentiableWithinAt ℝ (fun z : Point ↦ ofLp (stripMap q z d : Vec3)) S (x, t) ∧
        ‖ofLp (stripMap q (x, t) d : Vec3) - ofLp (a d : Vec3)‖ +
          ‖fderivWithin ℝ (fun z : Point ↦ ofLp (stripMap q z d : Vec3)) S (x, t)‖ ≤
            C * Real.exp (-κ * |x|)) :
    ∃ background : Point →ᵇ RoundGraphSpatialJetFeatures E,
      closure (range background) ⊆
        Prod.fst ⁻¹' range (mixedStageCompatibleCoreSpatialFeatures G axes m T) ∧
      ∀ z ∈ S, background z = mixedStageCompatibleCoreSpatialJetAt G axes m T z := by
  let ρ (x : ℝ) := Real.exp (-κ * |x|)
  let R (z : Point) := fun d : D ↦ ofLp (stripMap q z d : Vec3)
  let J := stripMap T.matrixMap
  have hR : ContDiffOn ℝ ∞ R S := by
    apply contDiffOn_pi.2
    intro d
    exact ((contMDiff_unitSphere_raw.comp (contMDiff_apply (i := d))).comp_contMDiffOn
      (m.straightened_smooth axes)).contDiffOn
  have hJ : ContDiffOn ℝ ∞ J S := T.matrixMap_smooth
  have hEq : EqOn feature (fun z : Point ↦ (z.2, R z, J z)) S := by
    intro z hz
    exact Prod.ext (mixedStageCompatibleCoreSpatialFeatureMap_time G axes m T hz) rfl
  have hBound (positive : Bool) : ∃ B : ℝ, ∀ᶠ x in Tail positive, ∀ t ∈ Width,
      ‖fderivWithin ℝ feature S (x, t)‖ ≤ B := by
    obtain ⟨a, ha, hRaw⟩ := hEnd positive
    have habs : Tendsto (fun x : ℝ ↦ |x|) (Tail positive) atTop := by
      cases positive
      · exact tendsto_abs_atBot_atTop
      · exact tendsto_abs_atTop_atTop
    have hρ : Tendsto ρ (Tail positive) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (habs.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))
    have hρ₀ : ∀ᶠ x in Tail positive, 0 ≤ ρ x := Eventually.of_forall fun _ ↦ Real.exp_nonneg _
    obtain ⟨A, hA, hRawBound⟩ := exists_closedStrip_tail_C1_pi R
      (fun d ↦ ofLp (a d : Vec3)) hρ₀ hRaw
    obtain ⟨_, B, hB, hMatrix⟩ := T.exists_certified_end_C1 hCert positive ha hρ hρ₀ hRaw
    refine ⟨max 1 (max A B), ?_⟩
    filter_upwards [hRawBound, hMatrix] with x hx hX t ht
    have hρle : ρ x ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) (abs_nonneg _))
    have hDR : ‖fderivWithin ℝ R S (x, t)‖ ≤ A :=
      ((le_add_of_nonneg_left (norm_nonneg _)).trans (hx t ht).2).trans
        (mul_le_of_le_one_right hA.le hρle)
    have hDJ : ‖fderivWithin ℝ J S (x, t)‖ ≤ B :=
      ((le_add_of_nonneg_left (norm_nonneg _)).trans (hX t ht)).trans
        (mul_le_of_le_one_right hB.le hρle)
    have hD : fderivWithin ℝ feature S (x, t) =
        (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          ((fderivWithin ℝ R S (x, t)).prod (fderivWithin ℝ J S (x, t))) := by
      rw [fderivWithin_congr' hEq ht]
      exact (hasFDerivAt_snd.hasFDerivWithinAt.prodMk
        (((hR.differentiableOn (by simp)) (x, t) ht).hasFDerivWithinAt.prodMk
          ((hJ.differentiableOn (by simp)) (x, t) ht).hasFDerivWithinAt)).fderivWithin
            (uniqueDiffOn_closedStrip (x, t) ht)
    rw [hD, ContinuousLinearMap.opNorm_prod, Prod.norm_def,
      ContinuousLinearMap.opNorm_prod, Prod.norm_def]
    exact max_le_max (ContinuousLinearMap.norm_snd_le ..) (max_le_max hDR hDJ)
  obtain ⟨background, _, hCompact, hJet⟩ :=
    exists_stripJetFeatureBackground_mem_domain (mixedStageCompatibleCoreSpatialFeatures G axes m T)
      ((contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes m T).of_le (by simp))
      (U := univ) (subset_univ _) (hBound false) (hBound true)
  exact ⟨background, hCompact, hJet⟩

end JainFirst.Pairwise.OrdinaryStagePreglue
