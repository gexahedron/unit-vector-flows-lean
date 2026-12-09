module

public import JainFirst.Pairwise.TrineSpatialSectionEndChart
public import JainFirst.Floer.V4.PairExistence.StripProductTransportTailC1
public import JainFirst.Floer.V4.PairExistence.StripJetFeatureBackground
import all JainFirst.Floer.V4.PairExistence.SphereStripCertifiedTransport
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Pairwise.TrineProductReindex

public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceCore
import all JainFirst.Pairwise.MixedStageRelativeCoreTransportCertificate

/-!
# Genuine jet background of the selected trine preglue

At the actual ends the original compactified map is constant. The same
certified rotation transport gives bounded first jets on the full strip;
the physical transverse coordinate retains its own derivative.
-/

public noncomputable section

open Filter Function Manifold Matrix Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface NativeInterface.V2 TrineReindex
open JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 160000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => (ℝ × ℝ)
local notation "S" => Floer.closedStrip
local notation "P" => (Fin 3 → UnitSphere)
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "Width" => Icc (0 : ℝ) 1
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "side" b => (ite (b = true) chordFinish chordStart)

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {a : HilbertParameters}
  {x : HamiltonianChord (F.data a) globalTrine globalEquators} {upper : Bool}
  {maslov : DiscClass (NativeDiscFacePreglue.sideBrane globalTrine globalEquators upper) → ℤ}
  (hεL : 0 < εL) (hπ : εL < Real.pi)
  (b : JainFirst.Unconditional.DiscNonlinear.TrineFace.Fibre F a x upper maslov)
  (node : ℝ) {ε : ℝ} (hε : 0 < ε)
  (T : StripProductTransport
    (trineSpatialIndexedMap (JainFirst.Unconditional.DiscNonlinear.TrineFace.preglue b node hε)))

open JainFirst.Unconditional.DiscNonlinear.TrineFace

local notation "f" => preglue b node hε
local notation "K" => trineSpatialIndexedMap f
local notation "feature" => trineSpatialResidualFeatureMap f T

include hεL hπ

/-- On each true exterior, the closed-strip first jet of every physical
coordinate is zero. The same within-source proof works on the edges. -/
theorem completedTrineFace_raw_tails (i : Fin 3) (positive : Bool) :
    ∀ᶠ s in tail positive, ∀ t ∈ Width,
      let R := fun z : Point ↦ ofLp (stripMap K z i : Vec3)
      R (s, t) = ofLp (toPi (x.val chordStart) i : Vec3) ∧
        DifferentiableWithinAt ℝ R S (s, t) ∧ fderivWithin ℝ R S (s, t) = 0 := by
  let R := fun z : Point ↦ ofLp (stripMap K z i : Vec3)
  let c := ofLp (toPi (x.val chordStart) i : Vec3)
  have read (s t : ℝ) (ht : t ∈ Width)
      (h : ∀ᶠ z : Point in 𝓝 (s, t), 1 / 4 ≤ |z.1 - node|) :
      R (s, t) = c ∧
        DifferentiableWithinAt ℝ R S (s, t) ∧ fderivWithin ℝ R S (s, t) = 0 := by
    have H : R =ᶠ[𝓝[S] (s, t)] fun _ ↦ c := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h] with z hz hfar
      exact congrArg (fun p : TrineProduct ↦ ofLp (toPi p i : Vec3))
        (preglue_constant_far hεL hπ b node hε hz hfar)
    exact ⟨H.self_of_nhdsWithin ht,
      (H.differentiableWithinAt_iff_of_mem ht).2 (differentiableWithinAt_const c),
      (H.fderivWithin_eq_of_mem (𝕜 := ℝ) ht).trans (fderivWithin_const_apply c)⟩
  cases positive
  · filter_upwards [eventually_lt_atBot (node - 1)] with s hs t ht
    apply read s t ht
    filter_upwards [
      (isOpen_lt continuous_fst continuous_const).mem_nhds
        (show (s, t) ∈ {z : Point | z.1 < node - 1} from hs)] with z hz
    change z.1 < node - 1 at hz
    rw [abs_of_neg (sub_lt_zero.2 (by linarith))]
    linarith
  · filter_upwards [eventually_gt_atTop (node + 1)] with s hs t ht
    apply read s t ht
    filter_upwards [
      (isOpen_lt continuous_const continuous_fst).mem_nhds
        (show (s, t) ∈ {z : Point | node + 1 < z.1} from hs)] with z hz
    change node + 1 < z.1 at hz
    rw [abs_of_pos (sub_pos.2 (by linarith))]
    linarith

/-- The tube's own selected rotation field has certified tails at the
actual constant original chord on both compactified ends. -/
theorem completedTrineFace_transport_certified :
    ∀ i, SphereStripCertifiedTails (stripSphereCoordinate K i) (T.coords i).matrix := by
  apply T.certifiedTails_of_constantEnds (fun _ ↦ toPi (x.val chordStart))
  intro d t
  rw [trineSpatialIndexedMap_apply]
  exact congrArg toPi
    ((preglue_end b node hε d t).trans (chord_constant hεL hπ t))

/-- The actual physical and rotation fields on each end have bounded first
jets. This uses the same original compactified transport. -/
theorem exists_completedTrineFaceFeature_end_C1 (positive : Bool) :
    let R : Point → Fin 3 → Fin 3 → ℝ := fun w i ↦ ofLp (stripMap K w i : Vec3)
    let M := stripMap T.matrixMap
    let m := T.matrixMap (side positive, stripTransportMidpoint)
    (∀ t, T.matrixMap (side positive, t) = m) ∧
    ∃ B > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Width,
      ‖R (s, t) - (fun i ↦ ofLp (toPi (x.val chordStart) i : Vec3))‖ +
      ‖fderivWithin ℝ R S (s, t)‖ + ‖M (s, t) - m‖ + ‖fderivWithin ℝ M S (s, t)‖
        ≤ B * Real.exp (-(1 : ℝ) * |s|) := by
  let R : Point → Fin 3 → Fin 3 → ℝ := fun w i ↦ ofLp (stripMap K w i : Vec3)
  let ρ (s : ℝ) := Real.exp (-(1 : ℝ) * |s|)
  have habs : Tendsto (fun s : ℝ ↦ |s|) (tail positive) atTop := by
    cases positive
    · exact tendsto_abs_atBot_atTop
    · exact tendsto_abs_atTop_atTop
  have hρ : Tendsto ρ (tail positive) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (habs.const_mul_atTop_of_neg (by norm_num))
  have hρ₀ : ∀ᶠ s in tail positive, 0 ≤ ρ s := Eventually.of_forall fun _ ↦ Real.exp_nonneg _
  have hend (d : Bool) (t : ChordInterval) : K (side d, t) = toPi (x.val chordStart) := by
    rw [trineSpatialIndexedMap_apply]
    exact congrArg toPi
      ((preglue_end b node hε d t).trans (chord_constant hεL hπ t))
  have hCert := completedTrineFace_transport_certified hεL hπ b node hε T
  have hRaw (i : Fin 3) : ∃ C > (0 : ℝ), ∀ᶠ s in tail positive, ∀ t ∈ Width,
      DifferentiableWithinAt ℝ (fun w ↦ R w i) S (s, t) ∧
      ‖R (s, t) i - ofLp (toPi (x.val chordStart) i : Vec3)‖ +
        ‖fderivWithin ℝ (fun w ↦ R w i) S (s, t)‖ ≤ C * ρ s := by
    refine ⟨1, one_pos, ?_⟩
    filter_upwards [completedTrineFace_raw_tails hεL hπ b node hε i positive] with s hs t ht
    obtain ⟨hv, hd, hz⟩ := hs t ht
    refine ⟨hd, ?_⟩
    change R (s, t) i = ofLp (toPi (x.val chordStart) i : Vec3) at hv
    change fderivWithin ℝ (fun w ↦ R w i) S (s, t) = 0 at hz
    rw [hv, hz, sub_self, norm_zero, norm_zero, zero_add]
    exact mul_nonneg zero_le_one (Real.exp_nonneg _)
  obtain ⟨hm, B, hB, hmat⟩ := T.exists_certified_end_C1 hCert positive (hend positive) hρ hρ₀ hRaw
  obtain ⟨A, hA, hraw⟩ := exists_closedStrip_tail_C1_pi R
    (fun i ↦ ofLp (toPi (x.val chordStart) i : Vec3)) hρ₀ hRaw
  refine ⟨hm, A + B, add_pos hA hB, ?_⟩
  filter_upwards [hraw, hmat] with s hs hms
  intro t ht
  change _ ≤ (A + B) * ρ s
  rw [add_mul]
  linarith only [(hs t ht).2, hms t ht]

/-- The actual finite background has no unproved first-derivative
boundedness premise: compactification, native end decay, and the certified
spatial transport provide it. -/
theorem exists_completedTrineFaceJetBackground :
    ∃ background : Point →ᵇ TrineSpatialJetFeatures,
      (∀ w ∈ S, background w = trineSpatialResidualJetAt f T w) ∧
      closure (range background) ⊆ Prod.fst ⁻¹' range (trineSpatialFeatures f T) := by
  let R : Point → Fin 3 → Fin 3 → ℝ := fun w i ↦ ofLp (stripMap K w i : Vec3)
  let M := stripMap T.matrixMap
  have hR : ContDiffOn ℝ ∞ R S := by
    apply contDiffOn_pi.2
    intro i
    have hi : ContMDiff Iπ (𝓡 2) ∞ (fun q : P ↦ q i) := contMDiff_apply (i := i)
    exact ((contMDiff_unitSphere_raw.comp (hi.comp contMDiff_toPi)).comp_contMDiffOn (preglue_smooth b node hε)).contDiffOn
  have hM : ContDiffOn ℝ ∞ M S := T.matrixMap_smooth
  have hEq : EqOn feature (fun z : Point ↦ (z.2, R z, M z)) S := by
    intro z hz
    exact Prod.ext (trineSpatialResidualFeatureMap_time f T hz) rfl
  have hDf (z : Point) (hz : z ∈ S) :
      fderivWithin ℝ feature S z =
        (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          ((fderivWithin ℝ R S z).prod (fderivWithin ℝ M S z)) := by
    rw [fderivWithin_congr' hEq hz]
    exact (hasFDerivAt_snd.hasFDerivWithinAt.prodMk
      (((hR.differentiableOn (by simp)) z hz).hasFDerivWithinAt.prodMk
        ((hM.differentiableOn (by simp)) z hz).hasFDerivWithinAt)).fderivWithin
          (uniqueDiffOn_closedStrip z hz)
  have hb (d : Bool) : ∃ B : ℝ, ∀ᶠ s in tail d, ∀ t ∈ Width,
      ‖fderivWithin ℝ feature S (s, t)‖ ≤ B := by
    obtain ⟨_, B, hB, h⟩ := exists_completedTrineFaceFeature_end_C1 hεL hπ b node hε T d
    refine ⟨max 1 B, ?_⟩
    filter_upwards [h] with s hs
    intro t ht
    let z : Point := (s, t)
    have hh := hs t ht
    have hρ : Real.exp (-(1 : ℝ) * |s|) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (abs_nonneg _))
    have h' := hh.trans (mul_le_of_le_one_right hB.le hρ)
    have hA : ‖fderivWithin ℝ R S z‖ ≤ B := by
      change ‖R z - (fun i ↦ ofLp (toPi (x.val chordStart) i : Vec3))‖ + ‖fderivWithin ℝ R S z‖ +
        ‖M z - T.matrixMap (side d, stripTransportMidpoint)‖ + ‖fderivWithin ℝ M S z‖ ≤ B at h'
      linarith only [h', norm_nonneg (R z - (fun i ↦ ofLp (toPi (x.val chordStart) i : Vec3))),
        norm_nonneg (M z - T.matrixMap (side d, stripTransportMidpoint)), norm_nonneg (fderivWithin ℝ M S z)]
    have hB' : ‖fderivWithin ℝ M S z‖ ≤ B := by
      change ‖R z - (fun i ↦ ofLp (toPi (x.val chordStart) i : Vec3))‖ + ‖fderivWithin ℝ R S z‖ +
        ‖M z - T.matrixMap (side d, stripTransportMidpoint)‖ + ‖fderivWithin ℝ M S z‖ ≤ B at h'
      linarith only [h', norm_nonneg (R z - (fun i ↦ ofLp (toPi (x.val chordStart) i : Vec3))),
        norm_nonneg (M z - T.matrixMap (side d, stripTransportMidpoint)), norm_nonneg (fderivWithin ℝ R S z)]
    rw [hDf z ht, ContinuousLinearMap.opNorm_prod, Prod.norm_def,
      ContinuousLinearMap.opNorm_prod, Prod.norm_def]
    exact max_le_max (ContinuousLinearMap.norm_snd_le ..) (max_le hA hB')
  obtain ⟨B, _, hB⟩ := exists_closedStrip_fderivWithin_bound_of_tails
    ((contDiffOn_trineSpatialResidualFeatureMap f T (preglue_smooth b node hε)).of_le (by simp)) (hb false) (hb true)
  exact exists_stripJetFeatureBackground (trineSpatialFeatures f T)
    ((contDiffOn_trineSpatialResidualFeatureMap f T (preglue_smooth b node hε)).of_le (by simp)) hB

end JainFirst.Pairwise.TrineAmbient

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_completedTrineFaceJetBackground' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_completedTrineFaceJetBackground
