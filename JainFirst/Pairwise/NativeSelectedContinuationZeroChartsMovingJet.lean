module

public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsNativeRecovery
public import JainFirst.Pairwise.NativeSelectedContinuationSectionMovingFeature
public import JainFirst.Analysis.CompactFiberFirstJetComposition
public import JainFirst.Native.StripAnalysis.StripLongitudinalJet
import all JainFirst.Native.BlockF2TraceBound

/-! Full first-jet decay is preserved by the exact tapered inverse shear of
the original moving chart. The estimates use the physical chord cancellation
before pulling back; they do not assign a new weight to a transformed end. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => ChordInterval × ChordInterval

variable {D : Type} [Fintype D]
local notation "MoverTarget[" n "]" => CobordismFixedBoundaryAmbient (n → UnitSphere)
local notation "Target" => MoverTarget[D]
local notation "MoverModel[" n "]" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel n))
local notation "I" => MoverModel[D]
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "i" => cobordismFixedBoundary_fullAmbientInclusion D

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)

variable {form : SmoothTwoForm MoverModel[D] MoverTarget[D]} {D₀ : ContinuationData form}
  {low high : ChordInterval → Set MoverTarget[D]}
  {input output : C(ChordInterval, MoverTarget[D])}

/-- A uniform centre-dependent bound for the actual inverse shear, on both
closed edges as well as on the interior. This bounds true jets of differences,
not the difference of two merely pointwise asymptotic values. -/
theorem exists_planarGauge_pullback_firstJet_bound
    (u : ContinuationStrip D₀ low high input output) {δ : ℝ}
    (huEnd : ContinuationStripFullEndJets u δ) :
    ∃ B > (0 : ℝ), ∀ (v : C(Square, Target)),
      ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap v) Floer.closedStrip →
      let e : Point → A := fun z ↦ i (stripMap v z) - i (stripMap u.map z)
      let e' : Point → A := fun z ↦ i (stripMap (planarGaugePullbackCenter W forward v) z) -
        i (stripMap (planarGaugePullbackCenter W forward u.map) z)
      (∀ z ∈ Floer.closedStrip, ‖e z‖ ≤ 1) →
      ∀ z ∈ Floer.closedStrip, ‖e' z‖ ≤ B * ‖e z‖ ∧
        ‖e' z‖ + ‖fderivWithin ℝ e' Floer.closedStrip z‖ ≤ B *
          (‖e z‖ + ‖fderivWithin ℝ e Floer.closedStrip z‖) := by
  let clock : C(Square, ℝ) := ⟨taperedGaugeClock forward, continuous_taperedGaugeClock forward⟩
  let up : C(Square, A) := ⟨i ∘ u.map, (i).contMDiff.continuous.comp u.map.continuous⟩
  let χ : C(Square, ℝ × A) := clock.prodMk up
  let F (p : (ℝ × A) × A) : A := planarGaugeAmbientMotion W (-p.1.1) (p.1.2 + p.2)
  have hF : ContDiff ℝ ∞ F :=
    (contDiff_planarGaugeAmbientMotion W).comp
      (contDiff_fst.fst.neg.prodMk (contDiff_fst.snd.add contDiff_snd))
  have hClock : ContDiffOn ℝ ∞ (stripMap clock) Floer.closedStrip := contDiffOn_taperedGaugeClock forward
  have hUp : ContDiffOn ℝ ∞ (stripMap up) Floer.closedStrip :=
    ((i).contMDiff.comp_contMDiffOn u.smooth).contDiffOn
  obtain ⟨C, hC, hBoundClock⟩ := exists_taperedGaugeClock_firstJetBound forward
  obtain ⟨P, hP, hBoundUp⟩ :=
    global_firstJet_bound_of_continuationStripFullEndJets huEnd i (i).contMDiff
  obtain ⟨K, hK, hKχ⟩ := exists_nativeContinuation_prodMk_firstJetBound clock up
    hClock hUp hC hP hBoundClock hBoundUp
  let Kχ := range χ
  have hKc : IsCompact Kχ := isCompact_range χ.continuous
  have hχc : ContDiffOn ℝ ∞ (stripMap χ) Floer.closedStrip := hClock.prodMk hUp
  have hχmap : MapsTo (stripMap χ) Floer.closedStrip Kχ := fun z _ ↦
    mem_range_self (stripParameter z.1, chordParameter z.2)
  obtain ⟨B, hB, hEstimate⟩ := exists_fiberDifference_firstJet_bound F univ isOpen_univ
    (ρ := 2) (by norm_num) hF.contDiffOn Kχ hKc (subset_univ _)
    (r := 1) (by norm_num) (by norm_num) hK
  refine ⟨3 * B, by positivity, ?_⟩
  intro v hv e e' he z hz
  let Q : Point → A := fun w ↦ F (stripMap χ w, e w) - F (stripMap χ w, 0)
  have heq : EqOn Q e' Floer.closedStrip := by
    intro w _
    let q : Square := (stripParameter w.1, chordParameter w.2)
    change planarGaugeAmbientMotion W (-clock q) (i (u.map q) + (i (v q) - i (u.map q))) -
      planarGaugeAmbientMotion W (-clock q) (i (u.map q) + 0) = e' w
    rw [show i (u.map q) + (i (v q) - i (u.map q)) = i (v q) by abel,
      add_zero, planarGaugeAmbientMotion_inclusion, planarGaugeAmbientMotion_inclusion]
    rfl
  have heD : ContDiffOn ℝ ∞ e Floer.closedStrip :=
    (((i).contMDiff.comp_contMDiffOn hv).contDiffOn).sub hUp
  let G (p : (ℝ × A) × A) : A := F p - F (p.1, 0)
  have hG : ContDiff ℝ ∞ G := hF.sub (hF.comp (contDiff_fst.prodMk contDiff_const))
  have hIn : HasFDerivWithinAt (fun w : Point ↦ (stripMap χ w, e w))
      ((fderivWithin ℝ (stripMap χ) Floer.closedStrip z).prod
        (fderivWithin ℝ e Floer.closedStrip z)) Floer.closedStrip z :=
    ((hχc.differentiableOn (by simp) z hz).hasFDerivWithinAt).prodMk
      (heD.differentiableOn (by simp) z hz).hasFDerivWithinAt
  have hOut : HasFDerivAt G (fderiv ℝ G (stripMap χ z, e z)) (stripMap χ z, e z) :=
    ((hG.differentiable (by simp)) (stripMap χ z, e z)).hasFDerivAt
  have hChain : HasFDerivWithinAt Q
      ((fderiv ℝ G (stripMap χ z, e z)).comp
        ((fderivWithin ℝ (stripMap χ) Floer.closedStrip z).prod
          (fderivWithin ℝ e Floer.closedStrip z))) Floer.closedStrip z :=
    hOut.comp_hasFDerivWithinAt z hIn
  have hChain' := hChain.congr' (fun _ hw ↦ (heq hw).symm) hz
  have hValue : ‖e' z‖ ≤ B * ‖e z‖ := by
    have h := hEstimate (stripMap χ z) (hχmap hz) (e z) (he z hz) 0 0
      (by simpa only [norm_zero] using hK)
    have h' := (le_add_of_nonneg_right (norm_nonneg _)).trans h
    simpa only [Q, heq hz, norm_zero, add_zero] using h'
  refine ⟨hValue.trans (by nlinarith [mul_nonneg hB.le (norm_nonneg (e z))]), ?_⟩
  let dₛ : Point := (1,0)
  let dₜ : Point := (0,1)
  have hDir (d : Point) (hd : ‖d‖ ≤ 1) :
      ‖e' z‖ + ‖fderivWithin ℝ e' Floer.closedStrip z d‖ ≤
        B * (‖e z‖ + ‖fderivWithin ℝ e Floer.closedStrip z‖) := by
    have hDer := DFunLike.congr_fun (hChain'.fderivWithin (uniqueDiffOn_closedStrip z hz)) d
    change fderivWithin ℝ e' Floer.closedStrip z d = _ at hDer
    rw [hDer, ← heq hz]
    have ha : ‖fderivWithin ℝ (stripMap χ) Floer.closedStrip z d‖ ≤ K :=
      ((fderivWithin ℝ (stripMap χ) Floer.closedStrip z).le_opNorm d).trans
        ((mul_le_mul (hKχ z hz) hd (norm_nonneg _) hK).trans_eq (mul_one K))
    have hb : ‖fderivWithin ℝ e Floer.closedStrip z d‖ ≤ ‖fderivWithin ℝ e Floer.closedStrip z‖ :=
      ((fderivWithin ℝ e Floer.closedStrip z).le_opNorm d).trans
        ((mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans_eq (mul_one _))
    exact (hEstimate (stripMap χ z) (hχmap hz) (e z) (he z hz) _ _ ha).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hb _) hB.le)
  have hs := hDir dₛ (by simp [dₛ, Prod.norm_def])
  have ht := hDir dₜ (by simp [dₜ, Prod.norm_def])
  have hNorm := norm_plane_linearMap_le_directions (fderivWithin ℝ e' Floer.closedStrip z)
  dsimp only [dₛ, dₜ] at hs ht
  have hPos := norm_nonneg (e' z)
  have hPN : 0 ≤ B * (‖e z‖ + ‖fderivWithin ℝ e Floer.closedStrip z‖) :=
    mul_nonneg hB.le (add_nonneg (norm_nonneg _) (norm_nonneg _))
  nlinarith only [hs, ht, hNorm, hPos, hPN]

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
