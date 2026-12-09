module

public import JainFirst.Pairwise.CobordismFixedBoundaryNativeTubeRecovery
public import JainFirst.Analysis.CompactFiberFirstJetComposition
public import JainFirst.Native.StripAnalysis.StripLongitudinalJet
import all JainFirst.Native.BlockF2TraceBound

/-! Smooth coordinates of genuine nearby native maps on the full physical closed
strip, with a uniform first-jet estimate in the original fibre model. -/

public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer JainFirst.Analysis
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type*}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]


variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {center : C(Square, M)} {A : C(Square, E →L[ℝ] W)}

local notation "Features" => CobordismFixedBoundaryFeatures E W
local notation "a" => cobordismFixedBoundaryFeature i center A
local notation "q" => (fun z : Point ↦ (stripParameter (Prod.fst z), chordParameter (Prod.snd z)))
local notation "χ" => (fun z : Point ↦ a (q z))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
/-- The fixed physical coefficients use the actual ambient centre and unchanged frame. -/
private theorem contDiffOn_nativeReadoutFeatures
    (hA : ContDiffOn ℝ ∞ (fun w : Point ↦ A (q w)) closedStrip)
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap center) closedStrip) :
    ContDiffOn ℝ ∞ χ closedStrip := by
  have ht : ContDiffOn ℝ ∞ (fun w : Point ↦ (chordParameter w.2).val) closedStrip := by
    refine contDiff_snd.contDiffOn.congr fun w hw ↦ ?_
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one hw)
  have hc : ContDiffOn ℝ ∞ (i ∘ stripMap center) closedStrip :=
    (i.contMDiff.comp_contMDiffOn hu).contDiffOn
  exact ht.prodMk (hc.prodMk hA)

/-- Recover every sufficiently close smooth native map in the original tube,
with a common first-jet constant chosen before the perturbed map. The conclusion
does not yet assert reverse brane traces or membership of a weighted space. -/
theorem CobordismFixedBoundaryCompactTube.exists_nativeStripReadout
    [I.Boundaryless] [IsManifold I ∞ M]
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ center A)
    {r₀ A₀ : ℝ} (hr₀ : 0 < r₀) (hA₀ : 0 ≤ A₀)
    (hA : ContDiffOn ℝ ∞ (fun w : Point ↦ A (q w)) closedStrip)
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap center) closedStrip)
    (hχ : ∀ z ∈ closedStrip, ‖fderivWithin ℝ χ closedStrip z‖ ≤ A₀) :
    ∃ (ρ C : ℝ) (Q : Features × W → E), 0 < ρ ∧ 0 < C ∧
      ∀ (u : C(Square, M)),
        ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) closedStrip →
        let b : Point → W := fun z ↦ i (u (q z)) - i (center (q z))
        (∀ z ∈ closedStrip, ‖b z‖ ≤ ρ) →
        let v : Point → E := fun z ↦ Q (χ z, b z)
        ContDiffOn ℝ ∞ v closedStrip ∧
        ∀ z ∈ closedStrip,
          v z ∈ ball (0 : E) (min T.radius r₀) ∧ T.tube (q z, v z) = u (q z) ∧
          ‖v z‖ + ‖fderivWithin ℝ v closedStrip z‖ ≤
            C * (‖b z‖ + ‖fderivWithin ℝ b closedStrip z‖) := by
  obtain ⟨U, Q, σ, hU, hKU, hσ, hQ, hzero, hrecover⟩ :=
    T.exists_nativeDisplacementRecovery hr₀
  let ρ := σ / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρσ : ρ < σ := by dsimp [ρ]; linarith
  let K := range a
  have hK : IsCompact K := isCompact_range (cobordismFixedBoundaryFeature i center A).continuous
  obtain ⟨C, hC, hbound⟩ := exists_fiberDifference_firstJet_bound Q U hU hσ hQ K hK
    hKU hρ.le hρσ hA₀
  refine ⟨ρ, C, Q, hρ, hC, ?_⟩
  intro u hus b hsmall v
  have hb : ContDiffOn ℝ ∞ b closedStrip :=
    ((i.contMDiff.comp_contMDiffOn hus).contDiffOn).sub
      ((i.contMDiff.comp_contMDiffOn hu).contDiffOn)
  have hχs : ContDiffOn ℝ ∞ χ closedStrip := contDiffOn_nativeReadoutFeatures hA hu
  have hmap : MapsTo (fun z ↦ (χ z, b z)) closedStrip (U ×ˢ ball (0 : W) σ) :=
    fun z hz ↦ ⟨hKU (mem_range_self (q z)), mem_ball_zero_iff.mpr ((hsmall z hz).trans_lt hρσ)⟩
  have hv : ContDiffOn ℝ ∞ v closedStrip := hQ.comp (hχs.prodMk hb) hmap
  refine ⟨hv, fun z hz ↦ ?_⟩
  have hrec := hrecover (q z) (u (q z)) (hmap hz).2
  refine ⟨hrec.1, hrec.2, ?_⟩
  let P : Features × W → E := fun p ↦ Q p - Q (p.1, 0)
  have hPs : ContDiffOn ℝ ∞ P (U ×ˢ ball (0 : W) σ) :=
    hQ.sub (hQ.comp (contDiffOn_fst.prodMk contDiffOn_const)
      (fun p hp ↦ ⟨hp.1, mem_ball_self hσ⟩))
  have hd := (hPs.contDiffAt ((hU.prod isOpen_ball).mem_nhds (hmap hz))).differentiableAt
    (by simp)
  have hda := (hχs.differentiableOn (by simp) z hz).hasFDerivWithinAt
  have hdb := (hb.differentiableOn (by simp) z hz).hasFDerivWithinAt
  have hpv : (P ∘ fun w ↦ (χ w, b w)) = v := by
    funext w
    change Q (χ w, b w) - Q (χ w, 0) = Q (χ w, b w)
    rw [hzero (q w), sub_zero]
  have hcomp := (hd.hasFDerivAt.comp_hasFDerivWithinAt z (hda.prodMk hdb)).fderivWithin
    (uniqueDiffOn_closedStrip z hz)
  rw [hpv] at hcomp
  have hvbound : ∀ d : Point, ‖d‖ ≤ 1 →
      ‖v z‖ + ‖fderivWithin ℝ v closedStrip z d‖ ≤
        C * (‖b z‖ + ‖fderivWithin ℝ b closedStrip z‖) := by
    intro d hd'
    have hda' : ‖fderivWithin ℝ χ closedStrip z d‖ ≤ A₀ :=
      ((fderivWithin ℝ χ closedStrip z).le_opNorm d).trans
        ((mul_le_mul (hχ z hz) hd' (norm_nonneg _) hA₀).trans_eq (mul_one A₀))
    have hdb' : ‖fderivWithin ℝ b closedStrip z d‖ ≤ ‖fderivWithin ℝ b closedStrip z‖ :=
      ((fderivWithin ℝ b closedStrip z).le_opNorm d).trans
        ((mul_le_mul_of_nonneg_left hd' (norm_nonneg _)).trans_eq (mul_one _))
    have h := hbound (χ z) (mem_range_self (q z)) (b z) (hsmall z hz) _ (fderivWithin ℝ b closedStrip z d) hda'
    rw [hzero (q z), sub_zero] at h
    change ‖v z‖ + ‖fderiv ℝ P (χ z, b z)
      (fderivWithin ℝ χ closedStrip z d, fderivWithin ℝ b closedStrip z d)‖ ≤ _ at h
    rw [hcomp]
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add_right hdb' _) hC.le)
  -- A bound uniform on the closed unit ball controls the operator norm itself.
  have hdBound : ‖fderivWithin ℝ v closedStrip z‖ ≤
      C * (‖b z‖ + ‖fderivWithin ℝ b closedStrip z‖) - ‖v z‖ := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm
    · have h0 := hvbound 0 (by simp)
      simp only [map_zero, norm_zero, add_zero] at h0
      linarith
    · intro d hd
      have h := hvbound d hd.le
      linarith
  linarith

end JainFirst.Pairwise
