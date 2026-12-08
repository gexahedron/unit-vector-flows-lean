module

public import JainFirst.Pairwise.NativeOrdinarySliceClosenessEndRates
public import JainFirst.Pairwise.TrineSpatialNativeAmbientJets
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW
public import JainFirst.Native.StripAnalysis.DifferenceDecay
import all JainFirst.Native.NativeDiscFacePreglueOrdinary
import all JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceCore

/-!
# Actual end decay about the original disc preglues

Each literal preglue equals its full Hamiltonian chord on both complete
tails.  Consequently the native strip's original end jets give the
ambient displacement decay at a rate above the unchanged retained
weight.  The centre is not assumed to be a Floer solution.  Constants
and the tail cutoff may depend on the fixed face, scale and strip.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscSliceCoordinates

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeBaseStage NativeOrdinarySliceCoverage
open OrdinaryStage SelectedWeight DiscNonlinear NativeDiscFacePreglue
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Point" => (ℝ × ℝ)

/-- Equality to the same full chord outside a compact longitudinal
window transfers every actual end jet, hence the value and full first
derivative, to the displacement from a nonsolution preglue. -/
theorem difference_firstJet_decay_of_common_tails
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f g c : Point → B) (rate R₀ : ℝ)
    (hTail : ∀ z ∈ Floer.closedStrip, R₀ ≤ |z.1| → g z = c z)
    (hEnd : ∀ (out : Bool) (k : ℕ), ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧
      ∀ z ∈ Floer.closedStrip, (if out then z.1 ≤ -R else R ≤ z.1) →
        ‖iteratedFDerivWithin ℝ k (f - c) Floer.closedStrip z‖ ≤
          C * Real.exp (-rate * |z.1|)) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ z ∈ Floer.closedStrip, R ≤ |z.1| →
      ‖(f - g) z‖ + ‖fderivWithin ℝ (f - g) Floer.closedStrip z‖ ≤
        C * Real.exp (-rate * |z.1|) := by
  apply exists_strip_firstJet_decay_of_jets (f - g) rate
  intro k
  obtain ⟨C₀, R₀', hC₀, hR₀', h₀⟩ := hEnd true k
  obtain ⟨C₁, R₁, _, _, h₁⟩ := hEnd false k
  let R := max (R₀ + 1) (max R₀' R₁)
  have hR₀ : R₀ + 1 ≤ R := le_max_left _ _
  have hR₁ : R₀' ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR₂ : R₁ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨max C₀ C₁, R, hC₀.trans (le_max_left _ _), hR₀'.trans hR₁, ?_⟩
  intro z hz hR
  have hFar : R₀ < |z.1| := by linarith only [hR₀, hR]
  have hEq : f - g =ᶠ[𝓝[Floer.closedStrip] z] f - c := by
    filter_upwards [self_mem_nhdsWithin,
      (continuous_abs.comp continuous_fst).continuousWithinAt.tendsto.eventually
        (Ioi_mem_nhds hFar)] with y hy hFarY
    simp only [Pi.sub_apply, hTail y hy hFarY.le]
  have hAt : (f - g) z = (f - c) z := by
    simp only [Pi.sub_apply, hTail z hz hFar.le]
  rw [hEq.iteratedFDerivWithin_eq hAt k]
  rcases lt_or_ge z.1 0 with hneg | hpos
  · have hs : z.1 ≤ -R₀' := by
      rw [abs_of_neg hneg] at hR
      linarith only [hR₁, hR]
    exact (h₀ z hz hs).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  · have hs : R₁ ≤ z.1 := hR₂.trans (by rwa [abs_of_nonneg hpos] at hR)
    exact (h₁ z hz hs).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))

private theorem far_from_node {node : ℝ} {z : Point}
    (h : |node| + 1 ≤ |z.1|) : (1 : ℝ) / 4 ≤ |z.1 - node| := by
  have ht : |z.1| ≤ |z.1 - node| + |node| := by
    simpa only [sub_add_cancel] using abs_add_le (z.1 - node) node
  linarith only [h, ht]

section Ordinary

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ rate : ℝ}

/-- The actual original ordinary preglue has decaying displacement to
every same-ended native strip.  The empty stage uses the same original
local packet, and no new smaller weight is selected. -/
theorem ordinary_preglue_difference_decay
    (hw : StageWeight G φ P δ)
    (hPacket : OriginalLocalPacket εL P.local_pos P.local_lt_pi rate δ F aL)
    (s : Finset E) (c : RetainedOrdinaryDiscCarrier P s)
    (node ε : ℝ) (hε : 0 < ε) (w : Strip (P.data s) c.1 c.1) :
    ∃ γ > δ,
      let e : Point → (Dart E → Vec3) := fun z ↦
        sphereProductInclusion (Dart E) (stripMap w.map z) -
        sphereProductInclusion (Dart E) (stripMap (ordinaryPreglue c.2.2 node hε) z)
      ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ z ∈ Floer.closedStrip, R ≤ |z.1| →
        ‖e z‖ + ‖fderivWithin ℝ e Floer.closedStrip z‖ ≤ C * Real.exp (-γ * |z.1|) := by
  obtain ⟨γ, hγ, hJets, _, _⟩ :=
    exists_same_packet_ordinary_three_end_rates hw hPacket c.1 c.1 c.1
  refine ⟨γ, hγ, ?_⟩
  apply difference_firstJet_decay_of_common_tails
    (fun z ↦ sphereProductInclusion (Dart E) (stripMap w.map z))
    (fun z ↦ sphereProductInclusion (Dart E)
      (stripMap (ordinaryPreglue c.2.2 node hε) z))
    (fun z ↦ sphereProductInclusion (Dart E) (c.1.val (chordParameter z.2)))
    γ (|node| + 1)
  · intro z hz hFar
    apply congrArg (sphereProductInclusion (Dart E))
    exact fibrePreglue_eq_chord_of_far
      (sphereProductForm_isSymplectic (Dart E)).isNondegenerate c.2.2 node hε hz
      (far_from_node hFar)
  · intro out k
    obtain ⟨C, R, hC, hR, h⟩ := hJets w out k
    refine ⟨C, R, hC, hR, ?_⟩
    intro z hz hs
    have hSub (a b : Point → (Dart E → Vec3)) :
        a - b = (fun y ↦ a y - b y) := by
      funext y
      simp only [Pi.sub_apply]
    simpa only [hSub, ite_self, Prod.mk.eta] using h z.1 z.2 hz hs

end Ordinary

section Trine

variable {εL : ℝ} {hεL : 0 < εL} {hπ : εL < Real.pi}
  {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters} {rate δ : ℝ}

/-- The original local-S packet supplies the rate above its retained
weight for the actual same-ended strip.  The literal preglue is exactly
its full chord on both tails, independently of the insertion scale. -/
theorem trine_preglue_difference_decay
    (hPacket : OriginalLocalPacket εL hεL hπ rate δ F aL)
    (j : RetainedOriginalTrineDiscCarrier F aL)
    (node ε : ℝ) (hε : 0 < ε) (w : Strip (F.data aL) j.1 j.1) :
    ∃ γ > δ,
      let e : Point → (Fin 3 → Vec3) := fun z ↦
        trineSpatialInclusion (stripMap w.map z) -
        trineSpatialInclusion (stripMap (TrineFace.preglue j.2.2 node hε) z)
      ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ z ∈ Floer.closedStrip, R ≤ |z.1| →
        ‖e z‖ + ‖fderivWithin ℝ e Floer.closedStrip z‖ ≤ C * Real.exp (-γ * |z.1|) := by
  obtain ⟨gap, hAcc, _⟩ := hPacket
  obtain ⟨_, hδ, _, _, _, _, _, hGap, hDecay, _⟩ := hAcc
  let γ := (δ + gap j.1) / 2
  have hδGap : δ < gap j.1 := (hGap j.1).1.2
  have hδγ : δ < γ := by dsimp [γ]; linarith only [hδGap]
  have hγGap : γ < gap j.1 := by dsimp [γ]; linarith only [hδGap]
  have hγ : 0 < γ := hδ.trans hδγ
  have hDecayW := (hDecay j.1 j.1).2 γ hδγ (lt_min hγGap hγGap) w
  let a : Bool → TrineProduct := fun _ ↦ j.1.val chordStart
  have ha (out : Bool) (t : ChordInterval) :
      (if out then j.1 else j.1).val t = a out := by
    simpa only [ite_self, a] using
      (TrineFace.chord_constant (x := j.1) hεL hπ t)
  have hJets := exists_trineSpatialAmbientChordJets_of_decay w hγ hDecayW a ha
  refine ⟨γ, hδγ, ?_⟩
  apply difference_firstJet_decay_of_common_tails
    (fun z ↦ trineSpatialInclusion (stripMap w.map z))
    (fun z ↦ trineSpatialInclusion (stripMap (TrineFace.preglue j.2.2 node hε) z))
    (fun z ↦ trineSpatialInclusion (j.1.val (chordParameter z.2)))
    γ (|node| + 1)
  · intro z hz hFar
    apply congrArg trineSpatialInclusion
    exact fibrePreglue_eq_chord_of_far isSymplectic_trineProductForm.isNondegenerate
      j.2.2 node hε hz (far_from_node hFar)
  · intro out k
    obtain ⟨C, R, hC, hR, h⟩ := hJets out k
    refine ⟨C, R, hC, hR, ?_⟩
    intro z hz hs
    have hSub (a b : Point → (Fin 3 → Vec3)) :
        a - b = (fun y ↦ a y - b y) := by
      funext y
      simp only [Pi.sub_apply]
    simpa only [hSub, ite_self, Prod.mk.eta] using h z.1 z.2 hz hs

end Trine

end JainFirst.Unconditional.DiscSliceCoordinates
