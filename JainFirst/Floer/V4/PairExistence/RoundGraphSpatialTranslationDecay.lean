module

public import JainFirst.Floer.V4.PairExistence.RoundGraphTranslationReadBounds
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap
import all JainFirst.Floer.Strip

/-!
# First-jet decay of the genuine translation field

The chord term depends only on strip time. Two orders of ambient chord
decay therefore bound the longitudinal velocity and its first derivative
through both original edges. The actual reader and its derivative are
bounded by the retained jet background.
-/

public noncomputable section

open Function Manifold Set TauCeti
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 125000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "L" X => V2.decoratedLabels G X
local notation "Width" => Icc (0 : ℝ) 1
local notation "ι" => sphereProductInclusion D

/-- The actual translation field has the first-jet rate of the genuine
ambient chord jets on the same closed strip and with the same reader. -/
theorem exists_roundGraphSpatialTranslationField_decay_of_ambientChordJets
    (A : StripData (I := Iₛ) (sphereProductForm D))
    {input output : HamiltonianChord (I := Iₛ) A (L X) (L Y)} (u : Strip A input output)
    (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ
      (HeightGraphStripMap.ofStrip G X Y u)))
    (b : Point →ᵇ Jets)
    (hJet : ∀ z ∈ closedStrip, b z = roundGraphSpatialJetAt G φ (HeightGraphStripMap.ofStrip G X Y u) T z)
    (rate : ℝ)
    (hEnd : ∀ (out : Bool) (k : ℕ), ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ s t, t ∈ Width →
      (if out then s ≤ -R else R ≤ s) →
      ‖iteratedFDerivWithin ℝ k (fun z : Point ↦ ι (stripMap u.map z) -
        ι ((if out then output else input).val (chordParameter z.2))) closedStrip (s, t)‖ ≤
        C * Real.exp (-rate * |s|)) :
    let ξ := roundGraphSpatialTranslationField G φ (HeightGraphStripMap.ofStrip G X Y u) T
    ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ z ∈ closedStrip, R ≤ |z.1| →
      ‖(ξ z, fderivWithin ℝ ξ closedStrip z (1, 0), fderivWithin ℝ ξ closedStrip z (0, 1))‖ ≤
        C * Real.exp (-rate * |z.1|) := by
  let v := HeightGraphStripMap.ofStrip G X Y u
  let ξ := roundGraphSpatialTranslationField G φ v T
  let H := roundGraphSpatialCentreRead G φ v T
  let f := ι ∘ stripMap u.map
  let w := stripLongitudinal f
  let ρ := fun s : ℝ ↦ Real.exp (-rate * |s|)
  have hξ : ξ = fun z ↦ H z (w z) := rfl
  have hHs := contDiffOn_roundGraphSpatialCentreRead G φ v T
  have hf : ContDiffOn ℝ ∞ f closedStrip :=
    ((sphereProductInclusion_contMDiff D).comp_contMDiffOn u.smooth).contDiffOn
  have hw : ContDiffOn ℝ ∞ w closedStrip :=
    (hf.fderivWithin uniqueDiffOn_closedStrip (by simp)).clm_apply
      (contDiffOn_const (c := ((1, 0) : Point)))
  obtain ⟨M, hM, hBound⟩ := exists_roundGraphSpatialCentreRead_firstJet_bound G φ v T b hJet
  have hLocal (out : Bool) : ∃ C R : ℝ, 0 ≤ C ∧ 0 ≤ R ∧ ∀ z ∈ closedStrip,
      (if out then z.1 ≤ -R else R ≤ z.1) →
      ‖(ξ z, fderivWithin ℝ ξ closedStrip z (1, 0), fderivWithin ℝ ξ closedStrip z (0, 1))‖ ≤ C * ρ z.1 := by
    let g := (if out then output else input).val
    let g₀ : ℝ → Ambient := ι ∘ g ∘ chordParameter
    let p : Point → Ambient := fun z ↦ f z - g₀ z.2
    have hg : ContDiffOn ℝ ∞ g₀ Width :=
      ((sphereProductInclusion_contMDiff D).comp_contMDiffOn
        (if out then output else input).property.2.2.1).contDiffOn
    have hp : ContDiffOn ℝ ∞ p closedStrip :=
      hf.sub (hg.comp contDiffOn_snd (fun _ hz ↦ hz))
    have hEq : EqOn (stripLongitudinal p) w closedStrip :=
      stripLongitudinal_sub_snd_eq f g₀ (hf.differentiableOn (by simp)) (hg.differentiableOn (by simp))
    obtain ⟨C₁, R₁, hC₁, hR₁, hJ₁⟩ := hEnd out 1
    obtain ⟨C₂, R₂, hC₂, hR₂, hJ₂⟩ := hEnd out 2
    let R := max R₁ R₂
    refine ⟨M * (2 * C₁ + C₂), R, by positivity, hR₁.trans (le_max_left _ _), fun z hz hs ↦ ?_⟩
    have hs₁ : if out then z.1 ≤ -R₁ else R₁ ≤ z.1 := by
      cases out
      · exact (le_max_left _ _).trans hs
      · exact hs.trans (neg_le_neg (le_max_left _ _))
    have hs₂ : if out then z.1 ≤ -R₂ else R₂ ≤ z.1 := by
      cases out
      · exact (le_max_right _ _).trans hs
      · exact hs.trans (neg_le_neg (le_max_right _ _))
    have h1 : ‖iteratedFDerivWithin ℝ 1 p closedStrip z‖ ≤ C₁ * ρ z.1 :=
      hJ₁ z.1 z.2 hz hs₁
    have h2 : ‖iteratedFDerivWithin ℝ 2 p closedStrip z‖ ≤ C₂ * ρ z.1 :=
      hJ₂ z.1 z.2 hz hs₂
    have hv : ‖w z‖ ≤ C₁ * ρ z.1 := by
      rw [← hEq hz]
      exact (norm_stripLongitudinal_le_firstJet p hz).trans h1
    have hd : ‖fderivWithin ℝ w closedStrip z‖ ≤ C₂ * ρ z.1 := by
      rw [fderivWithin_congr' hEq.symm hz]
      exact (norm_fderivWithin_stripLongitudinal_le_secondJet (hp.of_le (by simp)) hz).trans h2
    have hD := norm_fderivWithin_closedStrip_clm_apply_le hz
      (hHs.differentiableOn (by simp) z hz) (hw.differentiableOn (by simp) z hz)
    rw [← hξ] at hD
    have hV : ‖ξ z‖ ≤ M * (C₁ * ρ z.1) :=
      ((H z).le_opNorm (w z)).trans
        (mul_le_mul (hBound z hz).1 hv (norm_nonneg _) hM)
    have hF : ‖fderivWithin ℝ ξ closedStrip z‖ ≤ M * (C₂ * ρ z.1) + M * (C₁ * ρ z.1) :=
      hD.trans (add_le_add (mul_le_mul (hBound z hz).1 hd (norm_nonneg _) hM)
        (mul_le_mul (hBound z hz).2 hv (norm_nonneg _) hM))
    calc
      _ ≤ ‖ξ z‖ + ‖fderivWithin ℝ ξ closedStrip z‖ := norm_strip_unweightedJet_le ξ z
      _ ≤ M * (C₁ * ρ z.1) + (M * (C₂ * ρ z.1) + M * (C₁ * ρ z.1)) := add_le_add hV hF
      _ = _ := by ring
  obtain ⟨C₀, R₀, hC₀, hR₀, hL⟩ := hLocal true
  obtain ⟨C₁, R₁, hC₁, _, hR⟩ := hLocal false
  let C := max C₀ C₁
  let R := max R₀ R₁
  refine ⟨C, R, hC₀.trans (le_max_left _ _), hR₀.trans (le_max_left _ _), fun z hz hs ↦ ?_⟩
  rcases lt_or_ge z.1 0 with hneg | hpos
  · have h : z.1 ≤ -R₀ := by
      rw [abs_of_neg hneg] at hs
      linarith [le_max_left R₀ R₁]
    exact (hL z hz h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  · have h : R₁ ≤ z.1 := (le_max_right _ _).trans (by rwa [abs_of_nonneg hpos] at hs)
    exact (hR z hz h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))

end JainFirst.Floer.V4

