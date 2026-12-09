module

public import JainFirst.Analysis.CompactFiberFirstJetComposition
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialRecovery
public import JainFirst.Native.StripAnalysis.StripLongitudinalJet
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain
import all JainFirst.Native.BlockF2TraceBound

/-! First-jet control of the actual inverse displacement coordinates. -/

public noncomputable section

open Function Metric Set
open scoped BoundedContinuousFunction ContDiff Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "χ" => roundGraphSpatialFeatureMap G φ u T
local notation "a" => roundGraphSpatialFeatures G φ u T

/-- The retained background bounds both true coordinate derivatives of
the finite-feature map, including the nondecaying time coordinate. -/
theorem norm_fderivWithin_roundGraphSpatialFeatureMap_le
    (b : Point →ᵇ Jets)
    (hJet : ∀ z ∈ closedStrip, b z = roundGraphSpatialJetAt G φ u T z)
    {z : Point} (hz : z ∈ closedStrip) :
    ‖fderivWithin ℝ χ closedStrip z‖ ≤ 2 * ‖b‖ := by
  have h₀ : ‖fderivWithin ℝ χ closedStrip z (1, 0)‖ ≤ ‖b‖ := by
    have h := congrArg (fun q : Jets ↦ q.2.1) (hJet z hz)
    change (b z).2.1 = fderivWithin ℝ χ closedStrip z (1, 0) at h
    rw [← h]
    exact (norm_fst_le (b z).2).trans ((norm_snd_le (b z)).trans (b.norm_coe_le_norm z))
  have h₁ : ‖fderivWithin ℝ χ closedStrip z (0, 1)‖ ≤ ‖b‖ := by
    have h := congrArg (fun q : Jets ↦ q.2.2) (hJet z hz)
    change (b z).2.2 = fderivWithin ℝ χ closedStrip z (0, 1) at h
    rw [← h]
    exact (norm_snd_le (b z).2).trans ((norm_snd_le (b z)).trans (b.norm_coe_le_norm z))
  exact (norm_plane_linearMap_le_directions (fderivWithin ℝ χ closedStrip z)).trans
    ((add_le_add h₀ h₁).trans_eq (two_mul ‖b‖).symm)

/-- Smoothness holds on the original closed strip, through both brane edges. -/
theorem contDiffOn_roundGraphSpatialRecovery_comp
    {ρ : ℝ} (hρ : 0 < ρ) (U : Set Features) (hKU : range a ⊆ U)
    (Q : Features × Ambient → Fibre)
    (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Ambient) ρ))
    (e : Point → Ambient) (he : ContDiffOn ℝ ∞ e closedStrip)
    (hsmall : ∀ z ∈ closedStrip, ‖e z‖ ≤ ρ / 2) :
    ContDiffOn ℝ ∞ (fun z ↦ Q (χ z, e z)) closedStrip := by
  exact hQ.comp ((contDiffOn_roundGraphSpatialFeatureMap G φ u T).prodMk he)
    (fun z hz ↦ ⟨hKU (mem_range_self (stripParameter z.1, chordParameter z.2)),
      mem_ball_zero_iff.mpr ((hsmall z hz).trans_lt (by linarith))⟩)

/-- Actual inverse coordinates have the first-jet size of the ambient
displacement. The formula only needs to vanish at the actual centre features. -/
theorem exists_roundGraphSpatialRecovery_firstJet_bound
    {ρ : ℝ} (hρ : 0 < ρ) (U : Set Features) (hU : IsOpen U)
    (hKU : range a ⊆ U) (Q : Features × Ambient → Fibre)
    (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Ambient) ρ))
    (e : Point → Ambient) (he : ContDiffOn ℝ ∞ e closedStrip)
    (hsmall : ∀ z ∈ closedStrip, ‖e z‖ ≤ ρ / 2)
    (hzero : ∀ s : Square, Q (a s, 0) = 0)
    (b : Point →ᵇ Jets)
    (hJet : ∀ z ∈ closedStrip, b z = roundGraphSpatialJetAt G φ u T z) :
    let ξ := fun z ↦ Q (χ z, e z)
    ∃ C > (0 : ℝ), ∀ z ∈ closedStrip,
      ‖(ξ z, fderivWithin ℝ ξ closedStrip z (1, 0),
        fderivWithin ℝ ξ closedStrip z (0, 1))‖ ≤
          C * (‖e z‖ + ‖fderivWithin ℝ e closedStrip z‖) := by
  let ξ := fun z ↦ Q (χ z, e z)
  let K := range a
  have hK : IsCompact K := isCompact_range (roundGraphSpatialFeatures G φ u T).continuous
  obtain ⟨C, hC, hbound⟩ := exists_fiberDifference_comp_firstJet_bound
    Q U hU hρ hQ K hK hKU (r := ρ / 2) (A := 2 * ‖b‖)
    (by positivity) (by linarith) (by positivity) closedStrip uniqueDiffOn_closedStrip χ e
    ((contDiffOn_roundGraphSpatialFeatureMap G φ u T).of_le (by simp)) (he.of_le (by simp))
    (fun z _ ↦ mem_range_self (stripParameter z.1, chordParameter z.2)) hsmall
    (fun _ hz ↦ norm_fderivWithin_roundGraphSpatialFeatureMap_le G φ u T b hJet hz)
  have heq : EqOn (fun z ↦ Q (χ z, e z) - Q (χ z, 0)) ξ closedStrip := by
    intro z _
    have hz₀ : Q (χ z, 0) = 0 := hzero (stripParameter z.1, chordParameter z.2)
    simp only [hz₀, sub_zero, ξ]
  refine ⟨C, hC, fun z hz ↦ ?_⟩
  have h₀ := hbound z hz (1, 0) (by simp)
  have h₁ := hbound z hz (0, 1) (by simp)
  have hz₀ : Q (χ z, 0) = 0 := hzero (stripParameter z.1, chordParameter z.2)
  rw [hz₀, sub_zero, fderivWithin_congr' heq hz] at h₀ h₁
  change ‖(ξ z, fderivWithin ℝ ξ closedStrip z (1, 0),
    fderivWithin ℝ ξ closedStrip z (0, 1))‖ ≤ _
  simp only [Prod.norm_def, max_le_iff]
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans h₀,
    (le_add_of_nonneg_left (norm_nonneg _)).trans h₀,
    (le_add_of_nonneg_left (norm_nonneg _)).trans h₁⟩

end JainFirst.Floer.V4
