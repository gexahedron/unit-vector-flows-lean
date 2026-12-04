module

public import JainFirst.Analysis.CompactFiberFirstJetComposition
public import JainFirst.Unconditional.StageRegularity.Frame.SpatialRecovery
public import JainFirst.Native.StripAnalysis.StripLongitudinalJet
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
import all JainFirst.Native.BlockF2TraceBound

/-!
# First-jet control of the mixed-stage inverse displacement coordinates (package T1)

Mixed-stage analogue of `RoundGraphSpatialRecoveryEstimate.lean`, for any compatible core `m` and
transport `T`:

* `norm_fderivWithin_mixedStageCompatibleCoreSpatialFeatureMap_le`: a bounded background equal to the
  true jet `mixedStageCompatibleCoreSpatialJetAt` on the closed strip bounds the derivative of the
  feature map by `2 * ‖background‖`;
* `contDiffOn_mixedStageCompatibleCoreSpatialRecovery_comp`: composing a recovery with a small smooth
  ambient displacement is smooth on the closed strip;
* `exists_mixedStageCompatibleCoreSpatialRecovery_firstJet_bound`: the recovered coordinates have
  the first-jet size of the ambient displacement.
-/

@[expose] public noncomputable section

open Function Metric Set
open scoped BoundedContinuousFunction ContDiff Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageRegularity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 150000

variable {V E : Type} [Fintype E] (G : Graph V E)
  (axes : Dart E → Vec3)
  {stage : Finset E} (m : MixedStageCompatibleCoreMap G stage)
  (T : StripProductTransport (m.straightened axes))

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "χ" => mixedStageCompatibleCoreSpatialFeatureMap G axes m T
local notation "κ" => mixedStageCompatibleCoreSpatialFeatures G axes m T

/-- A bounded background equal to the true jet of the core on the closed strip bounds both
coordinate derivatives of the finite-feature map, including the nondecaying time coordinate. -/
theorem norm_fderivWithin_mixedStageCompatibleCoreSpatialFeatureMap_le
    (b : Point →ᵇ Jets)
    (hJet : ∀ z ∈ Floer.closedStrip, b z = mixedStageCompatibleCoreSpatialJetAt G axes m T z)
    {z : Point} (hz : z ∈ Floer.closedStrip) :
    ‖fderivWithin ℝ χ Floer.closedStrip z‖ ≤ 2 * ‖b‖ := by
  have h₀ : ‖fderivWithin ℝ χ Floer.closedStrip z (1, 0)‖ ≤ ‖b‖ := by
    have h := congrArg (fun q : Jets ↦ q.2.1) (hJet z hz)
    change (b z).2.1 = fderivWithin ℝ χ Floer.closedStrip z (1, 0) at h
    rw [← h]
    exact (norm_fst_le (b z).2).trans ((norm_snd_le (b z)).trans (b.norm_coe_le_norm z))
  have h₁ : ‖fderivWithin ℝ χ Floer.closedStrip z (0, 1)‖ ≤ ‖b‖ := by
    have h := congrArg (fun q : Jets ↦ q.2.2) (hJet z hz)
    change (b z).2.2 = fderivWithin ℝ χ Floer.closedStrip z (0, 1) at h
    rw [← h]
    exact (norm_snd_le (b z).2).trans ((norm_snd_le (b z)).trans (b.norm_coe_le_norm z))
  exact (norm_plane_linearMap_le_directions (fderivWithin ℝ χ Floer.closedStrip z)).trans
    ((add_le_add h₀ h₁).trans_eq (two_mul ‖b‖).symm)

/-- Composing a recovery `Q` (smooth on `U ×ˢ ball 0 ρ`, `range κ ⊆ U`) with a smooth ambient
displacement of size at most `ρ / 2` is smooth on the closed strip, through both brane edges. -/
theorem contDiffOn_mixedStageCompatibleCoreSpatialRecovery_comp
    {ρ : ℝ} (hρ : 0 < ρ) (U : Set Features) (hKU : range κ ⊆ U)
    (Q : Features × Ambient → Fibre)
    (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Ambient) ρ))
    (e : Point → Ambient) (he : ContDiffOn ℝ ∞ e Floer.closedStrip)
    (hsmall : ∀ z ∈ Floer.closedStrip, ‖e z‖ ≤ ρ / 2) :
    ContDiffOn ℝ ∞ (fun z ↦ Q (χ z, e z)) Floer.closedStrip := by
  exact hQ.comp ((contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes m T).prodMk he)
    (fun z hz ↦ ⟨hKU (mem_range_self (stripParameter z.1, chordParameter z.2)),
      mem_ball_zero_iff.mpr ((hsmall z hz).trans_lt (by linarith))⟩)

/-- The recovered coordinates `ξ z = Q (χ z, e z)` have the first-jet size of the ambient
displacement `e`. The recovery only needs to vanish at the centre features. -/
theorem exists_mixedStageCompatibleCoreSpatialRecovery_firstJet_bound
    {ρ : ℝ} (hρ : 0 < ρ) (U : Set Features) (hU : IsOpen U)
    (hKU : range κ ⊆ U) (Q : Features × Ambient → Fibre)
    (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0 : Ambient) ρ))
    (e : Point → Ambient) (he : ContDiffOn ℝ ∞ e Floer.closedStrip)
    (hsmall : ∀ z ∈ Floer.closedStrip, ‖e z‖ ≤ ρ / 2)
    (hzero : ∀ q : Square, Q (κ q, 0) = 0)
    (b : Point →ᵇ Jets)
    (hJet : ∀ z ∈ Floer.closedStrip, b z = mixedStageCompatibleCoreSpatialJetAt G axes m T z) :
    let ξ := fun z ↦ Q (χ z, e z)
    ∃ C > (0 : ℝ), ∀ z ∈ Floer.closedStrip,
      ‖(ξ z, fderivWithin ℝ ξ Floer.closedStrip z (1, 0),
        fderivWithin ℝ ξ Floer.closedStrip z (0, 1))‖ ≤
          C * (‖e z‖ + ‖fderivWithin ℝ e Floer.closedStrip z‖) := by
  let ξ := fun z ↦ Q (χ z, e z)
  let K := range κ
  have hK : IsCompact K := isCompact_range (mixedStageCompatibleCoreSpatialFeatures G axes m T).continuous
  obtain ⟨C, hC, hbound⟩ := exists_fiberDifference_comp_firstJet_bound
    Q U hU hρ hQ K hK hKU (r := ρ / 2) (A := 2 * ‖b‖)
    (by positivity) (by linarith) (by positivity) Floer.closedStrip uniqueDiffOn_closedStrip χ e
    ((contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G axes m T).of_le (by simp))
    (he.of_le (by simp))
    (fun z _ ↦ mem_range_self (stripParameter z.1, chordParameter z.2)) hsmall
    (fun _ hz ↦ norm_fderivWithin_mixedStageCompatibleCoreSpatialFeatureMap_le G axes m T b hJet hz)
  have heq : EqOn (fun z ↦ Q (χ z, e z) - Q (χ z, 0)) ξ Floer.closedStrip := by
    intro z _
    have hz₀ : Q (χ z, 0) = 0 := hzero (stripParameter z.1, chordParameter z.2)
    simp only [hz₀, sub_zero, ξ]
  refine ⟨C, hC, fun z hz ↦ ?_⟩
  have h₀ := hbound z hz (1, 0) (by simp)
  have h₁ := hbound z hz (0, 1) (by simp)
  have hz₀ : Q (χ z, 0) = 0 := hzero (stripParameter z.1, chordParameter z.2)
  rw [hz₀, sub_zero, fderivWithin_congr' heq hz] at h₀ h₁
  change ‖(ξ z, fderivWithin ℝ ξ Floer.closedStrip z (1, 0),
    fderivWithin ℝ ξ Floer.closedStrip z (0, 1))‖ ≤ _
  simp only [Prod.norm_def, max_le_iff]
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans h₀,
    (le_add_of_nonneg_left (norm_nonneg _)).trans h₀,
    (le_add_of_nonneg_left (norm_nonneg _)).trans h₁⟩

end JainFirst.Unconditional.StageRegularity
