module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialTranslationField
public import JainFirst.Native.StripAnalysis.StripLongitudinalJet
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain
import all JainFirst.Native.BlockF2TraceBound

/-!
# Bounded first jets of the actual spatial reader

The centre reader is smooth on a compact set of genuine physical features.
The retained background bounds the two first jet directions of those
features in the original cylindrical product norm.
-/

public noncomputable section

open Function Metric Set
open scoped BoundedContinuousFunction ContDiff Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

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

/-- The true ambient linear reader at the zero displacement. -/
@[expose] def roundGraphSpatialCentreRead (z : Point) : Ambient →L[ℝ] Fibre :=
  roundGraphSpatialRead G φ u (χ z, 0)

theorem contDiffOn_roundGraphSpatialCentreRead :
    ContDiffOn ℝ ∞ (roundGraphSpatialCentreRead G φ u T) closedStrip :=
  (contDiffOn_roundGraphSpatialRead G φ u).comp
    ((contDiffOn_roundGraphSpatialFeatureMap G φ u T).prodMk (contDiffOn_const (c := (0 : Fibre))))
      (fun z _ ↦ roundGraphSpatialCentre_mem_coefficientDomain G φ u T z)

/-- Both the value and the true first derivative of the geometric reader
are bounded by one constant on the full strip. -/
theorem exists_roundGraphSpatialCentreRead_firstJet_bound
    (b : Point →ᵇ Jets)
    (hJet : ∀ z ∈ closedStrip, b z = roundGraphSpatialJetAt G φ u T z) :
    ∃ C ≥ (0 : ℝ), ∀ z ∈ closedStrip,
      ‖roundGraphSpatialCentreRead G φ u T z‖ ≤ C ∧
        ‖fderivWithin ℝ (roundGraphSpatialCentreRead G φ u T) closedStrip z‖ ≤ C := by
  let R := roundGraphSpatialCentreRead G φ u T
  let i : Features → Features × Fibre := fun p ↦ (p, 0)
  let U := i ⁻¹' roundGraphSpatialCoefficientDomain G φ u
  let Ψ := roundGraphSpatialRead G φ u ∘ i
  let K := range (roundGraphSpatialFeatures G φ u T)
  have hi : ContDiff ℝ ∞ i := contDiff_id.prodMk contDiff_const
  have hU : IsOpen U := (isOpen_roundGraphSpatialCoefficientDomain G φ u).preimage hi.continuous
  have hΨ : ContDiffOn ℝ ∞ Ψ U :=
    (contDiffOn_roundGraphSpatialRead G φ u).comp hi.contDiffOn (fun _ hz ↦ hz)
  have hΨ' : ContDiffOn ℝ ∞ (fderiv ℝ Ψ) U := hΨ.fderiv_of_isOpen hU (by simp)
  obtain ⟨U₀, r, _, hr, hK₀, hProd⟩ := exists_roundGraphSpatialCoefficientDomain G φ u T
  have hKU : K ⊆ U := fun _ hz ↦ hProd ⟨hK₀ hz, mem_ball_self hr⟩
  have hMap : MapsTo (roundGraphSpatialFeatures G φ u T) univ U :=
    fun x _ ↦ hKU (mem_range_self x)
  have hComp : Continuous (Ψ ∘ roundGraphSpatialFeatures G φ u T) :=
    continuousOn_univ.1 (hΨ.continuousOn.comp ((roundGraphSpatialFeatures G φ u T).continuous.continuousOn) hMap)
  have hComp' : Continuous (fderiv ℝ Ψ ∘ roundGraphSpatialFeatures G φ u T) :=
    continuousOn_univ.1 (hΨ'.continuousOn.comp ((roundGraphSpatialFeatures G φ u T).continuous.continuousOn) hMap)
  obtain ⟨M, hM⟩ := (isCompact_range hComp).isBounded.exists_norm_le
  let Q := (univ : Set Square) ×ˢ closedBall (0 : Features) 1
  let ev := fun p : Square × Features ↦ fderiv ℝ Ψ (roundGraphSpatialFeatures G φ u T p.1) p.2
  have hQ : IsCompact Q := isCompact_univ.prod (isCompact_closedBall _ _)
  have hev : Continuous ev := (hComp'.comp continuous_fst).clm_apply continuous_snd
  obtain ⟨N, hN⟩ := (hQ.image hev).isBounded.exists_norm_le
  let C := max 0 M + max 0 N * (2 * ‖b‖)
  refine ⟨C, by positivity, fun z hz ↦ ?_⟩
  let x := (stripParameter z.1, chordParameter z.2)
  have hzK : χ z ∈ K := mem_range_self (stripParameter z.1, chordParameter z.2)
  have hdχ : DifferentiableWithinAt ℝ χ closedStrip z :=
    (contDiffOn_roundGraphSpatialFeatureMap G φ u T).differentiableOn (by simp) z hz
  have hdΨ := ((hΨ (χ z) (hKU hzK)).contDiffAt (hU.mem_nhds (hKU hzK))).differentiableAt (by simp)
  have hD : fderivWithin ℝ R closedStrip z = (fderiv ℝ Ψ (χ z)).comp (fderivWithin ℝ χ closedStrip z) :=
    (hdΨ.hasFDerivAt.comp_hasFDerivWithinAt z hdχ.hasFDerivWithinAt).fderivWithin
      (uniqueDiffOn_closedStrip z hz)
  have h₀ : ‖fderivWithin ℝ χ closedStrip z (1, 0)‖ ≤ ‖b‖ := by
    have h := congrArg (fun a : Jets ↦ a.2.1) (hJet z hz)
    change (b z).2.1 = fderivWithin ℝ χ closedStrip z (1, 0) at h
    rw [← h]
    exact (norm_fst_le (b z).2).trans ((norm_snd_le (b z)).trans (b.norm_coe_le_norm z))
  have h₁ : ‖fderivWithin ℝ χ closedStrip z (0, 1)‖ ≤ ‖b‖ := by
    have h := congrArg (fun a : Jets ↦ a.2.2) (hJet z hz)
    change (b z).2.2 = fderivWithin ℝ χ closedStrip z (0, 1) at h
    rw [← h]
    exact (norm_snd_le (b z).2).trans ((norm_snd_le (b z)).trans (b.norm_coe_le_norm z))
  have hχ : ‖fderivWithin ℝ χ closedStrip z‖ ≤ 2 * ‖b‖ :=
    (norm_plane_linearMap_le_directions (fderivWithin ℝ χ closedStrip z)).trans
      ((add_le_add h₀ h₁).trans_eq (two_mul ‖b‖).symm)
  have hvalue : ‖R z‖ ≤ M := hM _ (mem_range_self x)
  have hreadDeriv : ContinuousLinearMap.opNorm (fderiv ℝ Ψ (χ z)) ≤ max 0 N := by
    let A := fderiv ℝ Ψ (χ z)
    apply A.opNorm_le_bound' (le_max_left 0 N)
    intro a ha
    let a₀ := ‖a‖⁻¹ • a
    have ha₀ : ‖a₀‖ = 1 := by
      simp only [a₀, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg a)), inv_mul_cancel₀ ha]
    have haBall : a₀ ∈ closedBall (0 : Features) 1 := by
      rw [mem_closedBall, dist_zero_right]
      exact ha₀.le
    have hmem : (x, a₀) ∈ Q := ⟨mem_univ _, haBall⟩
    have hEval : ‖A a₀‖ ≤ max 0 N := (hN _ (mem_image_of_mem ev hmem)).trans (le_max_right _ _)
    have hscale : ‖a‖ • a₀ = a := by simp only [a₀, smul_smul, mul_inv_cancel₀ ha, one_smul]
    calc
      ‖A a‖ = ‖A (‖a‖ • a₀)‖ := congrArg (fun q : Features ↦ ‖A q‖) hscale.symm
      _ = ‖A a₀‖ * ‖a‖ := by
        rw [map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg a), mul_comm]
      _ ≤ max 0 N * ‖a‖ := mul_le_mul_of_nonneg_right hEval (norm_nonneg _)
  have hderiv : ‖fderivWithin ℝ R closedStrip z‖ ≤ max 0 N * (2 * ‖b‖) := by
    rw [hD]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hreadDeriv hχ (norm_nonneg _) (le_max_left _ _))
  change ‖R z‖ ≤ C ∧ ‖fderivWithin ℝ R closedStrip z‖ ≤ C
  exact ⟨hvalue.trans ((le_max_right _ _).trans (le_add_of_nonneg_right (by positivity))),
    hderiv.trans (le_add_of_nonneg_left (le_max_left _ _))⟩

end JainFirst.Floer.V4

