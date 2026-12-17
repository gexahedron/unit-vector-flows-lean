module

public import JainFirst.Pairwise.CobordismFixedBoundaryTranslation
public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm

/-!
# Transfer of actual ambient velocity estimates to the native translate

Compactness of the genuine frame provides one lower norm bound across the
whole strip. The frame product rule transfers decay of the ambient
longitudinal velocity and its derivative to the exact native weighted
jet. No independent decay input for the native representative is assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer
open Floer.V4 (exists_norm_bounds_of_compact_injective_family)
open NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5900000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem fixedBoundaryTranslation_uniqueDiff : UniqueDiffOn ℝ closedStrip := by
  have he : closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := Set.ext (fun z ↦ by simp [closedStrip])
  rw [he]
  exact uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]

/-- The actual finite ambient readout of the physical longitudinal velocity. -/
def cobordismFixedBoundary_ambientVelocity
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (u : C(Square, M)) (z : Point) : W :=
  fderivWithin ℝ (i ∘ stripMap u) closedStrip z ds

/-- A bound on the actual first frame derivative and ambient C² decay
implies decay of the complete weighted native translation jet at the
same exponential rate. -/
theorem exists_cobordismFixedBoundary_longitudinal_decay_of_ambientJets
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (u : C(Square, M))
    (F : CobordismFixedBoundaryAmbientFrame i u)
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) closedStrip)
    {rate R C K : ℝ} (hK : 0 ≤ K)
    (hAmbient : ∀ z ∈ closedStrip, R ≤ |z.1| →
      ‖cobordismFixedBoundary_ambientVelocity i u z‖ ≤ C * Real.exp (-(rate * |z.1|)) ∧
      ‖fderivWithin ℝ (cobordismFixedBoundary_ambientVelocity i u) closedStrip z‖ ≤
        C * Real.exp (-(rate * |z.1|)))
    (hFrame : ∀ z ∈ closedStrip, R ≤ |z.1| →
      ‖fderivWithin ℝ (fun w : Point ↦ F.matrix (stripParameter w.1, chordParameter w.2))
        closedStrip z‖ ≤ K) :
    ∃ C' > (0 : ℝ), ∀ z ∈ closedStrip, R ≤ |z.1| →
      ‖(cobordismFixedBoundary_longitudinalField u F.frame z,
        fderivWithin ℝ (cobordismFixedBoundary_longitudinalField u F.frame) closedStrip z ds,
        fderivWithin ℝ (cobordismFixedBoundary_longitudinalField u F.frame) closedStrip z dt)‖ ≤
        C' * Real.exp (-(rate * |z.1|)) := by
  let ξ := cobordismFixedBoundary_longitudinalField u F.frame
  let V := cobordismFixedBoundary_ambientVelocity i u
  let Q (z : Point) : Square := (stripParameter z.1, chordParameter z.2)
  let A (z : Point) := F.matrix (Q z)
  have he : EqOn (fun z ↦ A z (ξ z)) V closedStrip := by
    intro z hz
    have hh := mfderiv_comp_mfderivWithin z (i.contMDiff.mdifferentiableAt (by simp))
      ((hu z hz).mdifferentiableWithinAt (by simp))
      ((fixedBoundaryTranslation_uniqueDiff z hz).uniqueMDiffWithinAt)
    rw [mfderivWithin_eq_fderivWithin] at hh
    change F.matrix (Q z) ((F.frame (Q z)).symm (mfderivWithin 𝓘(ℝ, Point) I (stripMap u) closedStrip z ds)) =
      fderivWithin ℝ (i ∘ stripMap u) closedStrip z ds
    rw [F.matrix_eq, ContinuousLinearEquiv.apply_symm_apply]
    exact (DFunLike.congr_fun hh ds).symm
  have hinj (q : Square) : Injective (F.matrix q) := by
    intro v w h
    rw [F.matrix_eq, F.matrix_eq] at h
    exact (F.frame q).injective (i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) _ h)
  obtain ⟨B, hB, hBnorm⟩ := exists_norm_bounds_of_compact_injective_family
    (isCompact_univ (X := Square)) F.matrix F.matrix.continuous.continuousOn (fun q _ ↦ hinj q)
  have hnorm (z : Point) (v : E) : ‖v‖ ≤ B * ‖A z v‖ :=
    (hBnorm (Q z) (mem_univ _) v).2
  have hξ := contDiffOn_cobordismFixedBoundary_longitudinalField i u F hu
  let c₀ := B * C
  let c₁ := B * (C + K * c₀)
  let C' := 1 + max (max c₀ c₁) 0
  have hCpos : 0 < C' := by dsimp only [C']; linarith [le_max_right (max c₀ c₁) (0 : ℝ)]
  refine ⟨C', hCpos, fun z hz hR ↦ ?_⟩
  let exp := Real.exp (-(rate * |z.1|))
  have hExp : 0 ≤ exp := Real.exp_nonneg _
  have hx : ‖ξ z‖ ≤ c₀ * exp := by
    calc
      _ ≤ B * ‖A z (ξ z)‖ := hnorm z (ξ z)
      _ = B * ‖V z‖ := congrArg (fun w : W ↦ B * ‖w‖) (he hz)
      _ ≤ B * (C * exp) := mul_le_mul_of_nonneg_left (hAmbient z hz hR).1 hB.le
      _ = _ := by dsimp only [c₀]; ring
  have hD (a : Point) : ‖fderivWithin ℝ ξ closedStrip z a‖ ≤ c₁ * exp * ‖a‖ := by
    have h := fderivWithin_clm_apply (fixedBoundaryTranslation_uniqueDiff z hz)
      ((F.matrix_smooth z hz).differentiableWithinAt (by simp))
      ((hξ z hz).differentiableWithinAt (by simp))
    rw [fderivWithin_congr' he hz] at h
    let Dξ := fderivWithin ℝ ξ closedStrip z
    let DA := fderivWithin ℝ A closedStrip z
    let DV := fderivWithin ℝ V closedStrip z
    have ha := DFunLike.congr_fun h a
    change DV a = A z (Dξ a) + DA a (ξ z) at ha
    have hSub : A z (Dξ a) = DV a - DA a (ξ z) := (eq_sub_iff_add_eq).2 ha.symm
    have hVA : ‖DV a‖ ≤ (C * exp) * ‖a‖ :=
      (DV.le_opNorm a).trans (mul_le_mul_of_nonneg_right (hAmbient z hz hR).2 (norm_nonneg _))
    have hAA : ‖DA a‖ ≤ K * ‖a‖ :=
      (DA.le_opNorm a).trans (mul_le_mul_of_nonneg_right (hFrame z hz hR) (norm_nonneg _))
    have hAX : ‖DA a (ξ z)‖ ≤ (K * ‖a‖) * (c₀ * exp) :=
      ((DA a).le_opNorm _).trans (mul_le_mul hAA hx (norm_nonneg _) (mul_nonneg hK (norm_nonneg _)))
    calc
      _ ≤ B * ‖A z (Dξ a)‖ := hnorm z (Dξ a)
      _ = B * ‖DV a - DA a (ξ z)‖ := by rw [hSub]
      _ ≤ B * (‖DV a‖ + ‖DA a (ξ z)‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hB.le
      _ ≤ B * ((C * exp) * ‖a‖ + (K * ‖a‖) * (c₀ * exp)) :=
        mul_le_mul_of_nonneg_left (add_le_add hVA hAX) hB.le
      _ = _ := by dsimp only [c₁]; ring
  have hs : ‖ds‖ = 1 := by norm_num [Prod.norm_def]
  have ht : ‖dt‖ = 1 := by norm_num [Prod.norm_def]
  have hC' : max c₀ c₁ ≤ C' := by dsimp only [C']; linarith [le_max_left (max c₀ c₁) (0 : ℝ)]
  have hC₀ : c₀ ≤ C' := (le_max_left _ _).trans hC'
  have hC₁ : c₁ ≤ C' := (le_max_right _ _).trans hC'
  change ‖(ξ z, fderivWithin ℝ ξ closedStrip z ds, fderivWithin ℝ ξ closedStrip z dt)‖ ≤ C' * exp
  exact norm_prod_le_iff.2 ⟨hx.trans (mul_le_mul_of_nonneg_right hC₀ hExp),
    norm_prod_le_iff.2
      ⟨(by simpa only [hs, mul_one] using hD ds : ‖fderivWithin ℝ ξ closedStrip z ds‖ ≤ c₁ * exp).trans
         (mul_le_mul_of_nonneg_right hC₁ hExp),
       (by simpa only [ht, mul_one] using hD dt : ‖fderivWithin ℝ ξ closedStrip z dt‖ ≤ c₁ * exp).trans
         (mul_le_mul_of_nonneg_right hC₁ hExp)⟩⟩

end JainFirst.Pairwise
