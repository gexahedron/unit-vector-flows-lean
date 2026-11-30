module

public import JainFirst.ChordCapRotation
public import JainFirst.DiscGaugedRiemannRoch
public import JainFirst.DiscRiemannRoch
public import JainFirst.CornerCapWeightedHalfDisc
import all JainFirst.ChordCapRotation
import all JainFirst.DiscGaugedRiemannRoch
import all JainFirst.DiscGaugeSmoothing
import all TauCeti.LinearAlgebra.TotallyReal.Maslov.Path
import all Mathlib.Topology.Path
import all Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A smooth local capped corner loop

An explicit smooth angle path goes from zero to one half-turn in each coordinate
and passes through the prescribed transverse corner at its midpoint. Its squared
phases are smooth functions of the circle coordinate, so its totally real
projections are C¹ on the circle, including the closing seam.

The Maslov index is the complex rank. In particular this construction supplies no
automatic evenness. The path need not be monotone in each angle. Identifying it
with a cap convention and assembling the transported polygon boundary remain
separate geometric comparisons.
-/

public noncomputable section

open Complex Module Real Set TauCeti
open MeasureTheory
open JainFirst.ChordCap
open scoped BigOperators ComplexConjugate unitInterval
open scoped ENNReal NNReal

namespace JainFirst.CornerCap

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι]

/-- A smooth real angle path with the specified midpoint and half-turn endpoints. -/
def smoothAnglePath (θ : ι → ℝ) : Path (0 : ι → ℝ) (fun _ ↦ π * ((1 : ℤ) : ℝ)) where
  toFun t i := π * t + (θ i - π / 2) * (1 - Real.cos (2 * π * t)) / 2
  continuous_toFun := continuous_pi fun _ ↦ by fun_prop
  source' := by ext; simp
  target' := by ext; simp [Real.cos_two_pi]

omit [Fintype ι] in
private theorem smoothAnglePath_apply (θ : ι → ℝ) (t : I) (i : ι) :
    smoothAnglePath θ t i = π * t + (θ i - π / 2) * (1 - Real.cos (2 * π * t)) / 2 := by
  rfl

/-- The local corner loop with an actual smooth circle projection at the closing seam. -/
def smoothCapLoop (θ : ι → ℝ) : TotallyRealLoop (ι → ℂ) :=
  rotationLoop (fun _ ↦ 1) (smoothAnglePath θ)

/-- The midpoint of the smooth local loop is the prescribed corner plane. -/
theorem smoothCapLoop_midpoint (θ : ι → ℝ) :
    smoothCapLoop θ ⟨1 / 2, by constructor <;> norm_num⟩ = rotationPlane θ := by
  change rotationPlane (smoothAnglePath θ ⟨1 / 2, by constructor <;> norm_num⟩) = _
  congr 1
  funext i
  simp only [smoothAnglePath_apply]
  rw [show (2 * π * (1 / 2) : ℝ) = π by ring, Real.cos_pi]
  ring

/-- The smoothed loop has its actual rank-valued Maslov index. -/
@[simp]
theorem maslovIndex_smoothCapLoop (θ : ι → ℝ) :
    (smoothCapLoop θ).maslovIndex = Fintype.card ι := by
  simpa only [smoothCapLoop, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
    maslovIndex_rotationLoop (fun _ : ι ↦ (1 : ℤ)) (smoothAnglePath θ)

private def cornerPhase (θ : ι → ℝ) (z : ℂ) (i : ι) : ℂ :=
  z * Complex.exp (((θ i - π / 2) * (1 - z.re) : ℝ) * Complex.I)

omit [Fintype ι] in
private theorem cornerPhase_expLoop (θ : ι → ℝ) (t : I) (i : ι) :
    cornerPhase θ (Circle.expLoop t : ℂ) i =
      Complex.exp (((2 * smoothAnglePath θ t i : ℝ) : ℂ) * Complex.I) := by
  simp only [cornerPhase, Circle.expLoop_apply, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, ← Complex.exp_add]
  congr 1
  simp only [smoothAnglePath_apply]
  push_cast
  ring

private def cornerProjection [DecidableEq ι] (θ : ι → ℝ) (z : ℂ) :
    (ι → ℂ) →L[ℝ] (ι → ℂ) :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ +
    ∑ i, cornerPhase θ z i • DiscSobolev.conjCoordinate i)

private theorem cornerProjection_apply [DecidableEq ι] (θ : ι → ℝ) (z : ℂ)
    (v : ι → ℂ) (i : ι) :
    cornerProjection θ z v i = (1 / 2 : ℝ) • (v i + cornerPhase θ z i * conj (v i)) := by
  simp only [cornerProjection, smul_apply, add_apply, ContinuousLinearMap.id_apply,
    Pi.smul_apply, Pi.add_apply, sum_apply, Finset.sum_apply, DiscSobolev.conjCoordinate,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

private theorem cornerProjection_contDiff [DecidableEq ι] (θ : ι → ℝ) :
    ContDiff ℝ 1 (cornerProjection θ) := by
  unfold cornerProjection
  apply (contDiff_const.add ?_).const_smul
  refine ContDiff.sum fun i _ ↦ ?_
  have hc : ContDiff ℝ 1 (fun z : ℂ ↦ cornerPhase θ z i) := by
    unfold cornerPhase
    have hr₀ : ContDiff ℝ 1 (fun z : ℂ ↦ z.re) := Complex.reCLM.contDiff
    have hr : ContDiff ℝ 1 (fun z : ℂ ↦ (θ i - π / 2) * (1 - z.re)) :=
      contDiff_const.mul (contDiff_const.sub hr₀)
    have he : ContDiff ℝ 1 (fun z : ℂ ↦ (((θ i - π / 2) * (1 - z.re) : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hr
    exact contDiff_id.mul ((Complex.contDiff_exp (𝕜 := ℝ)).comp
      (he.mul contDiff_const))
  exact hc.smul contDiff_const

/-- The circle family of the smooth corner loop has C¹ totally real projections.
In particular the closing seam is included, rather than removed from the statement. -/
theorem smoothCapLoop_isC1 (θ : ι → ℝ) :
    DiscSobolev.IsC1TotallyRealBoundary (DiscSobolev.circlePlanes (smoothCapLoop θ)) := by
  classical
  refine ⟨cornerProjection θ, (cornerProjection_contDiff θ).contDiffOn, fun w ↦ ?_⟩
  obtain ⟨t, ht⟩ := unitToCircle_surjective w
  have ht' : Circle.expLoop t = w := (DiscSobolev.expLoop_eq_unitToCircle t).trans ht
  let L := DiscSobolev.circlePlanes (smoothCapLoop θ) w
  let J := (LinearMap.lsmul ℂ (ι → ℂ) Complex.I).restrictScalars ℝ
  have hLe : L = rotationPlane (smoothAnglePath θ t) := by
    change DiscSobolev.circlePlanes (smoothCapLoop θ) w = _
    rw [← ht', DiscSobolev.circlePlanes_expLoop]
    rfl
  have hL : IsMaximalTotallyReal J L := by
    rw [hLe]
    exact rotationPlane_maximal _
  refine ⟨hL, ?_⟩
  have hphase (v : ι → ℂ) (hv : v ∈ L) (i : ι) :
      cornerPhase θ w i * conj (v i) = v i := by
    rw [hLe] at hv
    obtain ⟨r, hr⟩ := mem_rotationPlane.1 hv
    rw [← hr i, map_mul, Complex.conj_ofReal, ← mul_assoc]
    have he : cornerPhase θ w i *
        conj (Complex.exp ((smoothAnglePath θ t i : ℂ) * Complex.I)) =
          Complex.exp ((smoothAnglePath θ t i : ℂ) * Complex.I) := by
      rw [← ht', cornerPhase_expLoop, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [he]
  have hfix (v : ι → ℂ) (hv : v ∈ L) : cornerProjection θ w v = v := by
    funext i
    rw [cornerProjection_apply, hphase v hv]
    module
  have hzero (v : ι → ℂ) (hv : v ∈ L) : cornerProjection θ w (J v) = 0 := by
    funext i
    rw [cornerProjection_apply]
    change (1 / 2 : ℝ) • (Complex.I * v i +
      cornerPhase θ w i * conj (Complex.I * v i)) = 0
    rw [map_mul, Complex.conj_I, mul_left_comm (cornerPhase θ w i),
      hphase v hv, neg_mul, add_neg_cancel, smul_zero]
  apply LinearMap.ext
  intro v
  obtain ⟨⟨a, b⟩, hab, -⟩ := hL.existsUnique_add v
  obtain ⟨u, hu, he⟩ := Submodule.mem_map.1 b.2
  rw [← hab, map_add, map_add, Submodule.projection_apply_of_mem_left hL.isCompl a.2,
    Submodule.projection_apply_of_mem_right hL.isCompl b.2, add_zero, ← he]
  change cornerProjection θ w a + cornerProjection θ w (J u) = a.1
  rw [hfix _ a.2, hzero _ hu, add_zero]

/-- The weighted half-disc cap with the two diagonal transverse corner planes and
the first half of the smooth capped loop as its round boundary condition. -/
abbrev diagonalHalfDiscCap (δ : ℝ) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))] (θ : ι → ℝ) :=
  weightedHalfDisc (capWeightExponent δ p) (p : ℝ≥0∞) (realPlane ι) (rotationPlane θ)
    (DiscSobolev.circlePlanes (smoothCapLoop θ))

/-- The actual bounded weighted Cauchy--Riemann operator on the diagonal half-disc cap. -/
def diagonalHalfDiscDbar (δ : ℝ) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))] (θ : ι → ℝ) :
    diagonalHalfDiscCap δ p θ →L[ℝ] Lp (ι → ℂ) (p : ℝ≥0∞) halfDiscMeasure :=
  weightedHalfDiscDbar (capWeightExponent δ p) (p : ℝ≥0∞) (realPlane ι) (rotationPlane θ)
    (DiscSobolev.circlePlanes (smoothCapLoop θ))
    ((Complex.I • ContinuousLinearMap.id ℂ (ι → ℂ)).restrictScalars ℝ)

/-- The concrete closed-disc operator of the smooth corner loop is Fredholm of index `2n`.
No weighted half-disc operator is identified with it merely by this index calculation. -/
theorem smoothCapDisc_isFredholm_index {n : ℕ} {p : ℝ≥0}
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p) (θ : Fin n → ℝ) :
    (DiscSobolev.boundaryDbarL hp id (DiscSobolev.circlePlanes (smoothCapLoop θ))).IsFredholm ∧
      (DiscSobolev.boundaryDbarL hp id
        (DiscSobolev.circlePlanes (smoothCapLoop θ))).index = 2 * (n : ℤ) := by
  obtain ⟨hfred, hi⟩ := DiscSobolev.boundaryDbarL_isFredholm_index_maslov
    hp (smoothCapLoop θ) (smoothCapLoop_isC1 θ)
  refine ⟨hfred, ?_⟩
  simpa only [maslovIndex_smoothCapLoop, Fintype.card_fin, two_mul] using hi

end JainFirst.CornerCap
