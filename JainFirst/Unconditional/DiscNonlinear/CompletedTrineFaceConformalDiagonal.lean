module

public import JainFirst.Pairwise.ScalarGaugeCompletion
public import JainFirst.NativeInterface.V2.StripSpaces

/-!
# Exact diagonal change of fixed-scale strip jet and target coordinates

Under the isometric density encoding, a source value slot is multiplied by
a^{-1/2}, each of the two literal derivative slots by a^{1/2}, and a
target residual by a^{1/2}. The separate slots are changed without first
altering the physical section or representing smooth map.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory
open scoped ENNReal

namespace JainFirst.Unconditional.DiscNonlinear.TrineFace

open JainFirst.Simplification13 JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "ν" => ((volume : Measure Point).restrict JainFirst.Floer.openStrip)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Diagonal rescaling of the true unweighted value and two derivative slots. -/
def faceJetDiagonal (k : ℝ) : E × E × E →L[ℝ] E × E × E :=
  k⁻¹ • (ContinuousLinearMap.fst ℝ E (E × E)).prod (0 : E × E × E →L[ℝ] E × E) +
    k • (0 : E × E × E →L[ℝ] E).prod (ContinuousLinearMap.snd ℝ E (E × E))

@[simp] theorem faceJetDiagonal_apply (k : ℝ) (v : E × E × E) :
    faceJetDiagonal k v = (k⁻¹ • v.1, k • v.2.1, k • v.2.2) := by
  rcases v with ⟨x, y, z⟩
  simp [faceJetDiagonal, Prod.smul_mk]

theorem faceJetDiagonal_inverse {k : ℝ} (hk : k ≠ 0) (v : E × E × E) :
    faceJetDiagonal k⁻¹ (faceJetDiagonal k v) = v := by
  simp [smul_smul, hk]

theorem faceJetDiagonal_norm_le (k : ℝ) :
    ‖(faceJetDiagonal k : E × E × E →L[ℝ] E × E × E)‖ ≤ max |k| |k⁻¹| := by
  refine ContinuousLinearMap.opNorm_le_bound _ ((abs_nonneg k).trans (le_max_left _ _)) fun v ↦ ?_
  simp only [faceJetDiagonal_apply, Prod.norm_def, norm_smul, Real.norm_eq_abs]
  exact max_le
    (mul_le_mul (le_max_right _ _) (le_max_left _ _) (norm_nonneg _) ((abs_nonneg k).trans (le_max_left _ _)))
    (max_le
      (mul_le_mul (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)
        ((abs_nonneg k).trans (le_max_left _ _)))
      (mul_le_mul (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)
        ((abs_nonneg k).trans (le_max_left _ _))))

theorem faceJetDiagonal_continuous {k : Point → ℝ} (hk : Continuous k)
    (h₀ : ∀ z, k z ≠ 0) :
    Continuous (fun z ↦ faceJetDiagonal (k z) : Point → E × E × E →L[ℝ] E × E × E) :=
  (((hk.inv₀ h₀).smul continuous_const).add (hk.smul continuous_const))

theorem faceJetDiagonal_memLp {k : Point → ℝ} (hk : Continuous k)
    {m M : ℝ} (hm : 0 < m) (hlo : ∀ z, m ≤ k z) (hhi : ∀ z, k z ≤ M) :
    MemLp (fun z ↦ faceJetDiagonal (k z) : Point → E × E × E →L[ℝ] E × E × E) ∞ ν := by
  have hp (z : Point) : 0 < k z := hm.trans_le (hlo z)
  refine memLp_top_of_bound (faceJetDiagonal_continuous hk (fun z ↦ (hp z).ne')).aestronglyMeasurable
    (max M m⁻¹) (Eventually.of_forall fun z ↦ (faceJetDiagonal_norm_le (k z)).trans ?_)
  rw [abs_of_pos (hp z), abs_of_pos (inv_pos.mpr (hp z))]
  exact max_le_max (hhi z) ((inv_le_inv₀ (hp z) hm).2 (hlo z))

/-- Actual bounded linear change on the full completed L⁴ jet carrier.
There is no uniform inverse estimate as the lower bound is allowed to vanish. -/
def faceJetLpEquiv {k : Point → ℝ} (hk : Continuous k)
    {m M : ℝ} (hm : 0 < m) (hlo : ∀ z, m ≤ k z) (hhi : ∀ z, k z ≤ M) :
    StripLp (E := E × E × E) 4 ≃L[ℝ] StripLp (E := E × E × E) 4 :=
  let hp (z : Point) := hm.trans_le (hlo z)
  let hM : 0 < M := (hp (0, 0)).trans_le (hhi (0, 0))
  fieldMultiplyEquiv (faceJetDiagonal_memLp hk hm hlo hhi)
    (faceJetDiagonal_memLp (hk.inv₀ fun z ↦ (hp z).ne') (inv_pos.mpr hM)
      (fun z ↦ (inv_le_inv₀ hM (hp z)).2 (hhi z))
      (fun z ↦ (inv_le_inv₀ (hp z) hm).2 (hlo z)))
    (fun z v ↦ faceJetDiagonal_inverse (hp z).ne' v)
    (fun z v ↦ by
      rw [Pi.inv_apply]
      simpa only [inv_inv] using faceJetDiagonal_inverse (inv_ne_zero (hp z).ne') v)

theorem faceJetLpEquiv_ae {k : Point → ℝ} (hk : Continuous k)
    {m M : ℝ} (hm : 0 < m) (hlo : ∀ z, m ≤ k z) (hhi : ∀ z, k z ≤ M)
    (u : StripLp (E := E × E × E) 4) :
    faceJetLpEquiv hk hm hlo hhi u =ᵐ[ν] fun z ↦ faceJetDiagonal (k z) (u z) := by
  unfold faceJetLpEquiv
  exact fieldMultiply_ae _ u

theorem faceJetLpEquiv_symm_ae {k : Point → ℝ} (hk : Continuous k)
    {m M : ℝ} (hm : 0 < m) (hlo : ∀ z, m ≤ k z) (hhi : ∀ z, k z ≤ M)
    (u : StripLp (E := E × E × E) 4) :
    (faceJetLpEquiv hk hm hlo hhi).symm u =ᵐ[ν] fun z ↦ faceJetDiagonal (k z)⁻¹ (u z) := by
  unfold faceJetLpEquiv
  exact fieldMultiply_ae _ u

end JainFirst.Unconditional.DiscNonlinear.TrineFace
