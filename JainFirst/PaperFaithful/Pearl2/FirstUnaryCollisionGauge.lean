module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
public import JainFirst.NativeInterface.V2.DegeneratingBoundaryAffine
import all JainFirst.NativeInterface.V2.DegeneratingBoundaryAffine
import all JainFirst.StableExtraction3Automorphisms
import all JainFirst.PaperFaithful.Pearl2.RegularityMarked

/-!
# Physical gauges for coinciding unary marks

The ghost scale is realized by genuine automorphisms of the original
closed disc. Their finite-coordinate representatives are involutions.
The two ordered approaches keep both ghost markings exact.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open JainFirst.Floer
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision

open FirstUnaryMorseBoundary FirstUnaryCarrier

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

@[expose] def collisionRadius (n : ℕ) : ℝ := 1 - ((n : ℝ) + 1)⁻¹

private theorem radius_lt (n : ℕ) : collisionRadius n < 1 :=
  sub_lt_self 1 (by positivity)

private theorem radius_nonneg (n : ℕ) : 0 ≤ collisionRadius n := by
  unfold collisionRadius
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact sub_nonneg.mpr ((inv_le_one₀ (by positivity)).2 (by linarith))

private theorem radius_norm (n : ℕ) : ‖(collisionRadius n : ℂ)‖ < 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (radius_nonneg n)]
  exact radius_lt n

private theorem radius_tendsto : Tendsto collisionRadius atTop (𝓝 1) := by
  have hs : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [Filter.tendsto_atTop.1 tendsto_natCast_atTop_atTop b] with n hn
    change b ≤ (n : ℝ) at hn
    change b ≤ (n : ℝ) + 1
    linarith
  have hi : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hs
  unfold collisionRadius
  simpa only [sub_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)).sub hi

/-- The actual rescaling from a ghost chart into the original disc. -/
def collisionGauge (n : ℕ) : DiscAutomorphism :=
  (StableExtraction.moebiusDisc (collisionRadius n) (radius_norm n)).trans
    (StableExtraction.rotationDisc (-1) (by simp))

@[expose] def collisionGaugeFormula (p : ℝ × ℂ) : ℂ :=
  ((p.1 : ℂ) - p.2) / (1 - (p.1 : ℂ) * p.2)

theorem collisionGauge_apply (n : ℕ) (z : ℂ) :
    (collisionGauge n).toFun z = collisionGaugeFormula (collisionRadius n, z) := by
  unfold collisionGauge collisionGaugeFormula
  simp [DiscAutomorphism.trans, StableExtraction.moebiusDisc, StableExtraction.rotationDisc,
    blaschkeFactor_of_norm_lt_one (radius_norm n), ← neg_div, neg_sub]

theorem collisionGauge_inv (n : ℕ) (z : ℂ) :
    (collisionGauge n).invFun z = (collisionGauge n).toFun z := by
  rw [collisionGauge_apply]
  have hnorm : ‖-(collisionRadius n : ℂ)‖ < 1 := by simpa only [norm_neg] using radius_norm n
  unfold collisionGauge collisionGaugeFormula
  simp [DiscAutomorphism.trans, StableExtraction.moebiusDisc, StableExtraction.rotationDisc,
    blaschkeFactor_of_norm_lt_one hnorm, sub_eq_add_neg, add_comm]

private theorem radius_ne_eq (n : ℕ) : (collisionRadius n : ℂ) ≠ 1 := by
  exact_mod_cast (radius_lt n).ne

private theorem radius_ne_neg_one (n : ℕ) : (collisionRadius n : ℂ) ≠ -1 := by
  exact_mod_cast (show collisionRadius n ≠ -1 from ne_of_gt ((by norm_num : (-1 : ℝ) < 0).trans_le
    (radius_nonneg n)))

@[simp] theorem collisionGauge_neg_one (n : ℕ) :
    (collisionGauge n).toFun (-1) = 1 := by
  rw [collisionGauge_apply]
  change ((collisionRadius n : ℂ) - (-1)) / (1 - (collisionRadius n : ℂ) * (-1)) = 1
  have hD : (1 : ℂ) + (collisionRadius n : ℂ) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
    linarith [radius_nonneg n]
  simpa only [sub_neg_eq_add, mul_neg_one, add_comm] using div_self hD

@[simp] theorem collisionGauge_one (n : ℕ) :
    (collisionGauge n).toFun 1 = -1 := by
  rw [collisionGauge_apply]
  change ((collisionRadius n : ℂ) - 1) / (1 - (collisionRadius n : ℂ) * 1) = -1
  simp only [mul_one]
  rw [← neg_sub, neg_div, div_self]
  exact sub_ne_zero.mpr (radius_ne_eq n).symm

private theorem formula_at_one {z : ℂ} (hz : z ≠ 1) : collisionGaugeFormula (1, z) = 1 := by
  simpa only [collisionGaugeFormula, ofReal_one, one_mul] using div_self (sub_ne_zero.mpr hz.symm)

private theorem continuousAt_formula_one {z : ℂ} (hz : z ≠ 1) : ContinuousAt collisionGaugeFormula (1, z) := by
  have hn : (1 : ℂ) - (1 : ℝ) * z ≠ 0 := by simpa using sub_ne_zero.mpr hz.symm
  unfold collisionGaugeFormula
  fun_prop

/-- The actual ghost maps converge to the attachment point off the nodal flag,
uniformly on compact affine subsets. The same holds for their inverse. -/
theorem collisionGauge_tendstoUniformlyOn (K : Set ℂ) (hK : IsCompact K) (h : ∀ z ∈ K, z ≠ 1) :
    TendstoUniformlyOn (fun n ↦ (collisionGauge n).toFun) (fun _ ↦ (1 : ℂ)) atTop K ∧
    TendstoUniformlyOn (fun n ↦ (collisionGauge n).invFun) (fun _ ↦ (1 : ℂ)) atTop K := by
  have hforward :=
    JainFirst.NativeInterface.V2.BoundaryAffine.tendstoUniformlyOn_of_joint radius_tendsto hK
      (F := collisionGaugeFormula) (fun z hz ↦ continuousAt_formula_one (h z hz)) (fun z hz ↦ formula_at_one (h z hz))
  have h' : TendstoUniformlyOn (fun n ↦ (collisionGauge n).toFun) (fun _ ↦ (1 : ℂ)) atTop K :=
    hforward.congr (Eventually.of_forall fun n z _ ↦ (collisionGauge_apply n z).symm)
  exact ⟨h', h'.congr (Eventually.of_forall fun n z _ ↦ (collisionGauge_inv n z).symm)⟩

/-- The ghost input mark is distinct from each of its output and nodal flags. -/
@[expose] def ghostInputPosition (upper : Bool) : discBoundary :=
  ⟨if upper then -I else I, by cases upper <;> simp [discBoundary]⟩

private theorem ghostInput_ne_endpoint (upper : Bool) :
    (ghostInputPosition upper : ℂ) ≠ (1 : ℂ) ∧ (ghostInputPosition upper : ℂ) ≠ -1 := by
  constructor <;> intro h <;> have hr := congrArg Complex.re h <;> cases upper <;>
    norm_num [ghostInputPosition] at hr

/-- Two actual families whose external marks coalesce in the original source chart. -/
def collisionPhase (upper : Bool) (n : ℕ) : MinimumPhase := by
  let g := collisionGauge n
  let z := ghostInputPosition upper
  let w : Circle := ⟨g.toFun z, g.boundary z.property⟩
  have hz : (z : ℂ) ∈ closedDisc := sphere_subset_closedBall z.property
  have hinj : InjOn g.toFun closedDisc := g.inverse.1.injOn
  refine ⟨w, ?_, ?_⟩
  · intro h
    have hv : g.toFun z = g.toFun (-1) := by
      rw [collisionGauge_neg_one]
      exact congrArg Subtype.val h
    exact (ghostInput_ne_endpoint upper).2 (hinj hz (by simp) hv)
  · intro h
    have hv : g.toFun z = g.toFun 1 := by
      rw [collisionGauge_one]
      exact congrArg Subtype.val h
    exact (ghostInput_ne_endpoint upper).1 (hinj hz (by simp) hv)

theorem collisionPhase_val (upper : Bool) (n : ℕ) :
    ((collisionPhase upper n).val : ℂ) = (collisionGauge n).toFun (ghostInputPosition upper) := by
  unfold collisionPhase
  rfl

theorem collisionPhase_tendsto (upper : Bool) :
    Tendsto (fun n ↦ (collisionPhase upper n).val) atTop (𝓝 (1 : Circle)) := by
  apply Topology.IsInducing.subtypeVal.tendsto_nhds_iff.2
  change Tendsto (fun n ↦ ((collisionPhase upper n).val : ℂ)) atTop (𝓝 (1 : ℂ))
  simp only [collisionPhase_val, collisionGauge_apply]
  have hz := (ghostInput_ne_endpoint upper).1
  have h := (continuousAt_formula_one hz).tendsto.comp
    (radius_tendsto.prodMk_nhds (show Tendsto (fun _ : ℕ ↦ (ghostInputPosition upper : ℂ))
      atTop (𝓝 (ghostInputPosition upper : ℂ)) from tendsto_const_nhds))
  simpa only [comp_def, formula_at_one hz] using h

/-- Both external marks are pulled back to their exact distinct positions in the ghost chart. -/
theorem collisionPhase_pullback_marks (upper : Bool) (n : ℕ) :
    (collisionGauge n).invFun 1 = -1 ∧
    (collisionGauge n).invFun ((collisionPhase upper n).val : ℂ) = ghostInputPosition upper := by
  refine ⟨?_, ?_⟩
  · rw [collisionGauge_inv, collisionGauge_one]
  · rw [collisionPhase_val]
    exact (collisionGauge n).inverse.1 (sphere_subset_closedBall (ghostInputPosition upper).property)

end JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
