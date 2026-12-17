module

public import JainFirst.LagrangianBoundaryEnergy
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.RCLike.OperatorNorm
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Uniform energy estimates for adapted coordinate families

A compact parameter set and a compact image window give a common taming constant and
common bounds for the first two derivatives of the coordinate field. These constants
give one small-area threshold in the half-disc mean-value inequality.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff InnerProductSpace Topology

namespace JainFirst

variable {P V : Type*} [TopologicalSpace P]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The half-disc mean-value estimate is uniform over a compact family in adapted coordinates.
The forms are read as continuous bilinear maps on the model space. Only the spatial derivatives
of the almost complex structure enter the bounds. -/
theorem exists_uniform_boundary_meanValue_of_compact_family
    {C : Set P} {K : Set V} {W : P → Set V} {L : Submodule ℝ V}
    (hC : IsCompact C) (hK : IsCompact K)
    (hW : ∀ p ∈ C, IsOpen (W p)) (hKW : ∀ p ∈ C, K ⊆ W p)
    {A : P → V → V →L[ℝ] V} {σ : P × V → V →L[ℝ] V →L[ℝ] ℝ}
    (hA : ∀ p ∈ C, ContDiffOn ℝ 2 (A p) (W p))
    (hA₀ : ContinuousOn (uncurry A) (C ×ˢ K))
    (hA₁ : ContinuousOn (fun q : P × V ↦ fderiv ℝ (A q.1) q.2) (C ×ˢ K))
    (hA₂ : ContinuousOn (fun q : P × V ↦ iteratedFDeriv ℝ 2 (A q.1) q.2) (C ×ˢ K))
    (hσ : ContinuousOn σ (C ×ˢ K))
    (hpos : ∀ q ∈ C ×ˢ K, ∀ v ≠ 0, 0 < σ q v (uncurry A q v))
    (hJsq : ∀ p ∈ C, ∀ x ∈ K, ∀ v, A p x (A p x v) = -v)
    (hJL : ∀ p ∈ C, ∀ x ∈ (L : Set V) ∩ W p, ∀ v ∈ L, ∀ w ∈ L, ⟪v, A p x w⟫_ℝ = 0) :
    ∃ δ > 0, ∃ B > 0, ∀ ⦃p : P⦄ ⦃u : ℂ → V⦄ ⦃x z : ℂ⦄ ⦃r R ρ : ℝ⦄,
      p ∈ C → x.im = 0 → 0 ≤ z.im → 0 < ρ → r < R → ball z ρ ⊆ ball x r →
      ContDiffOn ℝ 3 u (boundaryHalfPlane ∩ ball x R) →
      (∀ y ∈ boundaryHalfPlane ∩ ball x r,
        fderivWithin ℝ u boundaryHalfPlane y Complex.I =
          A p (u y) (fderivWithin ℝ u boundaryHalfPlane y (1 : ℂ))) →
      (∀ y ∈ ball x r, y.im = 0 → u y ∈ L) →
      MapsTo u (boundaryHalfPlane ∩ ball x r) K →
      let D := fderivWithin ℝ u boundaryHalfPlane
      let e y := σ (p, u y) (D y 1) (A p (u y) (D y 1))
      let S := boundaryHalfPlane ∩ ball x r
      IntegrableOn e S → (∫ y in S, e y) < δ →
        Real.pi * ρ ^ 2 * ‖D z‖ ^ 2 ≤ B * ∫ y in S, e y := by
  have hCK := hC.prod hK
  obtain ⟨c, hc, hcoerce⟩ := hCK.exists_pos_forall_mul_norm_sq_le
    (b := fun q ↦ ((ContinuousLinearMap.compL ℝ V V ℝ).flip (uncurry A q)).comp (σ q))
    (((ContinuousLinearMap.compL ℝ V V ℝ).flip.continuous.comp_continuousOn hA₀).clm_comp hσ)
    (fun q hq v hv ↦ hpos q hq v hv)
  obtain ⟨b₀, hb₀⟩ := hCK.exists_bound_of_continuousOn hA₀
  obtain ⟨b₁, hb₁⟩ := hCK.exists_bound_of_continuousOn
    (f := fun q : P × V ↦ fderiv ℝ (A q.1) q.2) hA₁
  obtain ⟨b₂, hb₂⟩ := hCK.exists_bound_of_continuousOn
    (f := fun q : P × V ↦ iteratedFDeriv ℝ 2 (A q.1) q.2) hA₂
  let b := 1 + |b₀| + |b₁| + |b₂|
  have hb : 0 < b := by dsimp [b]; positivity
  have h₀ p hp x hx : ‖A p x‖ ≤ b := (hb₀ (p, x) ⟨hp, hx⟩).trans (by
    dsimp [b]; linarith [le_abs_self b₀, abs_nonneg b₁, abs_nonneg b₂])
  have h₁ p hp x hx : ‖fderiv ℝ (A p) x‖ ≤ b := (hb₁ (p, x) ⟨hp, hx⟩).trans (by
    dsimp [b]; linarith [abs_nonneg b₀, le_abs_self b₁, abs_nonneg b₂])
  have h₂ p hp x hx : ‖iteratedFDeriv ℝ 2 (A p) x‖ ≤ b :=
    (hb₂ (p, x) ⟨hp, hx⟩).trans (by
      dsimp [b]; linarith [abs_nonneg b₀, abs_nonneg b₁, le_abs_self b₂])
  let a := 4 * b * b + 2 * b ^ 2 + 8 * b ^ 2 * b ^ 2
  let d := Real.pi / (16 * (a + 1))
  have hd : 0 < d := by dsimp [d, a]; positivity
  refine ⟨c * d, mul_pos hc hd, (1 + b) ^ 2 * (16 / c), by positivity, ?_⟩
  intro p u x z r R ρ hp hx hz hρ hrR hballs hu hCR huL huK D e S hint hE
  have huniq : UniqueDiffOn ℝ (boundaryHalfPlane ∩ ball x R) :=
    (uniqueDiffOn_setOfPred_le_im 0).inter isOpen_ball
  have hclosed : boundaryHalfPlane ∩ closedBall x r ⊆ boundaryHalfPlane ∩ ball x R :=
    inter_subset_inter_right _ (closedBall_subset_ball hrR)
  have hsub : S ⊆ boundaryHalfPlane ∩ ball x R :=
    (inter_subset_inter_right _ ball_subset_closedBall).trans hclosed
  have hDc : ContinuousOn D (boundaryHalfPlane ∩ closedBall x r) :=
    ((hu.continuousOn_fderivWithin huniq (by norm_num)).mono hclosed).congr
      (fun y hy ↦ (fderivWithin_inter (isOpen_ball.mem_nhds (hclosed hy).2)).symm)
  have hD₁ := hDc.clm_apply (continuousOn_const (c := (1 : ℂ)))
  have hKc : IsCompact (boundaryHalfPlane ∩ closedBall x r) :=
    (isCompact_closedBall x r).of_isClosed_subset
      ((isClosed_le continuous_const Complex.continuous_im).inter isClosed_closedBall)
      inter_subset_right
  let Q := ∫ y in S, ‖D y 1‖ ^ 2
  have hQi : IntegrableOn (fun y ↦ ‖D y 1‖ ^ 2) S :=
    (hD₁.norm.pow 2).integrableOn_compact hKc |>.mono_set
      (inter_subset_inter_right _ ball_subset_closedBall)
  have hS : MeasurableSet S :=
    (isClosed_le continuous_const Complex.continuous_im).measurableSet.inter measurableSet_ball
  have hQ : c * Q ≤ ∫ y in S, e y := by
    rw [show Q = _ from rfl, ← integral_const_mul]
    exact setIntegral_mono_on (hQi.const_mul c) hint hS
      (fun y hy ↦ hcoerce (p, u y) ⟨hp, huK hy⟩ (D y 1))
  have hs : Q < d := lt_of_mul_lt_mul_left (hQ.trans_lt hE) hc.le
  have hn : 0 ≤ Q := setIntegral_nonneg hS fun _ _ ↦ sq_nonneg _
  have hsm : 16 * a * Q < Real.pi := by
    have h : 0 < 16 * (a + 1) := by dsimp [a]; positivity
    have hs' := (lt_div_iff₀ h).mp hs
    linarith
  have hl (y : ℂ) (hy : y ∈ ball x r) (hy₀ : y.im = 0) :
      ∀ᶠ w in 𝓝[(L : Set V)] (u y), ∀ v ∈ L, ∀ w' ∈ L, ⟪v, A p w w'⟫_ℝ = 0 := by
    have hyK := huK ⟨hy₀.ge, hy⟩
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds ((hW p hp).mem_nhds (hKW p hp hyK))] with w hw hw'
    exact hJL p hp w ⟨hw, hw'⟩
  have hm := pi_mul_sq_mul_norm_fderivWithin_one_sq_le_sixteen_mul_setIntegral_inter_ball
    hx hz hρ.le hballs L.isClosed_of_finiteDimensional (hu.mono hsub) hD₁ hCR huL hl
    (fun y hy ↦ (hA p hp).contDiffAt ((hW p hp).mem_nhds (hKW p hp (huK hy))))
    (fun y hy ↦ hJsq p hp _ (huK hy))
    (fun y hy ↦ h₀ p hp _ (huK hy)) (fun y hy ↦ h₁ p hp _ (huK hy))
    (fun y hy ↦ h₂ p hp _ (huK hy)) hsm
  have hzS : z ∈ S := ⟨hz, hballs (mem_ball_self hρ)⟩
  have hop := (D z).norm_le_of_apply_I_eq (hCR z hzS) (h₀ p hp _ (huK hzS)) le_rfl
  have hQ' : 16 * Q ≤ (16 / c) * ∫ y in S, e y := by
    calc
      _ = (16 / c) * (c * Q) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hQ (by positivity)
  calc
    _ ≤ Real.pi * ρ ^ 2 * ((1 + b) * ‖D z 1‖) ^ 2 := by gcongr
    _ = (1 + b) ^ 2 * (Real.pi * ρ ^ 2 * ‖D z 1‖ ^ 2) := by ring
    _ ≤ (1 + b) ^ 2 * (16 * Q) := mul_le_mul_of_nonneg_left hm (sq_nonneg _)
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hQ' (sq_nonneg _)

end JainFirst
