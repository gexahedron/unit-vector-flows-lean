module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentConfinement
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentSmallGradient
import all TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Neck

/-! Small actual area on a slightly wider annulus controls each shell
without requiring the whole annulus to lie inside one chart. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Real Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000

/-- The modulus of this shell is bounded by two. A radius-scaled bound of
`ξ` controls its entire image with one constant, including its circles. -/
theorem interior_neck_shell_dist_le_of_scaled_gradient
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : ℂ → V} {z₀ : ℂ} {a b ξ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2*a) (hξ : 0 ≤ ξ)
    (hDiff : ∀ z ∈ interiorNeckAnnulus z₀ a b, DifferentiableAt ℝ f z)
    (hBound : ∀ z ∈ interiorNeckAnnulus z₀ a b, ‖z-z₀‖ * ‖fderiv ℝ f z‖ ≤ ξ)
    {x y : ℂ} (hx : x ∈ interiorNeckAnnulus z₀ a b) (hy : y ∈ interiorNeckAnnulus z₀ a b) :
    dist (f x) (f y) ≤ (4 * (2 * Real.pi + 1)) * ξ := by
  have hb' : 0 < b := ha.trans_le hab
  have h₁ : 2 * (a / 2) ≤ a := by linarith
  have h₂ : 3 * b ≤ 2 * (3 * b / 2) := by linarith
  have hD (z : ℂ) (hza : 2 * (a / 2) ≤ ‖z-z₀‖) (hzb : 3*‖z-z₀‖ ≤ 2*(3*b/2)) :
      z ∈ interiorNeckAnnulus z₀ a b := ⟨by linarith,by linarith⟩
  have h := TauCeti.SymplecticForm.norm_sub_le_of_forall_norm_fderiv_le
    (a := a / 2) (b := 3*b/2) (Kc := 2*ξ) (γ := (1 : ℝ))
    (by positivity) one_pos (half_pos ha) (by positivity) h₁ h₂
    (fun z hza hzb ↦ hDiff z (hD z hza hzb)) (fun z hza hzb ↦ by
      have hz : 0 < ‖z-z₀‖ := ha.trans_le (hD z hza hzb).1
      apply (le_div_iff₀ hz).2
      rw [mul_comm]
      refine (hBound z (hD z hza hzb)).trans ?_
      have hle : 1 / 2 ≤ (2 * (a/2)) / ‖z-z₀‖ := by
        apply (le_div_iff₀ hz).2
        linarith [(hD z hza hzb).2]
      have h0 : 0 ≤ ‖z-z₀‖ * (3/(2*(3*b/2))) := by positivity
      simp only [Real.rpow_one]
      nlinarith [mul_nonneg hξ (sub_nonneg.mpr hle),mul_nonneg hξ h0]) hx hy
  rw [dist_eq_norm]
  refine h.trans_eq ?_
  rw [Real.rpow_one, Real.rpow_one,show 2*(a/2)/a = 1 by field_simp [ha.ne'],
    show b*(3/(2*(3*b/2))) = 1 by field_simp [hb'.ne']]
  ring

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "IC" => 𝓘(ℝ, ℂ)

/-- Genuine compact-confined area below a single threshold on the padded
annulus controls every fixed-modulus shell of the inner annulus. The
padded edges account for the balls used by the local derivative estimate. -/
theorem exists_interior_neck_shell_oscillation
    (hJ : form.Tames J) {e : M → W} (he : IsEmbedding e)
    (heS : ContMDiff I 𝓘(ℝ,W) ∞ e) {K : Set M} (hK : IsCompact K)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ {u : ℂ → M} {Ω : Set ℂ}, IsOpen Ω → ContMDiffOn IC I 3 u Ω →
      (∀ w ∈ Ω, mfderiv IC I u w Complex.I = J (u w) (mfderiv IC I u w (1 : ℂ))) →
      MapsTo u Ω K → ∀ {z₀ : ℂ} {a b : ℝ}, 0 < a → a ≤ b →
      interiorNeckAnnulus z₀ (a / 2) (2*b) ⊆ Ω →
      (∫ w in interiorNeckAnnulus z₀ (a/2) (2*b), boundaryAreaDensity form u univ w) < δ →
      ∀ r ∈ Icc a b, ∀ x ∈ interiorNeckAnnulus z₀ a b, r/2 ≤ ‖x-z₀‖ → ‖x-z₀‖ ≤ r →
        ∀ y ∈ interiorNeckAnnulus z₀ a b, r/2 ≤ ‖y-z₀‖ → ‖y-z₀‖ ≤ r →
        dist (e (u x)) (e (u y)) ≤ η := by
  let C := 4 * (2 * Real.pi + 1)
  let ξ := η / C
  have hC : 0 < C := by dsimp [C]; positivity
  have hξ : 0 < ξ := div_pos hη hC
  obtain ⟨δ,hδ,hGrad⟩ := exists_interior_small_scaled_gradient hJ he heS hK
    (η := ξ/4) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro u Ω hΩ hu hCR huK z₀ a b ha hab hWide hMass r hr x hx hxLo hxHi y hy hyLo hyHi
  let S := interiorNeckAnnulus z₀ a b
  let T := interiorNeckAnnulus z₀ (a/2) (2*b)
  have hSk : IsCompact T := isCompact_setOf_le_norm_sub_le _ _ _
  have hArea : IntegrableOn (boundaryAreaDensity form u univ) T := by
    refine ContinuousOn.integrableOn_compact hSk ?_
    refine ((StableExtraction.continuousOn_boundaryAreaDensity form hΩ.uniqueDiffOn
      (hu.of_le (by norm_num))).mono hWide).congr ?_
    intro z hz
    rw [boundaryAreaDensity,boundaryAreaDensity,mfderivWithin_univ,
      mfderivWithin_of_mem_nhds (hΩ.mem_nhds (hWide hz))]
  have hA₀ (z : ℂ) (hz : z ∈ T) : 0 ≤ boundaryAreaDensity form u univ z := by
    rw [boundaryAreaDensity,mfderivWithin_univ,hCR z (hWide hz)]
    by_cases h : mfderiv IC I u z (1 : ℂ) = 0
    · simp [h]
    · exact ((SmoothTwoForm.tames_iff.1 hJ) _ _ h).le
  have hBall (z : ℂ) (hz : z ∈ S) : closedBall z (‖z-z₀‖/4) ⊆ T := by
    intro w hw
    have hzw : ‖w-z‖ ≤ ‖z-z₀‖/4 := by simpa only [mem_closedBall,dist_eq_norm] using hw
    have hlo := norm_sub_le_norm_sub_add_norm_sub z w z₀
    have hhi := norm_sub_le_norm_sub_add_norm_sub w z z₀
    rw [norm_sub_rev z w] at hlo
    change a / 2 ≤ ‖w-z₀‖ ∧ ‖w-z₀‖ ≤ 2*b
    exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hD (z : ℂ) (hz : z ∈ S) : DifferentiableAt ℝ (e ∘ u) z := by
    have hNz : Ω ∈ 𝓝 z := hΩ.mem_nhds (hWide (hBall z hz (mem_closedBall_self (by positivity))))
    have heU : ContDiffOn ℝ 3 (e ∘ u) Ω :=
      contMDiffOn_iff_contDiffOn.mp ((heS.of_le (by simp)).comp_contMDiffOn hu)
    exact (heU.contDiffAt hNz).differentiableAt (by norm_num)
  have hB (z : ℂ) (hz : z ∈ S) : ‖z-z₀‖ * ‖fderiv ℝ (e ∘ u) z‖ ≤ ξ := by
    have hzP : 0 < ‖z-z₀‖ := ha.trans_le hz.1
    have hBallT := ball_subset_closedBall.trans (hBall z hz)
    have hMass' := setIntegral_mono_set hArea (ae_restrict_of_forall_mem hSk.measurableSet hA₀)
      hBallT.eventuallySubset
    have h := hGrad hΩ hu hCR huK (by positivity : 0 < ‖z-z₀‖/4)
      ((hBall z hz).trans hWide) (hArea.mono_set hBallT) (hMass'.trans_lt hMass)
    linarith
  let a' := max a (r/2)
  have ha' : 0 < a' := ha.trans_le (le_max_left _ _)
  have hr₀ : 0 < r := ha.trans_le hr.1
  have ha'R : a' ≤ r := max_le hr.1 (by linarith)
  have hrA' : r ≤ 2*a' := by linarith [le_max_right a (r/2)]
  have hSub : interiorNeckAnnulus z₀ a' r ⊆ S :=
    fun _ hz ↦ ⟨(le_max_left _ _).trans hz.1,hz.2.trans hr.2⟩
  have h := interior_neck_shell_dist_le_of_scaled_gradient ha' ha'R hrA' hξ.le
    (fun z hz ↦ hD z (hSub hz)) (fun z hz ↦ hB z (hSub hz))
    (x := x) (y := y) ⟨max_le hx.1 hxLo,hxHi⟩ ⟨max_le hy.1 hyLo,hyHi⟩
  exact h.trans_eq (show C * ξ = η by dsimp [ξ]; field_simp [hC.ne'])

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.interior_neck_shell_dist_le_of_scaled_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.interior_neck_shell_dist_le_of_scaled_gradient

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_interior_neck_shell_oscillation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_interior_neck_shell_oscillation
