module

public import JainFirst.LagrangianBoundaryEnergy
import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Quantization
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Boundary concentration in a compact part of an adapted chart

The boundary blow-up estimate and the interior blow-up estimate give a common area threshold.
The pinned concentration lemma then bounds the number of blow-up points and controls the
differential away from them.
-/

public noncomputable section

open Complex Filter Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Finitely many blow-up points for a sequence of Lagrangian-boundary curves confined to
a compact part of one adapted chart. Every concentration point costs at least `δ` in ambient
symplectic area, and the full coordinate derivatives are bounded on compact subsets of the
complement after passing to a subsequence. -/
theorem exists_lagrangianBoundaryChart_concentration
    {n : ℕ} {L : Set M} {form : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M} (hJ : form.Tames J)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n) M (BoundaryCoordinates n) ∞)
    (hL : ψ.toOpenPartialHomeomorph.IsImage L (boundaryPlane n))
    (hstd : ∀ z ∈ ψ.target ∩ (boundaryPlane n : Set _),
      J.chartPushforward ψ.toOpenPartialHomeomorph z = boundaryStandardComplex n)
    {K : Set (BoundaryCoordinates n)} (hK : IsCompact K) (hKψ : K ⊆ ψ.target) :
    ∃ δ > 0, ∀ ⦃U : Set ℂ⦄, IsOpen U →
      let Ω := boundaryHalfPlane ∩ U
      ∀ ⦃u : ℕ → ℂ → M⦄ ⦃A : ℝ⦄,
        (∀ j, ContMDiffOn 𝓘(ℝ, ℂ) I 3 (u j) Ω) →
        (∀ j, MapsTo (u j) Ω ψ.source) →
        (∀ j, ∀ y ∈ Ω, mfderivWithin 𝓘(ℝ, ℂ) I (u j) boundaryHalfPlane y Complex.I =
          J (u j y) (mfderivWithin 𝓘(ℝ, ℂ) I (u j) boundaryHalfPlane y (1 : ℂ))) →
        (∀ j, ∀ y ∈ U, y.im = 0 → u j y ∈ L) →
        (∀ j, MapsTo (ψ ∘ u j) Ω K) →
        (∀ j, IntegrableOn (boundaryAreaDensity form (u j) boundaryHalfPlane) Ω) →
        (∀ j, ∫ y in Ω, boundaryAreaDensity form (u j) boundaryHalfPlane y ≤ A) →
        ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z : Finset ℂ, ↑Z ⊆ Ω ∧ Z.card * δ ≤ A ∧
          (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ j in atTop, δ ≤
            ∫ y in ball z ε ∩ Ω, boundaryAreaDensity form (u (φ j)) boundaryHalfPlane y) ∧
          ∀ C, IsCompact C → C ⊆ Ω \ ↑Z → ∃ B, ∀ j, ∀ y ∈ C,
            ‖fderivWithin ℝ (ψ ∘ u (φ j)) boundaryHalfPlane y‖ ≤ B := by
  let J' := J.chartPushforward ψ.toOpenPartialHomeomorph
  have hJ' : ContDiffOn ℝ 2 J' ψ.target :=
    (J.contDiffOn_chartPushforward ψ.contMDiffOn ψ.symm.contMDiffOn).of_le (by simp)
  have hsq (x : BoundaryCoordinates n) (hx : x ∈ K) (v : BoundaryCoordinates n) :
      J' x (J' x v) = -v := by
    simpa only [SmoothAlmostComplexStructure.toContMDiff_chartPushforward] using
      (J.toContMDiff ⊤).chartPushforward_apply_chartPushforward_apply ψ.toOpenPartialHomeomorph
        (hKψ hx) (ψ.mdifferentiableAt (by simp) (ψ.map_target (hKψ hx)))
        (ψ.symm.mdifferentiableAt (by simp) (hKψ hx)) v
  obtain ⟨a, b, ha, hb, hcmp⟩ := exists_boundaryChart_energy_bounds hJ ψ hK hKψ
  obtain ⟨δ₁, hδ₁, hbdy⟩ :=
    exists_lagrangianBoundaryChart_eventually_area_ge hJ ψ hL hstd hK hKψ
  obtain ⟨δ₂, hδ₂, hint⟩ :=
    TauCeti.exists_pos_forall_eventually_le_setIntegral_norm_fderiv_one_sq_ball
      ψ.open_target hJ' hK hKψ hsq
  let δ := min δ₁ (a * δ₂)
  refine ⟨δ, lt_min hδ₁ (mul_pos ha hδ₂), ?_⟩
  intro U hU Ω u A hu huψ hCR huL huK hInt hA
  let g (j : ℕ) := ψ ∘ u j
  let D (j : ℕ) (z : ℂ) := fderivWithin ℝ (g j) boundaryHalfPlane z
  let e (j : ℕ) := boundaryAreaDensity form (u j) boundaryHalfPlane
  have hΩ : MeasurableSet Ω :=
    (isClosed_le continuous_const Complex.continuous_im).measurableSet.inter hU.measurableSet
  have hunique : UniqueDiffOn ℝ Ω := (uniqueDiffOn_setOfPred_le_im 0).inter hU
  have hm (j : ℕ) (y : ℂ) (hy : y ∈ Ω) :
      mfderivWithin 𝓘(ℝ, ℂ) I (u j) Ω y =
        mfderivWithin 𝓘(ℝ, ℂ) I (u j) boundaryHalfPlane y :=
    mfderivWithin_inter (hU.mem_nhds hy.2)
  have hf (j : ℕ) (y : ℂ) (hy : y ∈ Ω) : fderivWithin ℝ (g j) Ω y = D j y :=
    fderivWithin_inter (hU.mem_nhds hy.2)
  have htrans (j : ℕ) := lagrangianBoundaryChart_transport form J ψ (S := Ω)
    hunique (hu j) (huψ j) (fun y hy ↦ by rw [hm j y hy]; exact hCR j y hy)
  have hg (j : ℕ) : ContDiffOn ℝ 3 (g j) Ω := (htrans j).1
  have hD (j : ℕ) : ContinuousOn (D j) Ω :=
    ((hg j).continuousOn_fderivWithin hunique (by norm_num)).congr
      (fun y hy ↦ (hf j y hy).symm)
  have hcr (j : ℕ) (y : ℂ) (hy : y ∈ Ω) :
      D j y Complex.I = J' (g j y) (D j y 1) := by
    have h := ((htrans j).2 y hy).1
    rw [hf j y hy] at h
    exact h
  have hle (j : ℕ) (y : ℂ) (hy : y ∈ Ω) : a * ‖D j y 1‖ ^ 2 ≤ e j y := by
    have h := ((htrans j).2 y hy).2
    rw [boundaryAreaDensity, hm j y hy, hf j y hy, hcr j y hy] at h
    change e j y = boundaryChartForm form ψ (g j y) ![D j y 1, J' (g j y) (D j y 1)] at h
    exact (hcmp _ (huK j hy) _).1.trans_eq h.symm
  have hnonneg (j : ℕ) (y : ℂ) (hy : y ∈ Ω) : 0 ≤ e j y :=
    (mul_nonneg ha.le (sq_nonneg _)).trans (hle j y hy)
  refine exists_strictMono_finset_forall_le_of_concentration hΩ
    (lt_min hδ₁ (mul_pos ha hδ₂)) (fun j ↦ (hD j).norm) hnonneg hInt hA ?_
  intro φ hφ z z₀ hz hz₀ hzlim hblow ε hε
  have hεm : MeasurableSet (ball z₀ ε ∩ Ω) := measurableSet_ball.inter hΩ
  have hmono {s : Set ℂ} (hs : s ⊆ ball z₀ ε ∩ Ω) (j : ℕ) :
      (∫ y in s, e j y) ≤ ∫ y in ball z₀ ε ∩ Ω, e j y :=
    setIntegral_mono_set ((hInt j).mono_set inter_subset_right)
      (ae_restrict_of_forall_mem hεm (fun y hy ↦ hnonneg j y hy.2))
      (Eventually.of_forall hs)
  have him : 0 ≤ z₀.im := hz₀.1
  rcases eq_or_lt_of_le him with h0 | h0
  · have haxis : z₀.im = 0 := h0.symm
    obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU _ hz₀.2
    let r := min (R / 2) ε
    have hr : 0 < r := lt_min (half_pos hR) hε
    have hrR : r < R := (min_le_left _ _).trans_lt (by linarith)
    have hsub : boundaryHalfPlane ∩ ball z₀ R ⊆ Ω := inter_subset_inter_right _ hRU
    filter_upwards [hbdy (u := fun j ↦ u (φ j)) (z := z) haxis
      (fun j ↦ (hu (φ j)).mono hsub) (fun j ↦ (huψ (φ j)).mono_left hsub)
      (fun j y hy ↦ hCR (φ j) y (hsub hy))
      (fun j y hy ↦ huL (φ j) y (hRU hy))
      (fun j ↦ (huK (φ j)).mono_left hsub)
      (fun j ↦ (hz j).1) hzlim hblow r hr hrR] with j hj
    have hs : boundaryHalfPlane ∩ ball z₀ r ⊆ ball z₀ ε ∩ Ω := fun y hy ↦
      ⟨ball_subset_ball (min_le_right _ _) hy.2, hsub ⟨hy.1, ball_subset_ball hrR.le hy.2⟩⟩
    exact (min_le_left _ _).trans (hj.trans (hmono hs (φ j)))
  · have hupper : IsOpen {y : ℂ | 0 < y.im} := isOpen_lt continuous_const Complex.continuous_im
    obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp (hupper.inter hU) z₀ ⟨h0, hz₀.2⟩
    let r := min (R / 2) ε
    have hr : 0 < r := lt_min (half_pos hR) hε
    have hrR : r < R := (min_le_left _ _).trans_lt (by linarith)
    have hRΩ : ball z₀ R ⊆ Ω := by
      intro y hy
      refine ⟨?_, (hRU hy).2⟩
      change 0 ≤ y.im
      exact (show 0 < y.im from (hRU hy).1).le
    have hrs : ball z₀ r ⊆ ball z₀ R := ball_subset_ball hrR.le
    have hclosed : closedBall z₀ r ⊆ ball z₀ R := closedBall_subset_ball hrR
    have hd (j : ℕ) (y : ℂ) (hy : y ∈ ball z₀ R) : D j y = fderiv ℝ (g j) y := by
      refine fderivWithin_of_mem_nhds (mem_of_superset (hupper.mem_nhds (hRU hy).1) ?_)
      intro w hw
      change 0 ≤ w.im
      exact (show 0 < w.im from hw).le
    have hqInt (j : ℕ) : IntegrableOn (fun y ↦ ‖fderiv ℝ (g j) y 1‖ ^ 2) (ball z₀ r) := by
      have hcont := ((hg j).mono hRΩ).continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)
      exact (((hcont.clm_apply continuousOn_const).norm.pow 2).mono hclosed).integrableOn_compact
        (isCompact_closedBall z₀ r) |>.mono_set ball_subset_closedBall
    have hblow' : Tendsto (fun j ↦ ‖fderiv ℝ (g (φ j)) (z j)‖) atTop atTop := by
      refine hblow.congr' ?_
      filter_upwards [hzlim.eventually (ball_mem_nhds z₀ hR)] with j hj
      rw [hd (φ j) (z j) hj]
    have hrΩ := hrs.trans hRΩ
    filter_upwards [hint (u := fun j ↦ g (φ j))
      (fun j ↦ (hg (φ j)).mono hrΩ)
      (fun j y hy ↦ by simpa only [hd (φ j) y (hrs hy)] using hcr (φ j) y (hrΩ hy))
      (fun j ↦ (huK (φ j)).mono_left hrΩ) (fun j ↦ hqInt (φ j)) hzlim hblow' r hr le_rfl]
      with j hj
    have hle' : a * (∫ y in ball z₀ r, ‖fderiv ℝ (g (φ j)) y 1‖ ^ 2) ≤
        ∫ y in ball z₀ r, e (φ j) y := by
      rw [← integral_const_mul]
      exact setIntegral_mono_on ((hqInt (φ j)).const_mul a) ((hInt (φ j)).mono_set hrΩ)
        measurableSet_ball (fun y hy ↦ by
          simpa only [hd (φ j) y (hrs hy)] using hle (φ j) y (hrΩ hy))
    have hrε : ball z₀ r ⊆ ball z₀ ε ∩ Ω := fun y hy ↦
      ⟨ball_subset_ball (min_le_right _ _) hy, hrΩ hy⟩
    exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left hj ha.le).trans
      (hle'.trans (hmono hrε (φ j))))

end JainFirst
