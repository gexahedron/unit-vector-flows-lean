module

public import JainFirst.CompactnessG3aCharts
import Mathlib.Analysis.Complex.Convex

/-!
# A uniform small-area estimate on the closed upper half-plane

The interior and boundary estimates for a converging family have uniform constants on a
finite cover of the target. In the closed upper half-plane, a relative ball either contains
a smaller interior disc or contains a half-disc centred at the projection of its centre
onto the real axis.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst

private theorem eventually_uniform_windows
    {M W P ι : Type*} [TopologicalSpace M] [MetricSpace W] {l : Filter P}
    {e : M → W} (he : IsEmbedding e) {S : Set M} (hS : IsCompact S)
    {U : ι → Set M} (hU : ∀ i, IsOpen (U i)) (hcover : S ⊆ ⋃ i, U i)
    {a b : ι → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {Q : ι → P → Prop} (hQ : ∀ i, ∀ᶠ p in l, Q i p) :
    ∃ η > 0, ∃ δ > 0, ∃ B > 0, ∀ᶠ p in l, ∀ x ∈ S,
      ∃ i, e ⁻¹' ball (e x) η ⊆ U i ∧ δ ≤ a i ∧ b i ≤ B ∧ Q i p := by
  classical
  choose V hV hVU using fun i ↦ he.isInducing.isOpen_iff.mp (hU i)
  have hcover' : e '' S ⊆ ⋃ i, V i := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
    exact mem_iUnion.2 ⟨i, show x ∈ e ⁻¹' V i from (hVU i).symm ▸ hi⟩
  have hK := hS.image he.continuous
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V hV hcover'
  have ht' : e '' S ⊆ ⋃ i : t, V i := fun x hx ↦ by simpa only [iUnion_subtype] using ht hx
  obtain ⟨η, hη, hLeb⟩ := lebesgue_number_lemma_of_metric hK (fun i : t ↦ hV i) ht'
  let δ := (1 + ∑ i ∈ t, (a i)⁻¹)⁻¹
  let B := 1 + ∑ i ∈ t, b i
  have ha₀ : 0 ≤ ∑ i ∈ t, (a i)⁻¹ := Finset.sum_nonneg fun i _ ↦ (inv_pos.mpr (ha i)).le
  have hb₀ : 0 ≤ ∑ i ∈ t, b i := Finset.sum_nonneg fun i _ ↦ (hb i).le
  refine ⟨η, hη, δ, by dsimp [δ]; positivity, B, by dsimp [B]; positivity, ?_⟩
  filter_upwards [(t.eventually_all).2 fun i _ ↦ hQ i] with p hp x hx
  obtain ⟨i, hi⟩ := hLeb (e x) (mem_image_of_mem e hx)
  refine ⟨i, fun y hy ↦ hVU i ▸ (show y ∈ e ⁻¹' V i from hi hy), ?_, ?_, hp i i.2⟩
  · have hi' : (a i)⁻¹ ≤ ∑ j ∈ t, (a j)⁻¹ :=
      Finset.single_le_sum (fun j _ ↦ (inv_pos.mpr (ha j)).le) i.2
    calc
      δ ≤ ((a i)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr (ha i)) (hi'.trans (by linarith))
      _ = a i := inv_inv _
  · have hi' : b i ≤ ∑ j ∈ t, b j := Finset.single_le_sum (fun j _ ↦ (hb j).le) i.2
    dsimp [B]
    linarith

variable {E H M F H' N W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A uniform small-area estimate on relative balls in the closed upper half-plane. The family
is indexed by a convergent sequence and its limit, with spatial C³ convergence on target
charts. One energy and image threshold works both at the edge and at interior centres. -/
theorem exists_eventually_uniform_relativeBall_area_estimate_halfPlane
    {e : M → W} (he : IsEmbedding e) (he' : ContMDiff I 𝓘(ℝ, W) ∞ e)
    {form : SmoothTwoForm I M} {J : OnePoint ℕ → SmoothAlmostComplexStructure I M}
    (hJ : ∀ p, form.Tames (J p))
    {hω : form.IsNondegenerate} {i : N → M} (hL : hω.IsLagrangianEmbedding I' i)
    (hconv : ∀ (x : M) z, z ∈ (extChartAt I x).target →
      TendstoContDiffAt ℝ 3 (fun p ↦ (J p).inChart x) ((J OnePoint.infty).inChart x)
        (𝓝 OnePoint.infty) z) :
    ∃ η > 0, ∃ δ > 0, ∃ B > 0, ∀ᶠ p in 𝓝 OnePoint.infty,
      ∀ ⦃u : ℂ → M⦄ ⦃z : ℂ⦄ ⦃r : ℝ⦄, z ∈ boundaryHalfPlane → 0 < r →
      let S := ball z r ∩ boundaryHalfPlane
      let a := boundaryAreaDensity form u boundaryHalfPlane
      ContMDiffOn 𝓘(ℝ, ℂ) I 3 u S →
      (∀ w ∈ S, mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane w Complex.I =
        J p (u w) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane w (1 : ℂ))) →
      (∀ w ∈ ball z r, w.im = 0 → u w ∈ range i) →
      MapsTo u S (e ⁻¹' ball (e (u z)) η) →
      IntegrableOn a S → (∫ w in S, a w) < δ →
      r ^ 2 * ‖fderivWithin ℝ (e ∘ u) boundaryHalfPlane z‖ ^ 2 ≤ B * ∫ w in S, a w := by
  choose U hU hU₀ δ₁ hδ₁ B₁ hB₁ hmv₁ using fun x : M ↦
    exists_eventually_uniform_interior_area_estimate he' hJ x (hconv x)
  obtain ⟨η₁, hη₁, d₁, hd₁, C₁, hC₁, hwin₁⟩ := eventually_uniform_windows he isCompact_univ
    hU (fun x _ ↦ mem_iUnion.2 ⟨x, hU₀ x⟩) hδ₁ hB₁ hmv₁
  choose V hV hV₀ δ₂ hδ₂ B₂ hB₂ hmv₂ using fun x : N ↦
    exists_eventually_uniform_boundary_area_estimate he' hJ hL x (hconv (i x))
  have hcover : range i ⊆ ⋃ x, V x := by
    rintro _ ⟨x, rfl⟩
    exact mem_iUnion.2 ⟨x, hV₀ x⟩
  obtain ⟨η₂, hη₂, d₂, hd₂, C₂, hC₂, hwin₂⟩ := eventually_uniform_windows he
    (isCompact_range hL.isImmersion.contMDiff.continuous) hV hcover hδ₂ hB₂ hmv₂
  let η := min η₁ (η₂ / 2)
  let δ := min d₁ d₂
  let C := max C₁ C₂
  refine ⟨η, lt_min hη₁ (half_pos hη₂), δ, lt_min hd₁ hd₂, 64 * C,
    mul_pos (by norm_num) (hC₁.trans_le (le_max_left _ _)), ?_⟩
  filter_upwards [hwin₁, hwin₂] with p hp₁ hp₂
  intro u z r hz hr S a hu hcr huL hum hai hsmall
  change 0 ≤ z.im at hz
  have hH : MeasurableSet boundaryHalfPlane :=
    (isClosed_le continuous_const Complex.continuous_im).measurableSet
  have hS : MeasurableSet S := measurableSet_ball.inter hH
  have hnonneg (w : ℂ) (hw : w ∈ S) : 0 ≤ a w := by
    change 0 ≤ boundaryAreaDensity form u boundaryHalfPlane w
    rw [boundaryAreaDensity, hcr w hw]
    by_cases h : mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane w (1 : ℂ) = 0
    · simp [h]
    · exact ((SmoothTwoForm.tames_iff.mp (hJ p)) _ _ h).le
  have hmono {T : Set ℂ} (hT : T ⊆ S) :
      (∫ w in T, a w) ≤ ∫ w in S, a w :=
    setIntegral_mono_set hai (ae_restrict_of_forall_mem hS hnonneg) (Eventually.of_forall hT)
  suffices h : (r / 8) ^ 2 * ‖fderivWithin ℝ (e ∘ u) boundaryHalfPlane z‖ ^ 2 ≤
      C * ∫ w in S, a w by
    nlinarith only [mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 64)]
  by_cases hzi : r / 4 ≤ z.im
  · have hR (w : ℂ) (hw : w ∈ ball z (r / 4)) : 0 < w.im := by
      have him := (abs_le.mp (Complex.abs_im_le_norm (w - z))).1
      rw [Complex.sub_im] at him
      have hd := mem_ball.1 hw
      rw [dist_eq_norm] at hd
      linarith
    have hRS : ball z (r / 4) ⊆ S := fun w hw ↦
      ⟨ball_subset_ball (by linarith) hw, (hR w hw).le⟩
    have hsub : ball z (r / 8) ⊆ ball z (r / 4) := ball_subset_ball (by linarith)
    have hRH (w : ℂ) (hw : w ∈ ball z (r / 4)) : boundaryHalfPlane ∈ 𝓝 w :=
      mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (hR w hw))
        fun y hy ↦ (show 0 < y.im from hy).le
    have ha (w : ℂ) (hw : w ∈ ball z (r / 4)) :
        boundaryAreaDensity form u univ w = a w := by
      simp only [a, boundaryAreaDensity, mfderivWithin_univ,
        mfderivWithin_of_mem_nhds (hRH w hw)]
    obtain ⟨x, hp, hd, hB, hmv⟩ := hp₁ (u z) (mem_univ _)
    have hI : IntegrableOn (boundaryAreaDensity form u univ) (ball z (r / 8)) :=
      (hai.mono_set (hsub.trans hRS)).congr_fun (fun w hw ↦ (ha w (hsub hw)).symm)
        measurableSet_ball
    have hIntegral : (∫ w in ball z (r / 8), boundaryAreaDensity form u univ w) =
        ∫ w in ball z (r / 8), a w :=
      setIntegral_congr_fun measurableSet_ball fun w hw ↦ ha w (hsub hw)
    have henergy := hmono (hsub.trans hRS)
    have hs : (∫ w in ball z (r / 8), boundaryAreaDensity form u univ w) < δ₁ x := by
      rw [hIntegral]
      exact henergy.trans_lt (hsmall.trans_le ((min_le_left d₁ d₂).trans hd))
    have hb := hmv (by positivity : 0 < r / 8) (by linarith : r / 8 < r / 4)
      (hu.mono hRS)
      ((hum.mono_left hRS).mono_right
        ((preimage_mono (ball_subset_ball (min_le_left _ _))).trans hp))
      (fun w hw ↦ by simpa only [mfderivWithin_of_mem_nhds (hRH w hw)] using hcr w (hRS hw))
      hI hs
    rw [hIntegral] at hb
    rw [fderivWithin_of_mem_nhds (hRH z (mem_ball_self (by positivity)))]
    exact hb.trans ((mul_le_mul_of_nonneg_right (hB.trans (le_max_left _ _))
      (setIntegral_nonneg measurableSet_ball fun w hw ↦ hnonneg w (hRS (hsub hw)))).trans
        (mul_le_mul_of_nonneg_left henergy (hC₁.le.trans (le_max_left _ _))))
  · let x : ℂ := (z.re : ℂ)
    have hx : x.im = 0 := Complex.ofReal_im _
    have hzx : dist z x = z.im := by
      have he : z - x = (z.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [x, Complex.mul_re, Complex.mul_im]
      rw [dist_eq_norm, he, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hz]
    have hxs : x ∈ S := ⟨mem_ball.2 (by rw [dist_comm, hzx]; linarith), hx.ge⟩
    have hRS : boundaryHalfPlane ∩ ball x (r / 2) ⊆ S := by
      intro w hw
      refine ⟨mem_ball.2 ?_, hw.1⟩
      linarith [dist_triangle w x z, mem_ball.1 hw.2, dist_comm x z]
    have hsub : boundaryHalfPlane ∩ ball x (3 * r / 8) ⊆
        boundaryHalfPlane ∩ ball x (r / 2) :=
      inter_subset_inter_right _ (ball_subset_ball (by linarith))
    obtain ⟨j, hj, hd, hB, hmv⟩ := hp₂ (u x) (huL _ hxs.1 hx)
    have hmaps : MapsTo u (boundaryHalfPlane ∩ ball x (r / 2)) (V j) := by
      intro w hw
      apply hj
      have ha' := mem_ball.1 (hum (hRS hw))
      have hb' := mem_ball.1 (hum hxs)
      have hη' : η ≤ η₂ / 2 := min_le_right _ _
      refine mem_ball.2 ?_
      linarith [dist_triangle (e (u w)) (e (u z)) (e (u x)), dist_comm (e (u z)) (e (u x))]
    have hballs : ball z (r / 8) ⊆ ball x (3 * r / 8) := by
      intro w hw
      exact mem_ball.2 (by linarith [dist_triangle w z x, mem_ball.1 hw])
    have henergy := hmono (hsub.trans hRS)
    have hb := hmv hx hz (by positivity : 0 < r / 8) (by linarith : 3 * r / 8 < r / 2)
      hballs (hu.mono hRS) hmaps (fun w hw ↦ hcr w (hRS hw))
      (fun w hw hw₀ ↦ huL w (hRS (hsub ⟨hw₀.ge, hw⟩)).1 hw₀)
      (hai.mono_set (hsub.trans hRS))
      (henergy.trans_lt (hsmall.trans_le ((min_le_right d₁ d₂).trans hd)))
    exact hb.trans ((mul_le_mul_of_nonneg_right (hB.trans (le_max_right _ _))
      (setIntegral_nonneg (hH.inter measurableSet_ball) fun w hw ↦ hnonneg w (hRS (hsub hw)))).trans
        (mul_le_mul_of_nonneg_left henergy (hC₂.le.trans (le_max_right _ _))))

end JainFirst
