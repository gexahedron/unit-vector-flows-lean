module

public import JainFirst.Unconditional.Extraction.SmallEnergy.EuclideanFamily
public import TauCeti.Geometry.Symplectic.JHolomorphic.Line
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Complex.Basic

/-!
# Small energy, interior: real coordinates and a finite-dimensional normed target

`exists_uniform_floer_meanValue_of_tendstoContDiffAt` (McDuff–Salamon Lemma 4.3.1 (i), §8.1,
Remark 4.3.2) read on the squares `B_r(z₀)` of `ℝ × ℝ` (the balls of its sup norm), for a
finite-dimensional normed target `F` without an inner product (moved to Euclidean coordinates
along `toEuclidean`) and data converging in `C²`:
`exists_uniform_sq_mul_norm_fderiv_sq_le_of_tendstoContDiffAt`. This is the form in which the
coordinate expressions of solutions in a chart of a manifold are estimated. The same reduction for
one datum is TauCeti's
`Floer.exists_pos_forall_sq_mul_norm_fderiv_sq_le_of_small_energy_of_finiteDimensional`.
-/

@[expose] public noncomputable section

open Complex ContinuousLinearMap Filter MeasureTheory Metric Real Set Topology TauCeti
open scoped OnePoint

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

section Smooth

variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
  [NormedSpace ℝ H]

/-- Composition with fixed `C²` maps on both sides preserves `C²` convergence. -/
theorem tendstoContDiffAt_comp_smooth {f : OnePoint ℕ → F → G} {W : Set F} (hW : IsOpen W)
    (hf : ∀ p, ContDiffOn ℝ 2 (f p) W) {g : E → F} (hg : ContDiff ℝ 2 g) {Φ : G → H}
    (hΦ : ContDiff ℝ 2 Φ) {x₀ : E} (hx₀ : g x₀ ∈ W)
    (hconv : TendstoContDiffAt ℝ 2 (fun m : ℕ ↦ f m) (f ∞) atTop (g x₀)) :
    TendstoContDiffAt ℝ 2 (fun m : ℕ ↦ Φ ∘ f m ∘ g) (Φ ∘ f ∞ ∘ g) atTop x₀ := by
  have hWx : ∀ᶠ y in 𝓝 x₀, g y ∈ W :=
    hg.continuous.continuousAt.preimage_mem_nhds (hW.mem_nhds hx₀)
  have hev : ∀ᶠ y : ℕ × E in atTop ×ˢ 𝓝 x₀, ContDiffAt ℝ 2 (f y.1) (g y.2) := by
    filter_upwards [hWx.prod_inr atTop] with y hy
    exact (hf y.1).contDiffAt (hW.mem_nhds hy)
  have hfinf : ContDiffAt ℝ 2 (f ∞) (g x₀) := (hf ∞).contDiffAt (hW.mem_nhds hx₀)
  have h1 : TendstoContDiffAt ℝ 2 (fun m : ℕ ↦ f m ∘ g) (f ∞ ∘ g) atTop x₀ :=
    hconv.comp (f := fun _ : ℕ ↦ g) hg.contDiffAt.tendstoContDiffAt_const hev
      (Eventually.of_forall fun _ ↦ hg.contDiffAt) hfinf hg.contDiffAt
  exact TendstoContDiffAt.comp (g := fun _ : ℕ ↦ Φ) hΦ.contDiffAt.tendstoContDiffAt_const h1
    (Eventually.of_forall fun _ ↦ hΦ.contDiffAt)
    (hev.mono fun y hy ↦ hy.comp y.2 hg.contDiffAt) hΦ.contDiffAt (hfinf.comp x₀ hg.contDiffAt)

end Smooth

section Real

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- The disc of `ℂ` of radius `r` about `equivRealProdCLM.symm z₀` lies in the square `B_r(z₀)`;
`equivRealProdCLM` preserves volume. -/
theorem setIntegral_ball_norm_fderiv_comp_sq_le {u : ℝ × ℝ → F} {z₀ : ℝ × ℝ} {r : ℝ}
    (hu' : ContinuousOn (fun y ↦ fderiv ℝ u y stdComplexLineReal) (closedBall z₀ r)) :
    ∫ y in ball (equivRealProdCLM.symm z₀) r,
        ‖fderiv ℝ u (equivRealProdCLM y) stdComplexLineReal‖ ^ 2 ≤
      ∫ y in ball z₀ r, ‖fderiv ℝ u y stdComplexLineReal‖ ^ 2 := by
  set f : ℝ × ℝ → ℝ := fun z ↦ ‖fderiv ℝ u z stdComplexLineReal‖ ^ 2
  have hball : ∀ y ∈ ball (equivRealProdCLM.symm z₀) r, equivRealProdCLM y ∈ ball z₀ r :=
    fun y hy ↦ (dist_equivRealProdCLM_le y z₀).trans_lt hy
  have hint : IntegrableOn (f ∘ equivRealProdCLM) (equivRealProdCLM ⁻¹' ball z₀ r) :=
    (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
      equivRealProdCLM.toHomeomorph.measurableEmbedding).2 <|
      (hu'.norm.pow 2).integrableOn_compact (isCompact_closedBall z₀ r) |>.mono_set
        ball_subset_closedBall
  rw [← Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    equivRealProdCLM.toHomeomorph.measurableEmbedding f]
  exact setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall fun y hy ↦ hball y hy)

/-- **Uniform small-energy estimate in real coordinates, finite-dimensional normed target**
(McDuff–Salamon Lemma 4.3.1 (i), §8.1, Remark 4.3.2). Let `J n → J ∞` and `X n → X ∞` be `C²`
on a common open set `W ⊆ (ℝ × ℝ) × F` containing `D × K` (`D`, `K` compact), converging in `C²`
at every point of `D × K`, with `J p (z, x)² = -1` there. There are `δ > 0` and `C ≥ 0`, uniform
over all members, such that every solution `u` of
`∂ₜu - X p (z, u)(0, 1) = J p (z, u)(∂ₛu - X p (z, u)(1, 0))` on a square `B_r(z₀) ⊆ D`, `C³`
there, with `∂ₛu` continuous on its closure and image in `K`, satisfies
`r² ‖∂ₛu(z₀)‖² ≤ C (r² + ∫_{B_r(z₀)} ‖∂ₛu‖²)` once `r² + ∫_{B_r(z₀)} ‖∂ₛu‖² < δ`. -/
theorem exists_uniform_sq_mul_norm_fderiv_sq_le_of_tendstoContDiffAt
    {J : OnePoint ℕ → (ℝ × ℝ) × F → F →L[ℝ] F} {X : OnePoint ℕ → (ℝ × ℝ) × F → ℝ × ℝ →L[ℝ] F}
    {W : Set ((ℝ × ℝ) × F)} {D : Set (ℝ × ℝ)} {K : Set F}
    (hW : IsOpen W) (hJ : ∀ p, ContDiffOn ℝ 2 (J p) W) (hX : ∀ p, ContDiffOn ℝ 2 (X p) W)
    (hD : IsCompact D) (hK : IsCompact K) (hDKW : D ×ˢ K ⊆ W)
    (hJc : ∀ q ∈ D ×ˢ K, TendstoContDiffAt ℝ 2 (fun m : ℕ ↦ J m) (J ∞) atTop q)
    (hXc : ∀ q ∈ D ×ˢ K, TendstoContDiffAt ℝ 2 (fun m : ℕ ↦ X m) (X ∞) atTop q)
    (hJsq : ∀ p, ∀ z ∈ D, ∀ x ∈ K, ∀ v, J p (z, x) (J p (z, x) v) = -v) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ ⦃p : OnePoint ℕ⦄ ⦃u : ℝ × ℝ → F⦄ ⦃z₀ : ℝ × ℝ⦄ ⦃r : ℝ⦄, 0 ≤ r →
      ball z₀ r ⊆ D → ContDiffOn ℝ 3 u (ball z₀ r) →
      ContinuousOn (fun y ↦ fderiv ℝ u y stdComplexLineReal) (closedBall z₀ r) →
      (∀ y ∈ ball z₀ r, fderiv ℝ u y stdComplexLineImag - X p (y, u y) stdComplexLineImag =
        J p (y, u y) (fderiv ℝ u y stdComplexLineReal - X p (y, u y) stdComplexLineReal)) →
      (∀ y ∈ ball z₀ r, u y ∈ K) →
      r ^ 2 + ∫ y in ball z₀ r, ‖fderiv ℝ u y stdComplexLineReal‖ ^ 2 < δ →
      r ^ 2 * ‖fderiv ℝ u z₀ stdComplexLineReal‖ ^ 2 ≤
        C * (r ^ 2 + ∫ y in ball z₀ r, ‖fderiv ℝ u y stdComplexLineReal‖ ^ 2) := by
  set V := EuclideanSpace ℝ (Fin (Module.finrank ℝ F))
  let L : F ≃L[ℝ] V := toEuclidean
  set e : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM with he
  -- The coordinate change on the source and the target.
  let g : ℂ × V → (ℝ × ℝ) × F := fun q ↦ (e q.1, L.symm q.2)
  have hg : ContDiff ℝ 2 g :=
    (e.contDiff.comp contDiff_fst).prodMk (L.symm.contDiff.comp contDiff_snd)
  let ΦJ : (F →L[ℝ] F) → (V →L[ℝ] V) := fun A ↦ (L : F →L[ℝ] V) ∘L A ∘L (L.symm : V →L[ℝ] F)
  have hΦJ : ContDiff ℝ 2 ΦJ := contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const)
  let ΦX : (ℝ × ℝ →L[ℝ] F) → (ℂ →L[ℝ] V) := fun A ↦ (L : F →L[ℝ] V) ∘L A ∘L (e : ℂ →L[ℝ] ℝ × ℝ)
  have hΦX : ContDiff ℝ 2 ΦX := contDiff_const.clm_comp (contDiff_id.clm_comp contDiff_const)
  let J' (p : OnePoint ℕ) : ℂ × V → V →L[ℝ] V := ΦJ ∘ J p ∘ g
  let X' (p : OnePoint ℕ) : ℂ × V → ℂ →L[ℝ] V := ΦX ∘ X p ∘ g
  have hgm : MapsTo g (g ⁻¹' W) W := mapsTo_preimage g W
  obtain ⟨δ, hδ, hmean⟩ := exists_uniform_floer_meanValue_of_tendstoContDiffAt
    (J := J') (X := X') (W := g ⁻¹' W) (D := e ⁻¹' D) (K := L '' K)
    (hW.preimage hg.continuous)
    (fun p ↦ hΦJ.contDiffOn.comp ((hJ p).comp hg.contDiffOn hgm) (mapsTo_univ _ _))
    (fun p ↦ hΦX.contDiffOn.comp ((hX p).comp hg.contDiffOn hgm) (mapsTo_univ _ _))
    (e.toHomeomorph.isCompact_preimage.2 hD) (hK.image L.continuous)
    (by
      rintro ⟨z, _⟩ ⟨hz, x, hx, rfl⟩
      exact hDKW (show g (z, L x) ∈ D ×ˢ K from ⟨hz, by simpa [g] using hx⟩))
    (by
      rintro ⟨z, _⟩ ⟨hz, x, hx, rfl⟩
      exact tendstoContDiffAt_comp_smooth hW hJ hg hΦJ
        (hDKW (show g (z, L x) ∈ D ×ˢ K from ⟨hz, by simpa [g] using hx⟩))
        (by simpa [g] using hJc _ (show (e z, x) ∈ D ×ˢ K from ⟨hz, hx⟩)))
    (by
      rintro ⟨z, _⟩ ⟨hz, x, hx, rfl⟩
      exact tendstoContDiffAt_comp_smooth hW hX hg hΦX
        (hDKW (show g (z, L x) ∈ D ×ˢ K from ⟨hz, by simpa [g] using hx⟩))
        (by simpa [g] using hXc _ (show (e z, x) ∈ D ×ˢ K from ⟨hz, hx⟩)))
    (by
      rintro p z hz _ ⟨x, hx, rfl⟩ v
      simp [J', ΦJ, g, hJsq p _ hz x hx])
  set N := ‖(L : F →L[ℝ] V)‖
  set N' := ‖(L.symm : V →L[ℝ] F)‖
  refine ⟨δ / (π + 1 + N ^ 2), by positivity, N' ^ 2 * (7 + 8 * N ^ 2 / π), by positivity,
    fun p u z₀ r hr hrD hu hu' hfl huK hE ↦ ?_⟩
  set v : ℂ → V := L ∘ u ∘ e
  have hderiv (y : ℂ) (w : ℂ) : fderiv ℝ v y w = L (fderiv ℝ u (e y) (e w)) := by
    simp only [v, ← Function.comp_assoc, L.comp_fderiv, e.comp_right_fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  have hball : MapsTo e (ball (e.symm z₀) r) (ball z₀ r) := fun y hy ↦
    (dist_equivRealProdCLM_le y z₀).trans_lt hy
  have hcball : MapsTo e (closedBall (e.symm z₀) r) (closedBall z₀ r) := fun y hy ↦
    (dist_equivRealProdCLM_le y z₀).trans hy
  have hone : e 1 = stdComplexLineReal := equivRealProdCLM_one
  have hI : e Complex.I = stdComplexLineImag := equivRealProdCLM_I
  -- The energy of `v` on the disc is at most `N²` times that of `u` on the square.
  have hIu0 : 0 ≤ ∫ y in ball z₀ r, ‖fderiv ℝ u y stdComplexLineReal‖ ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  have hcont : ContinuousOn (fun y ↦ fderiv ℝ u (e y) stdComplexLineReal)
      (closedBall (e.symm z₀) r) := hu'.comp e.continuous.continuousOn hcball
  have hi : IntegrableOn (fun y ↦ ‖fderiv ℝ u (e y) stdComplexLineReal‖ ^ 2)
      (ball (e.symm z₀) r) :=
    ((hcont.norm.pow 2).integrableOn_compact (isCompact_closedBall _ r)).mono_set
      ball_subset_closedBall
  have hvi : IntegrableOn (fun y ↦ ‖fderiv ℝ v y 1‖ ^ 2) (ball (e.symm z₀) r) := by
    refine IntegrableOn.congr_fun (((L.continuous.comp_continuousOn hcont).norm.pow 2
      ).integrableOn_compact (isCompact_closedBall _ r) |>.mono_set ball_subset_closedBall)
      (fun y _ ↦ ?_) measurableSet_ball
    simp [hderiv, hone]
  have hIv : ∫ y in ball (e.symm z₀) r, ‖fderiv ℝ v y 1‖ ^ 2 ≤
      N ^ 2 * ∫ y in ball z₀ r, ‖fderiv ℝ u y stdComplexLineReal‖ ^ 2 := by
    calc ∫ y in ball (e.symm z₀) r, ‖fderiv ℝ v y 1‖ ^ 2
        ≤ ∫ y in ball (e.symm z₀) r, N ^ 2 * ‖fderiv ℝ u (e y) stdComplexLineReal‖ ^ 2 := by
          refine setIntegral_mono_on hvi (hi.const_mul _) measurableSet_ball fun y _ ↦ ?_
          rw [hderiv, hone, ← mul_pow]
          gcongr
          exact (L : F →L[ℝ] V).le_opNorm _
      _ = N ^ 2 * ∫ y in ball (e.symm z₀) r, ‖fderiv ℝ u (e y) stdComplexLineReal‖ ^ 2 :=
          integral_const_mul _ _
      _ ≤ N ^ 2 * ∫ y in ball z₀ r, ‖fderiv ℝ u y stdComplexLineReal‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (setIntegral_ball_norm_fderiv_comp_sq_le hu') (sq_nonneg _)
  have hmv := hmean (p := p) (u := v) (z₀ := e.symm z₀) hr (fun y hy ↦ hrD (hball hy))
    (L.contDiff.comp_contDiffOn (hu.comp e.contDiff.contDiffOn hball))
    ((L.continuous.comp_continuousOn (hu'.comp e.continuous.continuousOn hcball)).congr
      fun y _ ↦ by simp [hderiv, hone])
    (fun y hy ↦ by
      have h := hfl (e y) (hball hy)
      simp only [hderiv, hone, hI, J', X', ΦJ, ΦX, g, Function.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply, v]
      rw [← map_sub, ← map_sub, h, ContinuousLinearEquiv.symm_apply_apply])
    (fun y hy ↦ ⟨u (e y), huK _ (hball hy), rfl⟩) <| by
      have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < π + 1 + N ^ 2)).1 hE
      nlinarith [mul_nonneg pi_pos.le hIu0, mul_nonneg (sq_nonneg N) (sq_nonneg r),
        mul_nonneg (sq_nonneg N) hIu0, sq_nonneg r]
  -- Return to `u` along `L.symm`.
  have hcenter : ‖fderiv ℝ u z₀ stdComplexLineReal‖ ^ 2 ≤ N' ^ 2 * ‖fderiv ℝ v (e.symm z₀) 1‖ ^ 2 := by
    rw [hderiv, hone, ContinuousLinearEquiv.apply_symm_apply, ← mul_pow]
    gcongr
    simpa using (L.symm : V →L[ℝ] F).le_opNorm (L (fderiv ℝ u z₀ stdComplexLineReal))
  have hπ0 : 0 < π := pi_pos
  refine le_of_mul_le_mul_left ?_ hπ0
  have h7 : π * (7 + 8 * N ^ 2 / π) = 7 * π + 8 * N ^ 2 := by
    rw [mul_add, mul_div_cancel₀ _ hπ0.ne']
    ring
  calc π * (r ^ 2 * ‖fderiv ℝ u z₀ stdComplexLineReal‖ ^ 2)
      ≤ N' ^ 2 * (π * r ^ 2 * ‖fderiv ℝ v (e.symm z₀) 1‖ ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_left hcenter (by positivity : 0 ≤ π * r ^ 2)]
    _ ≤ N' ^ 2 * (7 * π * r ^ 2 + 8 * (N ^ 2 *
          ∫ y in ball z₀ r, ‖fderiv ℝ u y stdComplexLineReal‖ ^ 2)) := by
        gcongr
        exact hmv.trans (by gcongr)
    _ ≤ N' ^ 2 * ((7 * π + 8 * N ^ 2) *
          (r ^ 2 + ∫ y in ball z₀ r, ‖fderiv ℝ u y stdComplexLineReal‖ ^ 2)) := by
        gcongr N' ^ 2 * ?_
        nlinarith [mul_nonneg hπ0.le hIu0, mul_nonneg (sq_nonneg N) (sq_nonneg r)]
    _ = π * (N' ^ 2 * (7 + 8 * N ^ 2 / π) *
          (r ^ 2 + ∫ y in ball z₀ r, ‖fderiv ℝ u y stdComplexLineReal‖ ^ 2)) := by
        rw [← h7]
        ring

end Real

end JainFirst.Unconditional.Extraction.SmallEnergy
