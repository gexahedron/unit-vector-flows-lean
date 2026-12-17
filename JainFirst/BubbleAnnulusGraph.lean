module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Neck
public import TauCeti.Geometry.Symplectic.Floer.Graph
public import TauCeti.Geometry.Symplectic.Prod.Basic
public import TauCeti.Geometry.Symplectic.Complex.Line
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Topology.MetricSpace.Annulus
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Source-dependent neck oscillation through the actual graph

The graph of a source-dependent zero-Hamiltonian curve has a fixed smooth
almost complex structure. Its Dirichlet energy includes the source area. This
term is retained below; it tends to zero on shrinking bubble annuli.

The compact-image premise is local to the chart. Confinement and the selection
of complete bubble hierarchies are subsequent geometric obligations.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti
open scoped Real RealInnerProductSpace InnerProductSpace Topology

namespace JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The product symplectic form in the Euclidean graph norm. -/
def bubbleGraphForm (ω : SymplecticForm V) : SymplecticForm (WithLp 2 (ℂ × V)) :=
  (stdComplexSymplecticForm.prod ω).transport
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ V).symm.toLinearEquiv

/-- The fixed compatible reference on the Euclidean graph. -/
def bubbleGraphReference (J₀ : AlmostComplexStructure V) :
    AlmostComplexStructure (WithLp 2 (ℂ × V)) :=
  ((AlmostComplexStructure.ofComplexModule ℂ).prod J₀).transport
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ V).symm.toLinearEquiv

theorem bubbleGraphForm_apply (ω : SymplecticForm V) (v w : WithLp 2 (ℂ × V)) :
    bubbleGraphForm ω v w = stdComplexSymplecticForm v.fst w.fst + ω v.snd w.snd := by
  simp [bubbleGraphForm, SymplecticForm.prod_apply]

theorem bubbleGraphReference_apply (J₀ : AlmostComplexStructure V)
    (v : WithLp 2 (ℂ × V)) :
    bubbleGraphReference J₀ v = WithLp.toLp 2 (I * v.fst, J₀ v.snd) := by
  simp [bubbleGraphReference, AlmostComplexStructure.ofComplexModule_apply]

theorem bubbleGraphForm_reference {ω : SymplecticForm V} {J₀ : AlmostComplexStructure V}
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫) (v w : WithLp 2 (ℂ × V)) :
    bubbleGraphForm ω v (bubbleGraphReference J₀ w) = ⟪v, w⟫ := by
  rw [bubbleGraphReference_apply, bubbleGraphForm_apply]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, hg, WithLp.prod_inner_apply]
  congr 1
  simp [stdComplexSymplecticForm_apply, Complex.inner, Complex.mul_re, Complex.mul_im]
  ring

private theorem graphStructure_zero_norm_sq {J : ℂ × V → V →L[ℝ] V}
    (p v : WithLp 2 (ℂ × V)) :
    ‖TauCeti.Floer.graphStructure J 0 p v‖ ^ 2 = ‖v.fst‖ ^ 2 + ‖J p.ofLp v.snd‖ ^ 2 := by
  simp [TauCeti.Floer.graphStructure_apply, WithLp.prod_norm_sq_eq_of_L2]

/-- A uniform target operator bound at least one also bounds its diagonal graph
operator, in the Euclidean product norm. -/
theorem graphStructure_zero_norm_le {J : ℂ × V → V →L[ℝ] V}
    {p : WithLp 2 (ℂ × V)} {M : ℝ} (hM : 1 ≤ M) (hJ : ‖J p.ofLp‖ ≤ M) :
    ‖TauCeti.Floer.graphStructure J 0 p‖ ≤ M := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  apply ContinuousLinearMap.opNorm_le_bound _ hM0
  intro v
  have hv := (J p.ofLp).le_opNorm v.snd
  have hvs : ‖J p.ofLp v.snd‖ ≤ M * ‖v.snd‖ :=
    hv.trans (mul_le_mul_of_nonneg_right hJ (norm_nonneg _))
  have hsq : ‖J p.ofLp v.snd‖ ^ 2 ≤ (M * ‖v.snd‖) ^ 2 := by
    gcongr
  have hMsq : 0 ≤ M ^ 2 - 1 := by nlinarith
  have hf := mul_nonneg hMsq (sq_nonneg ‖v.fst‖)
  have hall : ‖TauCeti.Floer.graphStructure J 0 p v‖ ^ 2 ≤ (M * ‖v‖) ^ 2 := by
    rw [graphStructure_zero_norm_sq, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg _))
    two_ne_zero).mp hall

/-- Taming of the actual diagonal graph retains the same constant if it is at
most one. This restriction can always be arranged by decreasing the constant. -/
theorem bubbleGraphForm_tame {ω : SymplecticForm V} {J : ℂ × V → V →L[ℝ] V}
    {p : WithLp 2 (ℂ × V)} {c : ℝ} (hc : c ≤ 1)
    (htame : ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J p.ofLp v)) (v : WithLp 2 (ℂ × V)) :
    c * ‖v‖ ^ 2 ≤ bubbleGraphForm ω v (TauCeti.Floer.graphStructure J 0 p v) := by
  rw [bubbleGraphForm_apply, WithLp.prod_norm_sq_eq_of_L2]
  simp only [TauCeti.Floer.graphStructure_apply, Pi.zero_apply, zero_apply, sub_zero, add_zero,
    WithLp.toLp_fst, WithLp.toLp_snd]
  have hfirst : stdComplexSymplecticForm v.fst (I * v.fst) = ‖v.fst‖ ^ 2 := by
    simpa only [AlmostComplexStructure.ofComplexModule_apply, smul_eq_mul,
      Complex.normSq_eq_norm_sq] using
      stdComplexSymplecticForm_apply_ofComplexModule v.fst
  change c * (‖v.fst‖ ^ 2 + ‖v.snd‖ ^ 2) ≤
    stdComplexSymplecticForm v.fst (I * v.fst) + ω v.snd (J p.ofLp v.snd)
  simp only [hfirst]
  nlinarith [htame v.snd, mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg ‖v.fst‖)]

/-- The source term of the graph is precisely the Euclidean area of the
physical annulus. It cannot be dropped from a mean-value smallness premise. -/
theorem annulus_graphEnergy_eq_sourceArea_add_dirichlet
    {u : ℂ → V} {z₀ : ℂ} {a b : ℝ}
    (hu : ∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 1 u z) :
    (∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
      (1 + ‖fderiv ℝ u z 1‖ ^ 2)) =
      volume.real {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} +
        ∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ‖fderiv ℝ u z 1‖ ^ 2 := by
  have hSc := isCompact_setOf_le_norm_sub_le z₀ a b
  have hcont : ContinuousOn (fun z ↦ ‖fderiv ℝ u z 1‖ ^ 2)
      {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b} := by
    intro z hz
    exact ((((hu z hz).continuousAt_fderiv (by norm_num)).clm_apply
      (continuousAt_const (y := (1 : ℂ)))).norm.pow 2).continuousWithinAt
  rw [integral_add (integrableOn_const hSc.measure_ne_top) (hcont.integrableOn_compact hSc),
    setIntegral_const]
  simp

variable [FiniteDimensional ℝ V]

/-- **Finite source-dependent annulus oscillation.** On an actual chart-confined
zero-Hamiltonian neck, the image diameter in its middle is bounded by the square
root of target Dirichlet energy plus source area. The source-dependent field is
fixed on the product, so the small-energy threshold is uniform over all maps.
-/
theorem exists_sourceDependent_annulus_oscillation
    {ω : SymplecticForm V} {J₀ : AlmostComplexStructure V}
    (hg : ∀ v w, ω v (J₀ w) = ⟪v, w⟫)
    {J : ℂ × V → V →L[ℝ] V} {W : Set (ℂ × V)} {D : Set ℂ} {K : Set V}
    (hW : IsOpen W) (hJ : ContDiffOn ℝ 2 J W)
    (hD : IsCompact D) (hK : IsCompact K) (hDKW : D ×ˢ K ⊆ W)
    (hJsq : ∀ z ∈ D, ∀ x ∈ K, ∀ v, J (z, x) (J (z, x) v) = -v) :
    ∃ δ > 0, ∀ ⦃u : ℂ → V⦄ ⦃z₀ : ℂ⦄ ⦃a b c M : ℝ⦄,
      0 < a → 0 < c → c ≤ 1 → 1 ≤ M →
      (∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ContDiffAt ℝ 3 u z) →
      (∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
        fderiv ℝ u z I = J (z, u z) (fderiv ℝ u z 1)) →
      (∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ∀ v,
        c * ‖v‖ ^ 2 ≤ ω v (J (z, u z) v)) →
      (∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ‖J (z, u z)‖ ≤ M) →
      (∀ z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, z ∈ D ∧ u z ∈ K) →
      (∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
        (1 + ‖fderiv ℝ u z 1‖ ^ 2)) < δ →
      ∀ ⦃r₁ r₂ : ℝ⦄, 2 * a ≤ r₁ → 3 * r₂ ≤ 2 * b →
      ∀ w₁ ∈ {w : ℂ | r₁ ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ r₂},
      ∀ w₂ ∈ {w : ℂ | r₁ ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ r₂},
        ‖u w₁ - u w₂‖ ≤ (1 + M) * (2 * π + (1 + M) ^ 2 / c) *
          √(32 * (∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
            (1 + ‖fderiv ℝ u z 1‖ ^ 2)) / π) *
          ((2 * a / r₁) ^ (c / (1 + M) ^ 2) + (3 * r₂ / (2 * b)) ^ (c / (1 + M) ^ 2)) := by
  let Q : Set (WithLp 2 (ℂ × V)) := WithLp.ofLp ⁻¹' (D ×ˢ K)
  have hQ : IsCompact Q :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ V).toHomeomorph.isCompact_preimage.2
      (hD.prod hK)
  obtain ⟨δ, hδ, hneck⟩ := (bubbleGraphForm ω).exists_pos_forall_norm_sub_le_annulus
    (J₀ := bubbleGraphReference J₀) (bubbleGraphForm_reference hg)
    (hW.preimage (WithLp.prod_continuous_ofLp 2 ℂ V))
    (TauCeti.Floer.contDiffOn_graphStructure hJ contDiffOn_const) hQ
    (preimage_mono hDKW)
    (fun p hp v ↦ TauCeti.Floer.graphStructure_graphStructure (hJsq _ hp.1 _ hp.2) v)
  refine ⟨δ, hδ, ?_⟩
  intro u z₀ a b c M ha hc hc1 hM hu hcr htame hJM huK hE r₁ r₂ h₁ h₂ w₁ hw₁ w₂ hw₂
  let U : ℂ → WithLp 2 (ℂ × V) := fun z ↦ WithLp.toLp 2 (z, u z)
  have hdiff (z : ℂ) (hz : z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}) :
      DifferentiableAt ℝ u z := (hu z hz).differentiableAt (by norm_num)
  have hnorm (z : ℂ) (hz : z ∈ {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}) :
      ‖fderiv ℝ U z 1‖ ^ 2 = 1 + ‖fderiv ℝ u z 1‖ ^ 2 := by
    rw [fderiv_toLp_prodMk_apply differentiableAt_fun_id (hdiff z hz),
      WithLp.prod_norm_sq_eq_of_L2]
    simp
  have hint : (∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b}, ‖fderiv ℝ U z 1‖ ^ 2) =
      ∫ z in {z : ℂ | a ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ b},
        (1 + ‖fderiv ℝ u z 1‖ ^ 2) :=
    setIntegral_congr_fun (isCompact_setOf_le_norm_sub_le z₀ a b).measurableSet hnorm
  have h := hneck (u := U) ha hc
    (fun z hz ↦ WithLp.contDiff_toLp.contDiffAt.comp z ((contDiffAt_id).prodMk (hu z hz)))
    (fun z hz ↦ (TauCeti.Floer.fderiv_toLp_prodMk_I_eq_graphStructure_iff
      (X := 0) (hdiff z hz)).2 (by simpa using hcr z hz))
    (fun z hz ↦ bubbleGraphForm_tame hc1 (htame z hz))
    (fun z hz ↦ graphStructure_zero_norm_le hM (hJM z hz)) huK
    (by rwa [hint]) h₁ h₂ w₁ hw₁ w₂ hw₂
  rw [hint] at h
  exact (WithLp.norm_snd_le (x := U w₁ - U w₂)).trans h

end JainFirst.StripCompactness
