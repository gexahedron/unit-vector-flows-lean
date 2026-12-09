module

public import JainFirst.NativeInterface.PolygonEndJet
public import JainFirst.NativeInterface.PolygonRectangleMorrey
import all JainFirst.Floer.Cards.ClassInvariantEnds
import all TauCeti.Analysis.Sobolev.Strip.Jet

/-! The value in an actual polygon collar is controlled by its original
weighted jet and decays uniformly across the closed transverse interval. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface

open Floer Floer.StripLikeEnd TauCeti.StripSobolev

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : Domain n} {i : Fin (n + 1)}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The two real strip coordinates of the weighted native end jet. -/
def polygonEndPairJet (δ : ℝ) (f : ℝ × ℝ → V) (z : ℝ × ℝ) : V × V × V :=
  Real.exp (δ * |z.1|) • jet f z

theorem polygonEndJet_eq_pair (a : StripLikeEnd d i) (δ : ℝ) (ξ : ℂ → V)
    (hξ : DifferentiableOn ℝ ξ d.surface) {z : ℂ} (hz : z ∈ coordinateInterior i) :
    polygonEndJet δ (ξ ∘ a.complexFun) z =
      polygonEndPairJet δ (ξ ∘ a.toFun) (Complex.equivRealProdCLM z) := by
  have hp := (mem_coordinateInterior_iff z).1 hz
  have hf := hξ.comp (a.smooth.differentiableOn (by simp)) a.mapsTo_surface
  have hg := hf.differentiableAt (mem_interior_iff_mem_nhds.1 hp)
  have hD := (hg.hasFDerivAt.comp z Complex.equivRealProdCLM.hasFDerivAt).fderiv
  change fderiv ℝ (ξ ∘ a.complexFun) z =
    (fderiv ℝ (ξ ∘ a.toFun) (Complex.equivRealProdCLM z)).comp
      Complex.equivRealProdCLM.toContinuousLinearMap at hD
  simp only [polygonEndJet, polygonEndPairJet, jet, hD, ContinuousLinearMap.comp_apply]
  rfl

theorem eLpNorm_polygonEndPairJet_le (D : Perturbation (form := form) d)
    {S : SobolevData} (hS : S.Valid d) {δ : ℝ} (hC : CylindricalOnEnds D S δ)
    (i : Fin (n + 1)) {ξ : ℂ → V} (hξ : ContDiffOn ℝ 1 ξ d.surface)
    (p : ℝ≥0∞) (hMeas : AEStronglyMeasurable (weightedJet S d ξ) S.measure) :
    eLpNorm (polygonEndPairJet δ (ξ ∘ (D.endChart i).toFun)) p
      (volume.restrict (interior (endHalfStrip (decide (i = 0))))) ≤
    eLpNorm (weightedJet S d ξ) p S.measure := by
  let a := D.endChart i
  let U := interior (endHalfStrip (decide (i = 0)))
  have hU : Complex.measurableEquivRealProd ⁻¹' U = coordinateInterior i := by
    ext z
    exact (mem_coordinateInterior_iff z).symm
  have hmp := Complex.volume_preserving_equiv_real_prod.restrict_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding U
  rw [hU] at hmp
  have hsm : ContDiffOn ℝ 1 (ξ ∘ a.toFun) U :=
    (hξ.comp (a.smooth.of_le (by simp)) a.mapsTo_surface).mono interior_subset
  have hj : ContinuousOn (jet (ξ ∘ a.toFun)) U := by
    have hd := hsm.continuousOn_fderiv_of_isOpen isOpen_interior le_rfl
    exact hsm.continuousOn.prodMk
      ((hd.clm_apply (continuousOn_const (c := (1, 0)))).prodMk
        (hd.clm_apply (continuousOn_const (c := (0, 1)))))
  have hweight : Continuous (fun z : ℝ × ℝ ↦ Real.exp (δ * |z.1|)) := by fun_prop
  have hread : AEStronglyMeasurable (polygonEndPairJet δ (ξ ∘ a.toFun)) (volume.restrict U) :=
    (hweight.continuousOn.smul hj).aestronglyMeasurable isOpen_interior.measurableSet
  change eLpNorm (polygonEndPairJet δ (ξ ∘ a.toFun)) p (volume.restrict U) ≤ _
  rw [← eLpNorm_comp_measurePreserving hread hmp]
  have heq : (polygonEndPairJet δ (ξ ∘ a.toFun) ∘ Complex.measurableEquivRealProd)
      =ᵐ[volume.restrict (coordinateInterior i)] polygonEndJet δ (ξ ∘ a.complexFun) := by
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with z hz
    exact (polygonEndJet_eq_pair a δ ξ (hξ.differentiableOn one_ne_zero) hz).symm
  rw [eLpNorm_congr_ae heq, ← eLpNorm_weightedJet_end_eq D hS hC i
    (hξ.differentiableOn one_ne_zero) p hMeas.restrict]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

variable [CompleteSpace V]

/-- The actual end values have a uniform bound with the declared weight.
It holds for every smooth displacement carrying the specified raw jet. -/
theorem exists_enorm_le_polygonEnd_weightedJet (D : Perturbation (form := form) d)
    {S : SobolevData} (hS : S.Valid d) {δ : ℝ} (hδ : 0 ≤ δ) (hC : CylindricalOnEnds D S δ)
    {p : ℝ≥0} (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ (i : Fin (n + 1)) {ξ : ℂ → V},
      ContDiffOn ℝ 1 ξ d.surface →
      AEStronglyMeasurable (weightedJet S d ξ) S.measure →
      ∀ (s t : ℝ), (if i = 0 then s ≤ -1 else 1 ≤ s) → t ∈ Icc (0 : ℝ) 1 →
        ‖ξ ((D.endChart i).toFun (s, t))‖ₑ ≤
          C * ENNReal.ofReal (Real.exp (-δ * (|s| - 1))) * eLpNorm (weightedJet S d ξ) p S.measure := by
  obtain ⟨C, hCm⟩ := exists_enorm_le_rectangle_eLpNorm_jet (V := V) hp
  refine ⟨C, fun i {ξ} hξ hM s t hs ht ↦ ?_⟩
  let a := D.endChart i
  let f := ξ ∘ a.toFun
  let U := interior (endHalfStrip (decide (i = 0)))
  let Ω := Ioo (s - 1) (s + 1) ×ˢ Ioo (0 : ℝ) 1
  let K := Icc (s - 1) (s + 1) ×ˢ Icc (0 : ℝ) 1
  have hK : K ⊆ endHalfStrip (decide (i = 0)) := by
    intro q hq
    by_cases hi : i = 0
    · simp [hi] at hs
      exact ⟨by simpa [endHalfStrip, hi] using (show q.1 ≤ 0 by linarith [hq.1.2]), hq.2⟩
    · simp [hi] at hs
      exact ⟨by simpa [endHalfStrip, hi] using (show 0 ≤ q.1 by linarith [hq.1.1]), hq.2⟩
  have hΩo : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
  have hΩK : Ω ⊆ K := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hΩU : Ω ⊆ U := interior_maximal (hΩK.trans hK) hΩo
  have hf : ContDiffOn ℝ 1 f (endHalfStrip (decide (i = 0))) :=
    hξ.comp (a.smooth.of_le (by simp)) a.mapsTo_surface
  have hfΩ := hf.mono (hΩK.trans hK)
  have hj : ContinuousOn (jet f) Ω := by
    have hd := hfΩ.continuousOn_fderiv_of_isOpen hΩo le_rfl
    exact hfΩ.continuousOn.prodMk
      ((hd.clm_apply (continuousOn_const (c := (1, 0)))).prodMk
        (hd.clm_apply (continuousOn_const (c := (0, 1)))))
  let c := Real.exp (-δ * (|s| - 1))
  have hnorm : ∀ᵐ q ∂(volume.restrict Ω), ‖jet f q‖ ≤ c * ‖polygonEndPairJet δ f q‖ := by
    filter_upwards [ae_restrict_mem hΩo.measurableSet] with q hq
    have hr : |s| - 1 ≤ |q.1| := by
      have hd : |s - q.1| ≤ 1 := abs_le.2 ⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩
      have h := abs_add_le (s - q.1) q.1
      rw [sub_add_cancel] at h
      linarith
    rw [polygonEndPairJet, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      ‖jet f q‖ = 1 * ‖jet f q‖ := (one_mul _).symm
      _ ≤ (c * Real.exp (δ * |q.1|)) * ‖jet f q‖ := by
        rw [show c * Real.exp (δ * |q.1|) = Real.exp (δ * (|q.1| - (|s| - 1))) by
          rw [← Real.exp_add]
          congr 1
          ring]
        exact mul_le_mul_of_nonneg_right
          (Real.one_le_exp (mul_nonneg hδ (sub_nonneg.2 hr))) (norm_nonneg _)
      _ = _ := mul_assoc _ _ _
  have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (hj.aestronglyMeasurable hΩo.measurableSet) hnorm (p : ℝ≥0∞)
  have hEnd := eLpNorm_polygonEndPairJet_le D hS hC i hξ p hM
  have hpart := (eLpNorm_mono_measure (polygonEndPairJet δ f)
    (Measure.restrict_mono hΩU (le_refl (volume : Measure (ℝ × ℝ))))).trans hEnd
  calc
    ‖ξ (a.toFun (s, t))‖ₑ ≤ C * eLpNorm (jet f) p (volume.restrict Ω) :=
      hCm s hfΩ (hf.continuousOn.mono hK) t ht
    _ ≤ C * (ENNReal.ofReal c * eLpNorm (weightedJet S d ξ) p S.measure) :=
      mul_le_mul_right (he.trans (mul_le_mul_right hpart _)) _
    _ = _ := (mul_assoc _ _ _).symm

end JainFirst.NativeInterface
