module

public import JainFirst.UniformHigherJetReflection
import TauCeti.Analysis.Sobolev.Local.SobolevEmbedding
import TauCeti.Analysis.Sobolev.Local.Morrey.Higher
import TauCeti.Analysis.Sobolev.Local.Morrey.HalfDisc
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Quantitative pointwise jets from uniform Sobolev bounds

Interior Sobolev bounds control classical jets on a fixed compact set. Higher
reflection gives the corresponding result for within jets on upper-half windows,
including their real edge. The compact set is fixed before the derivative order.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology ContDiff

namespace TauCeti

private theorem eLpNormWkp_one_iteratedFDeriv_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {p : ℝ≥0∞} {Ω : Opens ℂ} {f : ℂ → F} (k : ℕ)
    (hf : ContDiffOn ℝ (k + 1) f Ω) :
    eLpNormWkp p Ω 1 (iteratedFDeriv ℝ k f) ≤ eLpNormWkp p Ω (k + 1) f := by
  induction k generalizing F f with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp]
    change eLpNormWkp p Ω 1 (fun z =>
      (continuousMultilinearCurryFin0 ℝ ℂ F).symm (f z)) ≤ eLpNormWkp p Ω 1 f
    rw [eLpNormWkp_linearIsometryEquiv_comp]
  | succ k ih =>
    have heq : iteratedFDeriv ℝ (k + 1) f =
        (continuousMultilinearCurryRightEquiv' ℝ k ℂ F).symm ∘
          iteratedFDeriv ℝ k (fderiv ℝ f) := funext fun _ =>
      iteratedFDeriv_succ_eq_comp_right
    rw [heq]
    have hn := eLpNormWkp_linearIsometryEquiv_comp
      (p := p) (U := (Ω : Set ℂ)) (k := 1)
      (continuousMultilinearCurryRightEquiv' ℝ k ℂ F).symm
      (iteratedFDeriv ℝ k (fderiv ℝ f))
    change eLpNormWkp p Ω 1 (fun z =>
      (continuousMultilinearCurryRightEquiv' ℝ k ℂ F).symm
        (iteratedFDeriv ℝ k (fderiv ℝ f) z)) ≤ _
    rw [hn]
    exact (ih (hf.fderiv_of_isOpen Ω.isOpen (by exact_mod_cast le_rfl))).trans
      (eLpNormWkp_le_eLpNormWkp_succ_of_hasWeakFDerivOn
        ((hf.of_le (by norm_cast; omega)).hasWeakFDerivOn_fderiv))

private theorem finiteDimensional_multilinear
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (k : ℕ) :
    FiniteDimensional ℝ (ℂ [×k]→L[ℝ] F) := by
  induction k with
  | zero => exact (continuousMultilinearCurryFin0 ℝ ℂ F).symm.toLinearEquiv.finiteDimensional
  | succ k ih => exact (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (k + 1) => ℂ) F).symm.toLinearEquiv.finiteDimensional

/-- On a compact subset of an open planar domain, the order-`k` classical jet is
bounded pointwise by a fixed multiple of the `W^{k+1,p}` norm, for `p > 2`. -/
theorem exists_eNorm_iteratedFDeriv_le_mul_eLpNormWkp
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {p : ℝ≥0∞} (hp : 2 < p) (k : ℕ) {Ω : Opens ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C : ℝ≥0, ∀ f : ℂ → F, ContDiffOn ℝ (k + 1) f Ω →
      ∀ z ∈ K, ‖iteratedFDeriv ℝ k f z‖ₑ ≤ C * eLpNormWkp p Ω (k + 1) f := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  obtain ⟨W, hKW, hWΩ, hWc⟩ := Opens.exists_between_and_isCompact_closure hK hKΩ
  let : FiniteDimensional ℝ (ℂ [×k]→L[ℝ] F) := finiteDimensional_multilinear k
  obtain ⟨C, hC⟩ := exists_eLpNorm_top_le_mul_eLpNormWkp_one
    (F := ContinuousMultilinearMap ℝ (fun _ : Fin k => ℂ) F) hp hWc hWΩ
  refine ⟨C, fun f hf z hz => ?_⟩
  have hc : ContinuousOn (iteratedFDeriv ℝ k f) W :=
    (ContinuousOn.continuousOn_iteratedFDeriv hf Ω.isOpen
      (by exact_mod_cast Nat.le_succ k)).mono (subset_closure.trans hWΩ)
  have hm : AEStronglyMeasurable (iteratedFDeriv ℝ k f)
      (volume.restrict (W : Set ℂ)) := hc.aestronglyMeasurable W.isOpen.measurableSet
  have ha : ∀ᵐ y ∂volume.restrict (W : Set ℂ),
      ‖iteratedFDeriv ℝ k f y‖ₑ ≤ C * eLpNormWkp p Ω (k + 1) f := by
    have hb : ∀ᵐ y ∂volume.restrict (W : Set ℂ),
        ‖iteratedFDeriv ℝ k f y‖ₑ ≤
          eLpNorm (iteratedFDeriv ℝ k f) ⊤ (volume.restrict (W : Set ℂ)) := by
      rw [eLpNorm_exponent_top hm]
      exact eNorm_ae_le_eLpNormEssSup _ _
    exact hb.mono fun y hy => hy.trans ((hC _).trans
      (mul_le_mul_right (eLpNormWkp_one_iteratedFDeriv_le k hf) _))
  exact hc.eNorm.le_of_ae_le W.isOpen continuousOn_const ha z (hKW hz)

/-- A uniform Sobolev bound controls the canonical within jets on a fixed compact
upper-half window, including the real edge. Only continuity of the chosen representative
is required. Two extra weak derivatives suffice for every order `k`. -/
theorem exists_bound_iteratedFDerivWithin_of_eLpNormWkp_le_halfPlane
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {p : ℝ≥0∞} (hp : 2 < p) (k : ℕ) {Ω : Opens ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (B : ℝ≥0) :
    ∃ C : ℝ, ∀ u : ℂ → F, ContinuousOn u ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) →
      eLpNormWkp p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (k + 2) u ≤ B →
      ∀ z ∈ K, ‖iteratedFDerivWithin ℝ k u ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) z‖ ≤ C := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have hcore := Ω.inter_setOf_im_nonneg_subset_reflectionCore
  obtain ⟨C, hC⟩ := exists_eNorm_iteratedFDeriv_le_mul_eLpNormWkp
    (F := F) hp k hK (hKΩ.trans hcore)
  let M : ℝ≥0 := (higherReflectionBound (k + 2) p).toNNReal * B
  refine ⟨(C * M : ℝ≥0), fun u hu hB z hz => ?_⟩
  let v := planarReflection (higherReflectionCoeff (k + 2)) u
  have hv : eLpNormWkp p Ω.reflectionCore (k + 2) v ≤ M := by
    refine (eLpNormWkp_planarReflection_higherReflectionCoeff_reflectionCore_le
      (one_le_two.trans hp.le) u).trans ?_
    dsimp only [M]
    rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (higherReflectionBound_ne_top _ _)]
    gcongr
  have hvw := memWkpLoc_of_eLpNormWkp_ne_top
    (ne_top_of_le_ne_top ENNReal.coe_ne_top hv)
  obtain ⟨g, hg, hvg⟩ := hvw.exists_contDiffOn_ae_eq hp
  have hug : u =ᵐ[volume.restrict ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im})] g :=
    (planarReflection_ae_eq_inter_setOf_im_nonneg _ u Ω).symm.trans
      (ae_restrict_of_ae_restrict_of_subset hcore hvg)
  have heq := Measure.eqOn_of_ae_eq hug hu (hg.continuousOn.mono hcore)
    (subset_closure_interior_inter_setOf_im_nonneg Ω.isOpen)
  have huniq : UniqueDiffOn ℝ ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) := by
    simpa only [inter_comm] using (uniqueDiffOn_setOfPred_le_im 0).inter Ω.isOpen
  rw [iteratedFDerivWithin_congr heq (hKΩ hz) k,
    iteratedFDerivWithin_eq_iteratedFDeriv huniq
      ((hg.contDiffAt (Ω.reflectionCore.isOpen.mem_nhds (hcore (hKΩ hz)))).of_le
        (by exact_mod_cast Nat.le_succ k)) (hKΩ hz)]
  have hgn : eLpNormWkp p Ω.reflectionCore (k + 1) g ≤ M := by
    rw [← eLpNormWkp_congr_ae hvg]
    exact (eLpNormWkp_mono_order (by omega)).trans hv
  have hbound := (hC g hg z hz).trans (mul_le_mul_right hgn _)
  rw [← ofReal_norm, ← ENNReal.coe_mul] at hbound
  exact ENNReal.ofReal_le_coe.1 hbound

end TauCeti
