module

public import JainFirst.Floer.V4.PolygonCharts.ConformalEndAreaChange
public import JainFirst.NativeInterface.V2.PolygonCompactEndCore
public import JainFirst.DiscBoundaryExpansionEmbedding
import all JainFirst.Floer.Cards.ClassInvariantEnds
import all Mathlib.Analysis.Complex.Basic

/-! Integrability of the original polygon area is equivalent to integrability on its actual conformal source ends. -/

public noncomputable section

open Complex Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

theorem integrableOn_stripConformal_iff {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {f : ℝ × ℝ → ℂ} (hf : ∀ q ∈ U, DifferentiableAt ℝ f q)
    (hconf : ∀ q ∈ U, fderiv ℝ f q (0,1) = Complex.I * fderiv ℝ f q (1,0))
    (hinj : InjOn f U) (g : ℂ → ℝ) :
    IntegrableOn g (f '' U) ↔
      IntegrableOn (fun q ↦ Complex.normSq (fderiv ℝ f q (1,0)) * g (f q)) U := by
  let L := Complex.equivRealProdCLM
  let V := L ⁻¹' U
  let F := f ∘ L
  let a (z : ℂ) := fderiv ℝ f (L z) (1,0)
  let D (z : ℂ) := ((a z • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)
  have hV : MeasurableSet V := hU.measurableSet.preimage L.continuous.measurable
  have hF (z : ℂ) (hz : z ∈ V) : HasFDerivWithinAt F (D z) V z := by
    have hd := (hf (L z) hz).hasFDerivAt.comp z L.hasFDerivAt
    rw [stripConformalDerivative_complex (hconf (L z) hz)] at hd
    exact hd.hasFDerivWithinAt
  have hFinj : InjOn F V := fun x hx y hy h ↦ L.injective (hinj hx hy h)
  have hImage : F '' V = f '' U := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨L z,hz,rfl⟩
    · rintro ⟨q,hq,rfl⟩
      refine ⟨L.symm q,?_,?_⟩
      · simpa only [V,mem_preimage,L.apply_symm_apply] using hq
      · simp only [F,Function.comp_apply,L.apply_symm_apply]
  have hDet (z : ℂ) : (D z).det = Complex.normSq (a z) := by
    rw [ContinuousLinearMap.det]
    change ((a z • LinearMap.id).restrictScalars ℝ).det = _
    rw [LinearMap.det_restrictScalars_eq_normSq,LinearMap.det_smul,LinearMap.det_id]
    simp only [Module.finrank_self,pow_one,mul_one]
  have hmp : MeasurePreserving L := Complex.volume_preserving_equiv_real_prod
  have hm : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  rw [← hImage, ← hmp.integrableOn_comp_preimage hm]
  simpa only [hDet, abs_of_nonneg (Complex.normSq_nonneg _),smul_eq_mul,Function.comp_def,a,F,V] using
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hV hF hFinj g)

open NativeInterface.V2

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {d : PolygonDomain n} {form : SmoothTwoForm I M}

theorem PolygonData.integrableEnergy_of_core_and_ends (Q : PolygonData d form) (u : ℂ → M)
    (hCore : ∀ K : Set ℂ, IsCompact K → K ⊆ d.surface → IntegrableOn (Q.energyDensity u) (K ∩ openDisc))
    (hEnd : ∀ i : Fin (n+1),
      let e := (Q.endChart i).toFun
      IntegrableOn (fun q : ℝ × ℝ ↦ form.eval₂ (u (e q))
        (Q.derivative u (e q) (fderiv ℝ e q (1,0)))
        (Q.derivative u (e q) (fderiv ℝ e q (0,1))))
        (interior (endHalfStrip (decide (i = 0))))) :
    IntegrableOn (Q.energyDensity u) openDisc := by
  let e (i : Fin (n+1)) := Q.endChart i
  let U (i : Fin (n+1)) := interior (endHalfStrip (decide (i = 0)))
  let N (i : Fin (n+1)) := (e i).toFun '' U i
  have hImg (i : Fin (n+1)) : IntegrableOn (Q.energyDensity u) (N i) := by
    apply (integrableOn_stripConformal_iff isOpen_interior
      (fun q hq ↦ ((e i).smooth.contDiffAt (mem_interior_iff_mem_nhds.1 hq)).differentiableAt (by simp))
      (e i).conformal ((e i).inj.mono interior_subset) _).2
    refine (hEnd i).congr_fun (fun q hq ↦ ?_) isOpen_interior.measurableSet
    change form.eval₂ (u ((e i).toFun q))
      (Q.derivative u ((e i).toFun q) (fderiv ℝ (e i).toFun q (1,0)))
      (Q.derivative u ((e i).toFun q) (fderiv ℝ (e i).toFun q (0,1))) = _
    rw [(e i).conformal q hq]
    exact Q.energyDensity_conformalDirection u ((e i).toFun q) (fderiv ℝ (e i).toFun q (1,0))
  obtain ⟨K,hK,hKd,hCover⟩ := exists_compact_core_of_stripEnds d e 0 le_rfl
  have hUn : IntegrableOn (Q.energyDensity u) (⋃ i, N i) := by
    simpa using (integrableOn_finset_iUnion.2 (fun i (_ : i ∈ (Finset.univ : Finset (Fin (n+1)))) ↦ hImg i))
  apply ((hCore K hK hKd).union hUn).mono_set
  intro z hz
  by_cases hk : z ∈ K
  · exact Or.inl ⟨hk,hz⟩
  · obtain ⟨i,q,hq,hs,hz'⟩ := hCover z (DiscBoundaryExpansion.openDisc_subset_surface d hz) hk
    have hn (h : q.2 = 0 ∨ q.2 = 1) : False := by
      have hb := (e i).boundary q hq h
      rw [hz'] at hb
      exact (mem_ball.1 hz).ne (mem_sphere.1 hb)
    have hTime : q.2 ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hq.2.1 (fun h ↦ hn (Or.inl h.symm)),
      lt_of_le_of_ne hq.2.2 (fun h ↦ hn (Or.inr h))⟩
    have hSigned : if i = 0 then q.1 < 0 else 0 < q.1 := by simpa only [neg_zero] using hs
    have hd : q ∈ U i := (mem_interior_endHalfStrip_iff _ _).2 ⟨by simpa using hSigned,hTime⟩
    exact Or.inr (mem_iUnion_of_mem i ⟨q,hd,hz'⟩)

end JainFirst.Floer
