module

public import JainFirst.Unconditional.StageCollarSobolev.UnaryData
public import JainFirst.Floer.V4.PolygonCharts.ConformalEndAreaChange
import all JainFirst.Floer.V4.PolygonCharts.ConformalEndEnergy
import all JainFirst.Floer.UnaryStripTransport

/-! Exact normalization on the two prescribed end charts of the
actual retained unary polygon. -/

@[expose] public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.StageCollarSobolev

open Floer Floer.UnaryStrip Floer.V4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000

theorem unaryEndChart_original_source_frame (d : PolygonDomain 1) (i : Fin 2)
    {p : ℝ × ℝ} (hp : p ∈ interior (endHalfStrip (decide (i = 0)))) :
    originalUnarySourceFrame d ((unaryEndChart d i).toFun p) =
      fderiv ℝ (unaryEndChart d i).toFun p := by
  let c : ℝ × ℝ := (endOffset i, 0)
  let q := p + c
  have hq : q ∈ openStrip := by
    change p.2 + 0 ∈ Ioo (0 : ℝ) 1
    rw [add_zero]
    exact ((mem_interior_endHalfStrip_iff _ _).1 hp).2
  have he (v : ℝ × ℝ) : (unaryEndChart d i).toFun v = unaryFullStripChart d (v + c) := by
    rw [unaryEndChart_apply, canonicalEndChart_apply]
    change (normalizeUnaryDomain d).toFun (fullStripChart (v.1 + endOffset i, v.2)) =
      (normalizeUnaryDomain d).toFun (fullStripChart (v.1 + endOffset i, v.2 + 0))
    rw [add_zero]
  have hF := (unaryFullStripChart_differentiableAt d hq).hasFDerivAt
  have hT := (hasFDerivAt_id (𝕜 := ℝ) p).add_const c
  have hD : fderiv ℝ (unaryEndChart d i).toFun p =
      fderiv ℝ (unaryFullStripChart d) q := by
    rw [show (unaryEndChart d i).toFun = unaryFullStripChart d ∘ (fun u ↦ u + c)
      from funext he]
    simpa only [id_eq, ContinuousLinearMap.comp_id] using (hF.comp p hT).fderiv
  rw [he, originalUnarySourceFrame_pullback d (Ioo_subset_Icc_self hq), hD]
  exact fderivWithin_of_mem_nhds
    (Filter.mem_of_superset ((isOpen_Ioo.preimage (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))).mem_nhds hq) (fun _ hz ↦ Ioo_subset_Icc_self hz))

theorem unaryEndChart_original_density (d : PolygonDomain 1) (i : Fin 2)
    {p : ℝ × ℝ} (hp : p ∈ interior (endHalfStrip (decide (i = 0)))) :
    originalUnaryAreaDensity d ((unaryEndChart d i).toFun p) *
      ENNReal.ofReal (‖fderiv ℝ (unaryEndChart d i).toFun p (1, 0)‖ ^ 2) = 1 := by
  let q := (p.1 + endOffset i, p.2)
  have hq : q ∈ openStrip := ((mem_interior_endHalfStrip_iff _ _).1 hp).2
  let z := unaryFullStripChart d q
  have hz : z ∈ d.surface := (unaryFullStripChart_bijOn d).mapsTo (Ioo_subset_Icc_self hq)
  have he : (unaryEndChart d i).toFun p = z := by
    rw [unaryEndChart_apply, canonicalEndChart_apply]
    rfl
  rw [← unaryEndChart_original_source_frame d i hp, he]
  let A := originalUnarySourceFrame d z
  let B := fderiv ℝ (unaryStripCoordinate d) z
  let L := Complex.equivRealProdCLM.toContinuousLinearMap
  let N := Complex.equivRealProdCLM.symm.toContinuousLinearMap
  have hF : A = fderiv ℝ (unaryFullStripChart d) q := by
    change originalUnarySourceFrame d (unaryFullStripChart d q) = _
    rw [originalUnarySourceFrame_pullback d (Ioo_subset_Icc_self hq)]
    exact fderivWithin_of_mem_nhds
      (Filter.mem_of_superset ((isOpen_Ioo.preimage (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))).mem_nhds hq) (fun _ h ↦ Ioo_subset_Icc_self h))
  have hA : (A.comp L).det = ‖A (1, 0)‖ ^ 2 := by
    have hc : A (0, 1) = Complex.I * A (1, 0) := by
      rw [hF]
      exact unaryFullStripChart_conformal d hq
    rw [stripConformalDerivative_complex hc, det_complexSourceMultiplier, Complex.sq_norm]
  obtain ⟨hleft,_⟩ := unarySourceFrame_inverse_pair d hz
  have hmul : (N.comp B).comp (A.comp L) = ContinuousLinearMap.id ℝ ℂ := by
    ext x
    have hl := DFunLike.congr_fun hleft (L x)
    change N (B (A (L x))) = x
    change B (A (L x)) = L x at hl
    rw [hl]
    exact Complex.equivRealProdCLM.symm_apply_apply x
  have hdet := congrArg ContinuousLinearMap.det hmul
  change LinearMap.det ((N.comp B).toLinearMap.comp (A.comp L).toLinearMap) = _ at hdet
  rw [LinearMap.det_comp] at hdet
  change (N.comp B).det * (A.comp L).det = (ContinuousLinearMap.id ℝ ℂ).det at hdet
  rw [hA, show (ContinuousLinearMap.id ℝ ℂ).det = 1 from LinearMap.det_id] at hdet
  change ENNReal.ofReal |(fderiv ℝ (originalUnaryComplexCoordinate d) z).det| *
    ENNReal.ofReal (‖A (1, 0)‖ ^ 2) = 1
  rw [unaryComplexInverse_derivative d hz, ← ENNReal.ofReal_mul (abs_nonneg _)]
  change ENNReal.ofReal (|(N.comp B).det| * ‖A (1, 0)‖ ^ 2) = 1
  have hc : |(N.comp B).det| * ‖A (1, 0)‖ ^ 2 = 1 := by
    simpa only [abs_mul, abs_of_nonneg (sq_nonneg ‖A (1, 0)‖), abs_one] using
      congrArg abs hdet
  rw [hc, ENNReal.ofReal_one]

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {d : PolygonDomain 1}

/-- Valid cylindrical normalization for the caller's literal native
perturbation, when its charts are the original unary strip charts. -/
theorem originalUnarySobolevData_cylindrical (D : NativeInterface.Perturbation (form := form) d)
    (hD : ∀ i, (D.endChart i).toFun = (unaryEndChart d i).toFun) (δ : ℝ) :
    NativeInterface.CylindricalOnEnds D (originalUnarySobolevData d δ) δ := by
  intro i p hp
  dsimp only
  rw [hD i]
  refine ⟨?_, ?_, unaryEndChart_original_density d i hp,
    unaryCollarWeight_on_actual_end d δ i (interior_subset hp)⟩
  · exact DFunLike.congr_fun (unaryEndChart_original_source_frame d i hp) (1, 0)
  · exact DFunLike.congr_fun (unaryEndChart_original_source_frame d i hp) (0, 1)

end JainFirst.Unconditional.StageCollarSobolev

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.originalUnarySobolevData_cylindrical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.originalUnarySobolevData_cylindrical
