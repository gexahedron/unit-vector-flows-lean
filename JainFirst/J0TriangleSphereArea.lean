module

public import JainFirst.J0RiemannSphereIntegration
public import JainFirst.J0TriangleTameness
public import JainFirst.RelativeAreaValues
public import JainFirst.HolomorphicDiscEnergyGap
public import JainFirst.Floer.DiscAnalysis
import all JainFirst.RelativeArea
import all JainFirst.RelativeAreaValues
import all JainFirst.TrineRelativeArea
import TauCeti.Geometry.Manifold.DeRham.Integration.Bijective

/-!
# The native sphere-area threshold for the product triangle

Top-degree de Rham exactness compares the planar integral on a native sphere with
integration over a smooth integral source cycle. The source cycle is normalized by
the checked round-sphere cycle of area `4π`. Naturality identifies the resulting
number with the relative area of an absolute ambient class. The factor-sphere
basis makes every such area a multiple of `4π`; positivity gives the sphere gap.
-/

public noncomputable section

open CategoryTheory Complex Filter Function HomologicalComplex Manifold MeasureTheory Metric
open Module Set TauCeti
open scoped BigOperators ContDiff Manifold Simplicial Topology TauCeti.ComplexManifold

namespace JainFirst.SphereAreaComparison

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "Cₘ" K:max X:max => SSet.chainComplex (smoothSingularSubcomplex K X : SSet) Zₘ

private theorem integration_add {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {n : ℕ} (φ ψ : RoughForm I M ℝ n)
    (hφ : IsSmoothForm I 0 φ) (hψ : IsSmoothForm I 0 ψ) (c : (Cₘ I M).X n) :
    integrationIntCochain (φ + ψ) c =
      integrationIntCochain φ c + integrationIntCochain ψ c := by
  simp [integrationIntCochain, Finsupp.linearCombination_apply, Finsupp.sum,
    SmoothSimplex.integral_add _ hφ hψ, smul_add, Finset.sum_add_distrib]

private theorem integration_smul {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] {n : ℕ} (φ : RoughForm I M ℝ n) (r : ℝ) (c : (Cₘ I M).X n) :
    integrationIntCochain (r • φ) c = r * integrationIntCochain φ c := by
  simp [integrationIntCochain, Finsupp.linearCombination_apply, Finsupp.sum,
    SmoothSimplex.integral_smul, Finset.mul_sum, smul_eq_mul, mul_left_comm]

private theorem integration_exact (α : SmoothForm Iℂ (OnePoint ℂ) ℝ 1)
    (z : (Cₘ Iℂ (OnePoint ℂ)).cycles 2) :
    integrationIntCochain (mextDeriv α.val) ((Cₘ Iℂ (OnePoint ℂ)).iCycles 2 z) = 0 := by
  rw [← d_comp_integrationIntCochain (α.isSmoothForm.of_le (by simp)),
    ModuleCat.comp_apply, moduleCat_d_iCycles_apply, map_zero]

private def sphereOrientation : Manifold.Orientation Iℂ (OnePoint ℂ) (Fin 2) :=
  (complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
    (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex))

private theorem integral_eq_cycle
    (z : (Cₘ Iℂ (OnePoint ℂ)).cycles 2)
    (hz : integrationIntCochain OnePoint.fubiniStudyForm.val
      ((Cₘ Iℂ (OnePoint ℂ)).iCycles 2 z) = 1)
    (φ : SmoothForm Iℂ (OnePoint ℂ) ℝ 2) :
    integralTopForm sphereOrientation φ.val =
      integrationIntCochain φ.val ((Cₘ Iℂ (OnePoint ℂ)).iCycles 2 z) := by
  let c := integralTopForm sphereOrientation φ.val
  let θ := φ + (-c) • OnePoint.fubiniStudyForm
  have hθ : θ.val = φ.val + (-c) • OnePoint.fubiniStudyForm.val := by
    rw [SmoothForm.add_toRoughForm, SmoothForm.smul_toRoughForm]
  have hint : integralTopForm sphereOrientation θ.val = 0 := by
    rw [hθ, integralTopForm_add_of_compactSpace sphereOrientation
      (φ.isSmoothForm.of_le (by simp))
      ((OnePoint.fubiniStudyForm.isSmoothForm.smul (-c)).of_le (by simp)),
      integralTopForm_smul]
    rw [show integralTopForm sphereOrientation OnePoint.fubiniStudyForm.val = 1 from
      OnePoint.integralTopForm_fubiniStudyForm]
    change c + -c * 1 = 0
    ring
  obtain ⟨α, -, hα⟩ := Submodule.mem_map.1 <|
    (exactCompactlySupportedForms_succ (I := Iℂ) (M := OnePoint ℂ) 1).le <|
      (mem_exactCompactlySupportedForms_iff_integralTopForm_eq_zero sphereOrientation
        ((mem_compactlySupportedForms _).2 (isClosed_tsupport _).isCompact)).2 hint
  have hzero := integration_exact α z
  rw [← mextDerivₗ_apply, hα, hθ, integration_add _ _
    (φ.isSmoothForm.of_le (by simp))
    ((OnePoint.fubiniStudyForm.isSmoothForm.smul (-c)).of_le (by simp)),
    integration_smul, hz] at hzero
  dsimp only [c] at hzero
  linarith

private theorem exists_normalized_cycle :
    ∃ z : (Cₘ Iℂ (OnePoint ℂ)).cycles 2,
      integrationIntCochain OnePoint.fubiniStudyForm.val
        ((Cₘ Iℂ (OnePoint ℂ)).iCycles 2 z) = 1 := by
  obtain ⟨z, -, hz⟩ := exists_smoothSphereCycle_area
  have hf : ContMDiff (𝓡 2) Iℂ ∞ roundRiemannSphere.symm :=
    roundRiemannSphere.symm.contMDiff.of_le (by simp)
  let G := SSet.chainComplexMap (smoothSingularSubcomplexMap roundRiemannSphere.symm hf) Zₘ
  let w := cyclesMap G 2 z
  have hinv : mpullback (𝓡 2) Iℂ roundRiemannSphere.symm
      ((4 * Real.pi : ℝ) • OnePoint.fubiniStudyForm.val) = sphereAreaForm.val := by
    rw [← SmoothForm.smul_toRoughForm, ← mpullback_roundRiemannSphere_sphereAreaForm,
      ← mpullback_comp (roundRiemannSphere.symm.mdifferentiable (by simp))
        (roundRiemannSphere.mdifferentiable (by simp)),
      show (roundRiemannSphere : OnePoint ℂ → UnitSphere) ∘ roundRiemannSphere.symm = id
        from funext roundRiemannSphere.apply_symm_apply, mpullback_id]
  refine ⟨w, mul_left_cancel₀ (show (4 * Real.pi : ℝ) ≠ 0 by positivity) ?_⟩
  rw [mul_one, ← integration_smul]
  change integrationIntCochain ((4 * Real.pi : ℝ) • OnePoint.fubiniStudyForm.val)
    ((Cₘ Iℂ (OnePoint ℂ)).iCycles 2 (cyclesMap G 2 z)) = _
  rw [moduleCat_iCycles_cyclesMap_apply, ← ModuleCat.comp_apply,
    integrationIntCochain_naturality hf, hinv]
  exact hz

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem affine_pullback (form : SmoothTwoForm I M)
    {u : OnePoint ℂ → M} (hu : ContMDiff Iℂ I ∞ u) (z : ℂ) :
    mpullback Iℂ I u form.val (z : OnePoint ℂ) ![(1 : ℂ), Complex.I] =
      boundaryAreaDensity form (fun w : ℂ ↦ u (w : OnePoint ℂ)) univ z := by
  have hd := mfderiv_comp z (hu.mdifferentiable (by simp) _)
    (OnePoint.hasMFDerivAt_coe z).mdifferentiableAt
  rw [(OnePoint.hasMFDerivAt_coe z).mfderiv] at hd
  change mfderiv Iℂ I (fun w : ℂ ↦ u (w : OnePoint ℂ)) z = _ at hd
  have hdq (q : ℂ) : mfderiv Iℂ I (fun w : ℂ ↦ u (w : OnePoint ℂ)) z q =
      mfderiv Iℂ I u (z : OnePoint ℂ) q := by
    exact DFunLike.congr_fun hd (show TangentSpace Iℂ z from q)
  calc
    _ = form.eval₂ (u (z : OnePoint ℂ))
        (mfderiv Iℂ I u (z : OnePoint ℂ) (1 : ℂ))
        (mfderiv Iℂ I u (z : OnePoint ℂ) Complex.I) := by
      rw [mpullback_apply, SmoothBundleForm.eval₂_apply]
      congr 1
      funext i
      fin_cases i <;> rfl
    _ = _ := by rw [boundaryAreaDensity, mfderivWithin_univ, hdq 1, hdq Complex.I]

private theorem integral_eq_affine_area (form : SmoothTwoForm I M)
    {u : OnePoint ℂ → M} (hu : ContMDiff Iℂ I ∞ u) :
    integralTopForm sphereOrientation (mpullback Iℂ I u form.val) =
      ∫ z : ℂ, boundaryAreaDensity form (fun w : ℂ ↦ u (w : OnePoint ℂ)) univ z := by
  have hi := (SmoothForm.mpullback u hu form).isSmoothForm.integrableTopForm
    (isClosed_tsupport _).isCompact Complex.basisOneI
  rw [SmoothForm.coe_mpullback] at hi
  unfold sphereOrientation
  rw [OnePoint.integralTopForm_eq_integral_apply_coe hi]
  exact integral_congr_ae (Eventually.of_forall (affine_pullback form hu))

end JainFirst.SphereAreaComparison

namespace JainFirst.Floer

open JainFirst.SphereAreaComparison

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- The native affine area of a product triangle sphere is a relative period of an
absolute integral ambient class. No holomorphicity is used in this comparison. -/
theorem triangleSphere_area_eq_absolute_relativeArea
    (u : HolomorphicSphere triangleProductStructure) :
    ∃ a : IntegralSecondHomology TrineProduct,
      u.area trineProductForm =
        trineRelativeArea ((trinePair.singularHomologyπ Zₘ 2).hom a) := by
  obtain ⟨z, hz⟩ := exists_normalized_cycle
  let a := ContinuousMap.singularHomologyMap ℤ 2 ⟨u.val, u.property.1.continuous⟩
    ((smoothSingularHomologyIso 𝓘(ℝ, ℂ) (OnePoint ℂ) Zₘ 2).hom
      (((smoothSingularSubcomplex 𝓘(ℝ, ℂ) (OnePoint ℂ) : SSet).chainComplex Zₘ).homologyπ 2 z))
  refine ⟨a, ?_⟩
  rw [HolomorphicSphere.area, ← integral_eq_affine_area trineProductForm u.property.1]
  have hperiod := relativeArea_singularHomologyπ_map_of_smooth_cycle
    contMDiff_trineLevel_val Topology.IsEmbedding.subtypeVal trineProductForm
    ((SmoothForm.isClosed_def _).mp isSymplectic_trineProductForm.isClosed)
    mpullback_trineProductForm_trineLevel u.property.1 z
  change trineRelativeArea ((trinePair.singularHomologyπ Zₘ 2).hom a) = _ at hperiod
  rw [hperiod]
  simpa only [SmoothForm.coe_mpullback] using
    integral_eq_cycle z hz (SmoothForm.mpullback u.val u.property.1 trineProductForm)

/-- Every absolute ambient triangle class has relative area an integral multiple of `4π`. -/
theorem trineRelativeArea_absolute_mem_four_pi (a : IntegralSecondHomology TrineProduct) :
    ∃ n : ℤ, trineRelativeArea ((trinePair.singularHomologyπ Zₘ 2).hom a) =
      (4 * Real.pi) * (n : ℝ) := by
  let p : TrineProduct := (roundSphereNorth, roundSphereNorth, roundSphereNorth)
  let b := trineSecondHomologyBasis p
  let f : IntegralSecondHomology TrineProduct →ₗ[ℤ] ℝ :=
    trineRelativeArea.hom.comp (trinePair.singularHomologyπ Zₘ 2).hom
  have hf (i : Fin 3) : f (b i) = 4 * Real.pi := by
    change trineRelativeArea ((trinePair.singularHomologyπ Zₘ 2).hom
      (trineSecondHomologyBasis p i)) = _
    rw [trineSecondHomologyBasis_apply, trineRelativeArea_sphereFactor]
    ring
  refine ⟨∑ i, b.repr a i, ?_⟩
  change f a = _
  conv_lhs => rw [← b.sum_repr a]
  rw [map_sum]
  simp_rw [map_smul, hf, zsmul_eq_mul]
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The actual affine area of every native sphere at `J₀` is a multiple of `4π`. -/
theorem triangleProduct_sphere_area_mem_four_pi
    (u : HolomorphicSphere triangleProductStructure) :
    ∃ n : ℤ, u.area trineProductForm = (4 * Real.pi) * (n : ℝ) := by
  obtain ⟨a, ha⟩ := triangleSphere_area_eq_absolute_relativeArea u
  rw [ha]
  exact trineRelativeArea_absolute_mem_four_pi a

/-- A nonconstant native sphere at the tame product structure has positive actual area. -/
theorem triangleProduct_sphere_area_pos
    (u : HolomorphicSphere triangleProductStructure) (hnc : ∃ x y, u.val x ≠ u.val y) :
    0 < u.area trineProductForm := by
  have hi := (SmoothForm.mpullback u.val u.property.1 trineProductForm).isSmoothForm
    |>.integrableTopForm (isClosed_tsupport _).isCompact Complex.basisOneI
  rw [SmoothForm.coe_mpullback] at hi
  have hint : Integrable (boundaryAreaDensity trineProductForm
      (fun w : ℂ ↦ u.val (w : OnePoint ℂ)) univ) :=
    (OnePoint.integrable_apply_coe hi).congr
      (Eventually.of_forall (affine_pullback trineProductForm u.property.1))
  have hcoe : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 3 ((↑) : ℂ → OnePoint ℂ) := by
    simpa using ((OnePoint.contMDiff_coe (𝕜 := ℂ)).restrictScalars ℝ).of_le
      (show (3 : ℕ∞ω) ≤ ω from le_top)
  obtain ⟨ε, hε, hgap⟩ := exists_pos_sphere_area_gap triangleProductStructure_tames
  apply hε.trans_le
  apply hgap u.property.1.continuous ((u.property.1.of_le (by simp)).comp hcoe)
    u.property.2 hint
  rintro ⟨x, hx⟩
  obtain ⟨y, z, hyz⟩ := hnc
  exact hyz ((hx y).trans (hx z).symm)

/-- Every nonconstant native product sphere has actual area at least `4π`. -/
theorem triangleProduct_four_pi_le_sphere_area
    (u : HolomorphicSphere triangleProductStructure) (hnc : ∃ x y, u.val x ≠ u.val y) :
    4 * Real.pi ≤ u.area trineProductForm := by
  obtain ⟨n, hn⟩ := triangleProduct_sphere_area_mem_four_pi u
  have hpos := triangleProduct_sphere_area_pos u hnc
  rw [hn] at hpos ⊢
  have hnpos : 0 < n := by
    have h : 0 < (n : ℝ) := pos_of_mul_pos_right hpos (by positivity)
    exact_mod_cast h
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ n by omega)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hnR
    (by positivity : 0 ≤ 4 * Real.pi)

/-- The strict native sphere-area bound required by `2π` triangle-disc compactness. -/
theorem triangleProduct_two_pi_lt_sphere_area
    (u : HolomorphicSphere triangleProductStructure) (hnc : ∃ x y, u.val x ≠ u.val y) :
    2 * Real.pi < u.area trineProductForm :=
  lt_of_lt_of_le (show 2 * Real.pi < 4 * Real.pi by linarith [Real.pi_pos])
    (triangleProduct_four_pi_le_sphere_area u hnc)

end JainFirst.Floer
