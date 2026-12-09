module

public import JainFirst.Floer.UnaryStripFullChart
public import JainFirst.NativeInterface.PolygonEndResidual
public import JainFirst.Floer.V4.PolygonCharts.ConformalEndAreaChange
import all JainFirst.Floer.Strip
import all JainFirst.Floer.UnaryStripFullChart
import all JainFirst.Floer.V4.PolygonCharts.ConformalEndEnergy

/-! The unary data pull back on the full strip, including the exact
Hamiltonian-perturbed equation, integrability and geometric energy. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.UnaryStrip

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  (D : StripData form) (d : PolygonDomain 1) (u : ℂ → M)

local notation "e" => unaryFullStripChart d
local notation "Q" => polygonData D d

/-- The entire unary strip uses the actual Hamiltonian-perturbed differential
of the marked polygon, on each real source vector. -/
theorem polygonData_derivative_fullStrip
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u d.surface) {p : ℝ × ℝ} (hp : p ∈ openStrip)
    (v : ℝ × ℝ) :
    (Q).derivative u (e p) (fderiv ℝ e p v) =
      FloerGeometry.polygonEndMapDerivative (I := I) u e p v -
        v.2 • form.hamiltonianVectorField (fun x ↦ D.hamiltonian (p.2, x)) (u (e p)) := by
  have hInterior : e p ∈ openDisc := unaryFullStripChart_mapsTo_openDisc d hp
  have hSurface : e p ∈ d.surface := DiscBoundaryExpansion.openDisc_subset_surface d hInterior
  have hm : d.surface ∈ 𝓝 (e p) := mem_of_superset (Metric.isOpen_ball.mem_nhds hInterior)
    (DiscBoundaryExpansion.openDisc_subset_surface d)
  have hu' := ((hu _ hSurface).mdifferentiableWithinAt (by simp)).mdifferentiableAt hm
  have hchain := mfderiv_comp p hu' (unaryFullStripChart_differentiableAt d hp).mdifferentiableAt
  rw [mfderiv_eq_fderiv] at hchain
  have hchainv : FloerGeometry.polygonEndMapDerivative (I := I) u e p v =
      mfderiv 𝓘(ℝ, ℂ) I u (e p) (fderiv ℝ e p v) := DFunLike.congr_fun hchain v
  have hn : closedStrip ∈ 𝓝 p := mem_of_superset (openStrip_open.mem_nhds hp)
    (fun _ ↦ closedStrip_of_open)
  have hK : (fun x ↦ (Q).hamiltonianForm (e p) x (fderiv ℝ e p v)) =
      v.2 • (fun x ↦ D.hamiltonian (p.2, x)) := by
    funext x
    have h := (polygonData_fullStrip D d (closedStrip_of_open hp) x).1 v
    dsimp only at h
    rw [fderivWithin_of_mem_nhds hn] at h
    rw [PolygonData.hamiltonianForm_apply]
    exact h
  rw [(Q).derivative_eq_mfderiv_sub_hamiltonianForm u hSurface, hK,
    form.hamiltonianVectorField_const_smul, hchainv]

local notation "stripEquation" p:arg =>
  FloerGeometry.polygonEndMapDerivative (I := I) u e p (1, 0) +
    D.complexStructure.tangentEndomorphism (p.2, u (e p))
      (FloerGeometry.polygonEndMapDerivative (I := I) u e p (0, 1) -
        form.hamiltonianVectorField (fun x ↦ D.hamiltonian (p.2, x)) (u (e p))) = 0

/-- The polygon's full equation is exactly the physical unary strip equation. -/
theorem polygonData_equation_fullStrip_iff
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u d.surface) :
    (∀ z ∈ openDisc,
      (Q).derivative u z Complex.I = (Q).complexStructure z (u z) ((Q).derivative u z 1)) ↔
    ∀ p ∈ openStrip, FloerGeometry.polygonEndMapDerivative (I := I) u e p (1, 0) +
      D.complexStructure.tangentEndomorphism (p.2, u (e p))
        (FloerGeometry.polygonEndMapDerivative (I := I) u e p (0, 1) -
          form.hamiltonianVectorField (fun x ↦ D.hamiltonian (p.2, x)) (u (e p))) = 0 := by
  have hpt (p : ℝ × ℝ) (hp : p ∈ openStrip) :
      ((Q).derivative u (e p) Complex.I =
        (Q).complexStructure (e p) (u (e p)) ((Q).derivative u (e p) 1)) ↔ stripEquation p := by
    rw [← (Q).residualAlong_eq_zero_iff u _ (unaryFullStripChart_first_ne_zero d hp),
      PolygonData.residualAlong, ← unaryFullStripChart_conformal d hp,
      polygonData_derivative_fullStrip D d u hu hp (0, 1),
      polygonData_derivative_fullStrip D d u hu hp (1, 0)]
    simp only [one_smul, zero_smul, sub_zero]
    let x := u (e p)
    let J : TangentSpace I x →L[ℝ] TangentSpace I x :=
      D.complexStructure.tangentEndomorphism (p.2, x)
    let a := FloerGeometry.polygonEndMapDerivative (I := I) u e p (1, 0)
    let b := FloerGeometry.polygonEndMapDerivative (I := I) u e p (0, 1) -
      form.hamiltonianVectorField (fun y ↦ D.hamiltonian (p.2, y)) x
    have hJ := (polygonData_fullStrip D d (closedStrip_of_open hp) x).2
    change ((Q).complexStructure (e p)).toEndomorphism x = J at hJ
    have hJ₂ (v : TangentSpace I x) : J (J v) = -v :=
      ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply
        D.complexStructure (p.2, x) v
    change b - ((Q).complexStructure (e p)).toEndomorphism x a = 0 ↔ a + J b = 0
    rw [hJ, sub_eq_zero]
    constructor
    · intro hb
      rw [hb, hJ₂, add_neg_cancel]
    · intro hab
      have h := congrArg J hab
      change J (a + J b) = J 0 at h
      rw [map_add, hJ₂, map_zero, ← sub_eq_add_neg, sub_eq_zero] at h
      exact h.symm
  constructor
  · intro h p hp
    exact (hpt p hp).1 (h (e p) (unaryFullStripChart_mapsTo_openDisc d hp))
  · intro h z hz
    obtain ⟨p, hp, rfl⟩ := (unaryFullStripChart_bijOn_open d).surjOn hz
    exact (hpt p hp).2 (h p hp)

/-- The actual unary geometric density is the exact conformal pullback. -/
theorem polygonData_density_fullStrip
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u d.surface) {p : ℝ × ℝ} (hp : p ∈ openStrip) :
    form.eval₂ (u (e p)) (FloerGeometry.polygonEndMapDerivative (I := I) u e p (1, 0))
      (FloerGeometry.polygonEndMapDerivative (I := I) u e p (0, 1) -
        form.hamiltonianVectorField (fun x ↦ D.hamiltonian (p.2, x)) (u (e p))) =
      Complex.normSq (fderiv ℝ e p (1, 0)) * (Q).energyDensity u (e p) := by
  rw [← (Q).energyDensity_conformalDirection u (e p) (fderiv ℝ e p (1, 0)),
    ← unaryFullStripChart_conformal d hp,
    polygonData_derivative_fullStrip D d u hu hp (1, 0),
    polygonData_derivative_fullStrip D d u hu hp (0, 1)]
  simp only [zero_smul, sub_zero, one_smul]

omit D u in
/-- The full-strip change of variables preserves precisely the native
integrability condition, with the actual real measures on both domains. -/
theorem integrableOn_fullStrip_iff (g : ℂ → ℝ) :
    IntegrableOn g openDisc ↔ IntegrableOn
      (fun p ↦ Complex.normSq (fderiv ℝ e p (1, 0)) * g (e p)) openStrip := by
  let L := Complex.equivRealProdCLM
  let h := e ∘ L
  have hImage : h '' (L ⁻¹' openStrip) = openDisc := by
    rw [← (unaryFullStripChart_bijOn_open d).image_eq]
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨L w, hw, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨L.symm p, by simpa, by simp [h]⟩
  have hDiff (z : ℂ) (hz : z ∈ L ⁻¹' openStrip) :
      HasFDerivWithinAt h
        ((fderiv ℝ e (L z) (1, 0) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)
        (L ⁻¹' openStrip) z := by
    have hd := (unaryFullStripChart_differentiableAt d hz).hasFDerivAt.comp z L.hasFDerivAt
    rw [stripConformalDerivative_complex (unaryFullStripChart_conformal d hz)] at hd
    exact hd.hasFDerivWithinAt
  have hInj : InjOn h (L ⁻¹' openStrip) :=
    fun _ hx _ hy he ↦ L.injective ((unaryFullStripChart_bijOn_open d).injOn hx hy he)
  rw [← hImage, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    (openStrip_open.measurableSet.preimage L.continuous.measurable) hDiff hInj]
  simp only [det_complexSourceMultiplier, abs_of_nonneg (Complex.normSq_nonneg _),
    smul_eq_mul, h, Function.comp_apply]
  let g' : ℝ × ℝ → ℝ := fun p ↦ Complex.normSq (fderiv ℝ e p (1, 0)) * g (e p)
  exact Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
    L.toHomeomorph.measurableEmbedding (f := g') (s := openStrip)

omit D u in
/-- Exact integral change of variables for the full unary strip. -/
theorem integral_fullStrip (g : ℂ → ℝ) :
    (∫ z in openDisc, g z) =
      ∫ p in openStrip, Complex.normSq (fderiv ℝ e p (1, 0)) * g (e p) := by
  let L := Complex.equivRealProdCLM
  let h := e ∘ L
  have hImage : h '' (L ⁻¹' openStrip) = openDisc := by
    rw [← (unaryFullStripChart_bijOn_open d).image_eq]
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨L w, hw, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨L.symm p, by simpa, by simp [h]⟩
  have hDiff (z : ℂ) (hz : z ∈ L ⁻¹' openStrip) :
      HasFDerivWithinAt h
        ((fderiv ℝ e (L z) (1, 0) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)
        (L ⁻¹' openStrip) z := by
    have hd := (unaryFullStripChart_differentiableAt d hz).hasFDerivAt.comp z L.hasFDerivAt
    rw [stripConformalDerivative_complex (unaryFullStripChart_conformal d hz)] at hd
    exact hd.hasFDerivWithinAt
  have hInj : InjOn h (L ⁻¹' openStrip) :=
    fun _ hx _ hy he ↦ L.injective ((unaryFullStripChart_bijOn_open d).injOn hx hy he)
  rw [← hImage, integral_image_eq_integral_abs_det_fderiv_smul volume
    (openStrip_open.measurableSet.preimage L.continuous.measurable) hDiff hInj]
  simp only [det_complexSourceMultiplier, abs_of_nonneg (Complex.normSq_nonneg _),
    smul_eq_mul, h, Function.comp_apply]
  let g' : ℝ × ℝ → ℝ := fun p ↦ Complex.normSq (fderiv ℝ e p (1, 0)) * g (e p)
  exact Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    L.toHomeomorph.measurableEmbedding g' openStrip

end JainFirst.Floer.UnaryStrip
