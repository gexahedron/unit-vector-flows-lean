module

public import JainFirst.Floer.V5.Native.CompactnessBounds
public import TauCeti.Geometry.Symplectic.Floer.Curvature.CompactSupport
import all JainFirst.Floer.V5.Native.CompactnessEnergy
import all JainFirst.Floer.V5.Native.CompactnessCorners
import all JainFirst.Floer.V5_1.Geometry
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Curvature bounds and convergence for native components

Interior support gives a smooth extension of each Hamiltonian coefficient by zero.
Tau Ceti's joint curvature regularity and compactness of the actual sphere product
then give a curvature bound independent of the component map. This also proves
curvature convergence under almost everywhere convergence of maps, including
convergence off a finite bubbling set. No energy convergence is a hypothesis.

The constants here are for fixed marked domains. A uniform bound over degenerating
domain families still requires their coherent compactification and component budgets.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace JainFirst.Floer.V5_1.NativeCompactness

open V5

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g)
  (K : InteriorHamiltonians (E := E))

private theorem coefficient_extension {n : ℕ} {d : PolygonDomain n}
    {f : ℂ → (Dart E → UnitSphere) → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℂ).prod (sphereProductModel (Dart E))) 𝓘(ℝ) ∞
      (uncurry f) (d.surface ×ˢ univ))
    {C : Set ℂ} (hC : IsCompact C) (hCsub : C ⊆ openDisc)
    (hzero : ∀ z ∈ openDisc, z ∉ C → ∀ p, f z p = 0) :
    ∃ q : ℂ → (Dart E → UnitSphere) → ℝ,
      ContMDiff (𝓘(ℝ, ℂ).prod (sphereProductModel (Dart E))) 𝓘(ℝ) ∞ (uncurry q) ∧
      (∀ z ∈ openDisc, q z = f z) ∧ ∀ z ∉ C, q z = 0 := by
  classical
  let q := fun z p ↦ if z ∈ openDisc then f z p else 0
  have hqzero : ∀ z ∉ C, q z = 0 := by
    intro z hz
    funext p
    by_cases hu : z ∈ openDisc
    · simpa only [q, ite_eq_left hu, Pi.zero_apply] using hzero z hu hz p
    · simp only [q, ite_eq_right hu, Pi.zero_apply]
  refine ⟨q, ?_, fun z hz ↦ funext fun _ ↦ ite_eq_left hz, hqzero⟩
  rintro ⟨z, p⟩
  by_cases hz : z ∈ openDisc
  · have hU : openDisc ×ˢ (univ : Set (Dart E → UnitSphere)) ∈ 𝓝 (z, p) :=
      (isOpen_ball.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩
    have hsub : openDisc ×ˢ (univ : Set (Dart E → UnitSphere)) ⊆ d.surface ×ˢ univ :=
      prod_mono (openDisc_subset_surface d) (Subset.refl univ)
    exact ((hf.mono hsub).contMDiffAt hU).congr_of_eventuallyEq
      (eventually_of_mem hU fun a ha ↦ ite_eq_left ha.1)
  · have hzC : z ∉ C := fun hc ↦ hz (hCsub hc)
    have hU : Cᶜ ×ˢ (univ : Set (Dart E → UnitSphere)) ∈ 𝓝 (z, p) :=
      (hC.isClosed.isOpen_compl.prod isOpen_univ).mem_nhds ⟨hzC, mem_univ _⟩
    exact contMDiffAt_const.congr_of_eventuallyEq
      (eventually_of_mem hU fun a ha ↦ congrFun (hqzero a.1 ha.1) a.2)

private theorem curvature_realCoordinates
    {s t : ℂ → (Dart E → UnitSphere) → ℝ}
    (hs : ContMDiff (𝓘(ℝ, ℂ).prod (sphereProductModel (Dart E))) 𝓘(ℝ) ∞ (uncurry s))
    (ht : ContMDiff (𝓘(ℝ, ℂ).prod (sphereProductModel (Dart E))) 𝓘(ℝ) ∞ (uncurry t))
    (z : ℂ) (p : Dart E → UnitSphere) :
    (sphereProductForm (Dart E)).hamiltonianCurvature
        (fun r ↦ s (Complex.equivRealProdCLM.symm r))
        (fun r ↦ t (Complex.equivRealProdCLM.symm r)) (Complex.equivRealProdCLM z) p =
      fderiv ℝ (fun w ↦ t w p) z 1 - fderiv ℝ (fun w ↦ s w p) z Complex.I -
        (sphereProductForm (Dart E)).eval₂ p
          ((sphereProductForm (Dart E)).hamiltonianVectorField (s z) p)
          ((sphereProductForm (Dart E)).hamiltonianVectorField (t z) p) := by
  have hd (f : ℂ → (Dart E → UnitSphere) → ℝ)
      (hf : ContMDiff (𝓘(ℝ, ℂ).prod (sphereProductModel (Dart E))) 𝓘(ℝ) ∞
        (uncurry f)) : DifferentiableAt ℝ (fun w ↦ f w p) z := by
    have hf' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (fun w ↦ f w p) :=
      hf.comp (contMDiff_id.prodMk (contMDiff_const (c := p)))
    exact (hf'.mdifferentiable (by simp) z).differentiableAt
  rw [SmoothTwoForm.hamiltonianCurvature_def]
  have hs' := (hd s hs).hasFDerivAt.comp (Complex.equivRealProdCLM z)
    Complex.equivRealProdCLM.symm.hasFDerivAt
  have ht' := (hd t ht).hasFDerivAt.comp (Complex.equivRealProdCLM z)
    Complex.equivRealProdCLM.symm.hasFDerivAt
  simp only [ContinuousLinearEquiv.symm_apply_apply, Function.comp_def] at hs' ht' ⊢
  rw [hs'.fderiv, ht'.fderiv]
  simp only [ContinuousLinearMap.comp_apply, SmoothTwoForm.poissonBracket_def,
    stdComplexLineReal, stdComplexLineImag]
  rfl

private theorem continuous_extended_curvature
    {s t : ℂ → (Dart E → UnitSphere) → ℝ}
    (hs : ContMDiff (𝓘(ℝ, ℂ).prod (sphereProductModel (Dart E))) 𝓘(ℝ) ∞ (uncurry s))
    (ht : ContMDiff (𝓘(ℝ, ℂ).prod (sphereProductModel (Dart E))) 𝓘(ℝ) ∞ (uncurry t)) :
    Continuous (fun a : ℂ × (Dart E → UnitSphere) ↦
      (sphereProductForm (Dart E)).hamiltonianCurvature
        (fun r ↦ s (Complex.equivRealProdCLM.symm r))
        (fun r ↦ t (Complex.equivRealProdCLM.symm r))
        (Complex.equivRealProdCLM a.1) a.2) := by
  let B := sphereProductModel (Dart E)
  have hcoord : ContMDiff ((𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℝ)).prod B)
      (𝓘(ℝ, ℂ).prod B) ∞
      (fun a : (ℝ × (ℝ × ℝ)) × (Dart E → UnitSphere) ↦
        (Complex.equivRealProdCLM.symm a.1.2, a.2)) :=
    (Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp
      contMDiff_fst.snd).prodMk contMDiff_snd
  have hω := (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
  have hc := (hω.contMDiff_hamiltonianCurvature_family (J := 𝓘(ℝ)) (n := 0) (by simp)
      (Ks := fun _ r ↦ s (Complex.equivRealProdCLM.symm r))
      (Kt := fun _ r ↦ t (Complex.equivRealProdCLM.symm r))
      ((hs.comp hcoord).of_le (by simp)) ((ht.comp hcoord).of_le (by simp))).continuous
  exact hc.comp (((continuous_const (y := (0 : ℝ))).prodMk
    (Complex.equivRealProdCLM.continuous.comp continuous_fst)).prodMk continuous_snd)

/-- The literal native curvature has a continuous global extension for each
interior-supported component. The extension is used only to obtain compact bounds. -/
theorem exists_continuous_curvature_extension (h : InteriorSupported D K)
    {n : ℕ} (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n) :
    ∃ R : ℂ × (Dart E → UnitSphere) → ℝ, Continuous R ∧
      ∀ z ∈ openDisc, ∀ p, R (z, p) = hamiltonianCurvature K n X d z p := by
  obtain ⟨C, hC, hCsub, hK⟩ :=
    component_compactSupport_of_interiorSupported D K h n X d
  obtain ⟨s, hs, hsEq, -⟩ := coefficient_extension (K.smoothReal n X d) hC hCsub
    (fun z hz hc p ↦ (hK z hz hc p).1)
  obtain ⟨t, ht, htEq, -⟩ := coefficient_extension (K.smoothImag n X d) hC hCsub
    (fun z hz hc p ↦ (hK z hz hc p).2)
  refine ⟨_, continuous_extended_curvature hs ht, fun z hz p ↦ ?_⟩
  rw [curvature_realCoordinates hs ht, curvature_eq_fderiv K X d hz]
  have hsG : (fun w ↦ s w p) =ᶠ[𝓝 z] fun w ↦ K.realPart n X d w p :=
    eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ congrFun (hsEq w hw) p
  have htG : (fun w ↦ t w p) =ᶠ[𝓝 z] fun w ↦ K.imagPart n X d w p :=
    eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ congrFun (htEq w hw) p
  rw [hsG.fderiv_eq, htG.fderiv_eq, hsEq z hz, htEq z hz]

/-- For a fixed actual marked domain, compactness of the target bounds curvature
uniformly over every target value and every component map. -/
theorem exists_component_curvature_bound (h : InteriorSupported D K)
    {n : ℕ} (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n) :
    ∃ B > (0 : ℝ), ∀ z ∈ openDisc, ∀ p,
      |hamiltonianCurvature K n X d z p| ≤ B := by
  obtain ⟨R, hR, hEq⟩ := exists_continuous_curvature_extension D K h X d
  have hcompact := (isCompact_closedBall (0 : ℂ) 1).prod
    (isCompact_univ : IsCompact (univ : Set (Dart E → UnitSphere)))
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn hR.continuousOn
  refine ⟨max B 0 + 1, by positivity, fun z hz p ↦ ?_⟩
  rw [← hEq z hz p, ← Real.norm_eq_abs]
  exact (hB (z, p) ⟨ball_subset_closedBall hz, mem_univ _⟩).trans
    ((le_max_left B 0).trans (le_add_of_nonneg_right zero_le_one))

/-- Curvature along a continuous native component is continuous on the open disc. -/
theorem component_curvature_continuousOn (h : InteriorSupported D K)
    {n : ℕ} (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n)
    {u : ℂ → Dart E → UnitSphere} (hu : ContinuousOn u openDisc) :
    ContinuousOn (fun z ↦ hamiltonianCurvature K n X d z (u z)) openDisc := by
  obtain ⟨R, hR, hEq⟩ := exists_continuous_curvature_extension D K h X d
  exact (hR.comp_continuousOn (continuousOn_id.prodMk hu)).congr
    (fun z hz ↦ (hEq z hz (u z)).symm)

/-- Compact interior support proves curvature integrability for every continuous
map, without using its equation or its energy. -/
theorem component_curvature_integrable (h : InteriorSupported D K)
    {n : ℕ} (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n)
    {u : ℂ → Dart E → UnitSphere} (hu : ContinuousOn u openDisc) :
    IntegrableOn (fun z ↦ hamiltonianCurvature K n X d z (u z)) openDisc := by
  obtain ⟨B, -, hB⟩ := exists_component_curvature_bound D K h X d
  have hc := component_curvature_continuousOn D K h X d hu
  let : IsFiniteMeasure ((volume : Measure ℂ).restrict openDisc) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (isBounded_ball.measure_lt_top : volume openDisc < ⊤)⟩
  exact (integrable_const B).mono' (hc.aestronglyMeasurable isOpen_ball.measurableSet)
    (ae_restrict_of_forall_mem isOpen_ball.measurableSet fun z hz ↦ by
      simpa only [Real.norm_eq_abs] using hB z hz (u z))

/-- The absolute curvature cost on a fixed marked domain is uniformly bounded
over all maps. The bound does not depend on a solution or a truncation. -/
theorem exists_component_curvature_cost_bound (h : InteriorSupported D K)
    {n : ℕ} (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n) :
    ∃ C > (0 : ℝ), ∀ u : ℂ → Dart E → UnitSphere,
      (∫ z in openDisc, |hamiltonianCurvature K n X d z (u z)|) ≤ C := by
  obtain ⟨B, hB, hbound⟩ := exists_component_curvature_bound D K h X d
  refine ⟨B * (volume.real openDisc + 1), by positivity, fun u ↦ ?_⟩
  have hb := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℂ))
    (f := fun z ↦ |hamiltonianCurvature K n X d z (u z)|)
    isBounded_ball.measure_lt_top (fun z hz ↦ by
      simpa only [Real.norm_eq_abs, abs_abs] using hbound z hz (u z))
  have hnonneg : 0 ≤ ∫ z in openDisc, |hamiltonianCurvature K n X d z (u z)| :=
    integral_nonneg fun _ ↦ abs_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg] at hb
  exact hb.trans (by nlinarith)

/-- Almost everywhere convergence of native maps conserves both the signed
curvature integral and its absolute cost on a fixed marked component. -/
theorem component_curvature_integrals_tendsto (h : InteriorSupported D K)
    {n : ℕ} (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n)
    {u : ℕ → ℂ → Dart E → UnitSphere} {v : ℂ → Dart E → UnitSphere}
    (hu : ∀ k, ContinuousOn (u k) openDisc)
    (hlim : ∀ᵐ z ∂(volume : Measure ℂ).restrict openDisc,
      Tendsto (fun k ↦ u k z) atTop (𝓝 (v z))) :
    Tendsto (fun k ↦ ∫ z in openDisc, hamiltonianCurvature K n X d z (u k z)) atTop
      (𝓝 (∫ z in openDisc, hamiltonianCurvature K n X d z (v z))) ∧
    Tendsto (fun k ↦ ∫ z in openDisc, |hamiltonianCurvature K n X d z (u k z)|) atTop
      (𝓝 (∫ z in openDisc, |hamiltonianCurvature K n X d z (v z)|)) := by
  obtain ⟨R, hR, hEq⟩ := exists_continuous_curvature_extension D K h X d
  obtain ⟨B, -, hB⟩ := exists_component_curvature_bound D K h X d
  let : IsFiniteMeasure ((volume : Measure ℂ).restrict openDisc) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (isBounded_ball.measure_lt_top : volume openDisc < ⊤)⟩
  have hpoint : ∀ᵐ z ∂(volume : Measure ℂ).restrict openDisc,
      Tendsto (fun k ↦ hamiltonianCurvature K n X d z (u k z)) atTop
        (𝓝 (hamiltonianCurvature K n X d z (v z))) := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet, hlim] with z hz hzu
    have ht := (hR.tendsto (z, v z)).comp (tendsto_const_nhds.prodMk_nhds hzu)
    simpa only [Function.comp_def, hEq z hz] using ht
  have hmeas k := (component_curvature_integrable D K h X d (hu k)).aestronglyMeasurable
  have hbound k : ∀ᵐ z ∂(volume : Measure ℂ).restrict openDisc,
      ‖hamiltonianCurvature K n X d z (u k z)‖ ≤ B :=
    ae_restrict_of_forall_mem isOpen_ball.measurableSet fun z hz ↦ by
      simpa only [Real.norm_eq_abs] using hB z hz (u k z)
  refine ⟨tendsto_integral_of_dominated_convergence (fun _ ↦ B)
    hmeas (integrable_const B) hbound hpoint, ?_⟩
  apply tendsto_integral_of_dominated_convergence (fun _ ↦ B)
    (fun k ↦ (hmeas k).norm) (integrable_const B)
  · intro k
    simpa only [Real.norm_eq_abs, abs_abs] using hbound k
  · simpa only [Real.norm_eq_abs] using hpoint.mono fun _ ht ↦ ht.norm

/-- In particular, a finite bubbling set causes no loss of K-curvature. Only
pointwise convergence off that set is required, with no derivative convergence. -/
theorem component_curvature_integrals_tendsto_off_finset (h : InteriorSupported D K)
    {n : ℕ} (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n)
    {u : ℕ → ℂ → Dart E → UnitSphere} {v : ℂ → Dart E → UnitSphere}
    (hu : ∀ k, ContinuousOn (u k) openDisc) (Z : Finset ℂ)
    (hlim : ∀ z ∈ openDisc, z ∉ Z → Tendsto (fun k ↦ u k z) atTop (𝓝 (v z))) :
    Tendsto (fun k ↦ ∫ z in openDisc, hamiltonianCurvature K n X d z (u k z)) atTop
      (𝓝 (∫ z in openDisc, hamiltonianCurvature K n X d z (v z))) ∧
    Tendsto (fun k ↦ ∫ z in openDisc, |hamiltonianCurvature K n X d z (u k z)|) atTop
      (𝓝 (∫ z in openDisc, |hamiltonianCurvature K n X d z (v z)|)) := by
  apply component_curvature_integrals_tendsto D K h X d hu
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,
    (Z.finite_toSet.countable.ae_notMem (volume : Measure ℂ)).filter_mono
      (ae_mono Measure.restrict_le_self)] with z hz hzZ
  exact hlim z hz hzZ

end JainFirst.Floer.V5_1.NativeCompactness
