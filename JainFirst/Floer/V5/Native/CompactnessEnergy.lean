module

public import JainFirst.Floer.V5_1.Energy
public import TauCeti.Geometry.Symplectic.Floer.Manifold
import all JainFirst.Floer.V5_1.Energy
import all JainFirst.Floer.V5_1.Geometry
import all JainFirst.Floer.V5_1.Native
import all JainFirst.Floer.Polygon
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Energy of the native V5.1 polygons

The curvature is exactly `V5_1.hamiltonianCurvature`, including its sign. The
pointwise identity is the complex-coordinate version of Tau Ceti's manifold
energy identity. Compact support of the pulled-back Hamiltonian one-form makes
its exterior derivative integrate to zero. No exactness of the ambient form is
assumed.

The integral identity below has an explicit compact-support premise. Signed and
absolute curvature integrability follow from finite energy and compact support.
Neither stable extraction nor a uniform low-index area bound is asserted.
These are contributions to the `energy_control` and `native_compactness` cards.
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

/-- Every interior point belongs to every punctured marked disc. -/
theorem openDisc_subset_surface {n : ℕ} (d : PolygonDomain n) :
    openDisc ⊆ d.surface := by
  intro w hw
  refine ⟨Metric.ball_subset_closedBall hw, ?_⟩
  rintro ⟨i, hi⟩
  have hlt : ‖w‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hw
  have heq : ‖w‖ = 1 := by
    exact mem_sphere_zero_iff_norm.1 (hi ▸ d.puncture_mem_discBoundary i)
  linarith

/-- The actual unperturbed symplectic area density, before passing to classes. -/
def areaDensity (u : ℂ → Dart E → UnitSphere) (z : ℂ) : ℝ :=
  (sphereProductForm (Dart E)).eval₂ (u z)
    (mfderiv 𝓘(ℝ, ℂ) (sphereProductModel (Dart E)) u z (1 : ℂ))
    (mfderiv 𝓘(ℝ, ℂ) (sphereProductModel (Dart E)) u z Complex.I)

private theorem deriv_line_eq {f : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (v : ℂ) :
    deriv (fun t : ℝ ↦ f (z + t • v)) 0 = fderiv ℝ f z v :=
  (hf.hasFDerivAt.hasLineDerivAt v).deriv

private theorem smooth_coefficient {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    {d : PolygonDomain n} {z : ℂ} (hz : z ∈ openDisc) (p : Dart E → UnitSphere) :
    MDifferentiableAt (𝓘(ℝ, ℂ).prod (sphereProductModel (Dart E))) 𝓘(ℝ)
      (uncurry (K.realPart n X d)) (z, p) ∧
    MDifferentiableAt (𝓘(ℝ, ℂ).prod (sphereProductModel (Dart E))) 𝓘(ℝ)
      (uncurry (K.imagPart n X d)) (z, p) := by
  have hU : openDisc ×ˢ (univ : Set (Dart E → UnitSphere)) ∈ 𝓝 (z, p) :=
    (isOpen_ball.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩
  have hsub : openDisc ×ˢ (univ : Set (Dart E → UnitSphere)) ⊆ d.surface ×ˢ univ :=
    prod_mono (openDisc_subset_surface d) (Subset.refl univ)
  exact ⟨((K.smoothReal n X d).mono hsub).contMDiffAt hU |>.mdifferentiableAt (by simp),
    ((K.smoothImag n X d).mono hsub).contMDiffAt hU |>.mdifferentiableAt (by simp)⟩

/-- The root's directional-derivative curvature agrees with the Fréchet formula.
This pins the sign and the precise Hamiltonian contraction used by the energy identity. -/
theorem curvature_eq_fderiv {n : ℕ} (X : Fin (n + 1) → Option V2.Label)
    (d : PolygonDomain n) {z : ℂ} (hz : z ∈ openDisc) (p : Dart E → UnitSphere) :
    hamiltonianCurvature K n X d z p =
      fderiv ℝ (fun w ↦ K.imagPart n X d w p) z 1 -
        fderiv ℝ (fun w ↦ K.realPart n X d w p) z Complex.I -
        (sphereProductForm (Dart E)).eval₂ p
          ((sphereProductForm (Dart E)).hamiltonianVectorField (K.realPart n X d z) p)
          ((sphereProductForm (Dart E)).hamiltonianVectorField (K.imagPart n X d z) p) := by
  obtain ⟨hs, ht⟩ := smooth_coefficient K hz p
  have hsd : DifferentiableAt ℝ (fun w : ℂ ↦ K.realPart n X d w p) z :=
    (hs.comp z (mdifferentiableAt_id.prodMk mdifferentiableAt_const)).differentiableAt
  have htd : DifferentiableAt ℝ (fun w : ℂ ↦ K.imagPart n X d w p) z :=
    (ht.comp z (mdifferentiableAt_id.prodMk mdifferentiableAt_const)).differentiableAt
  have hr := deriv_line_eq htd (1 : ℂ)
  have hi := deriv_line_eq hsd Complex.I
  simpa only [hamiltonianCurvature, Complex.real_smul, mul_one] using
    congrArg₂ (fun a b : ℝ ↦ a - b -
      (sphereProductForm (Dart E)).eval₂ p
        ((sphereProductForm (Dart E)).hamiltonianVectorField (K.realPart n X d z) p)
        ((sphereProductForm (Dart E)).hamiltonianVectorField (K.imagPart n X d z) p)) hr hi

/-- The native density is area plus `d(K(u))` minus the root's curvature.
The equation is unnecessary for this identity. -/
theorem energyDensity_eq_area_add_exterior_sub_curvature {n : ℕ}
    (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n)
    {u : ℂ → Dart E → UnitSphere} {z : ℂ} (hz : z ∈ openDisc)
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) (sphereProductModel (Dart E)) u z) :
    (polygonData D K n X d).energyDensity u z = areaDensity u z +
      (fderiv ℝ (fun w ↦ K.imagPart n X d w (u w)) z 1 -
        fderiv ℝ (fun w ↦ K.realPart n X d w (u w)) z Complex.I) -
      hamiltonianCurvature K n X d z (u z) := by
  let form := sphereProductForm (Dart E)
  have hform := (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
  obtain ⟨hs, ht⟩ := smooth_coefficient K hz (u z)
  rw [curvature_eq_fderiv K X d hz,
    fderiv_comp_graph_apply_of_mdifferentiableAt hu ht,
    fderiv_comp_graph_apply_of_mdifferentiableAt hu hs]
  have hsω := hform.eval₂_hamiltonianVectorField (K.realPart n X d z) (u z)
    (mfderiv 𝓘(ℝ, ℂ) (sphereProductModel (Dart E)) u z Complex.I)
  have htω : form.eval₂ (u z)
      (mfderiv 𝓘(ℝ, ℂ) (sphereProductModel (Dart E)) u z (1 : ℂ))
      (form.hamiltonianVectorField (K.imagPart n X d z) (u z)) =
      -mvfderiv (sphereProductModel (Dart E)) (K.imagPart n X d z) (u z)
        (mfderiv 𝓘(ℝ, ℂ) (sphereProductModel (Dart E)) u z (1 : ℂ)) := by
    rw [SmoothBundleForm.eval₂_swap, hform.eval₂_hamiltonianVectorField]
  simp only [PolygonData.energyDensity, PolygonData.derivative, polygonData,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, one_smul, zero_smul,
    sub_zero, areaDensity]
  simp only [← SmoothForm.bilinFormAt_apply, map_sub, LinearMap.sub_apply] at hsω htω ⊢
  rw [hsω, htω]
  ring

private theorem compact_extension {f : ℂ → ℝ} {C : Set ℂ}
    (hf : ContDiffOn ℝ 1 f openDisc) (hC : IsCompact C) (hCsub : C ⊆ openDisc)
    (hzero : ∀ z ∈ openDisc, z ∉ C → f z = 0) :
    ∃ q : ℂ → ℝ, ContDiff ℝ 1 q ∧ HasCompactSupport q ∧ tsupport q ⊆ C ∧
      EqOn q f openDisc := by
  classical
  let q := openDisc.indicator f
  have hq : ∀ z ∉ C, q z = 0 := by
    intro z hz
    by_cases hu : z ∈ openDisc
    · simpa [q, hu] using hzero z hu hz
    · simp [q, hu]
  have hsupport : tsupport q ⊆ C :=
    closure_minimal (support_subset_iff'.2 hq) hC.isClosed
  refine ⟨q, contDiff_iff_contDiffAt.2 (fun z ↦ ?_),
    HasCompactSupport.intro hC hq, hsupport, ?_⟩
  · by_cases hz : z ∈ openDisc
    · exact (hf.contDiffAt (isOpen_ball.mem_nhds hz)).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ by simp [q, hw])
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hz (hCsub (hsupport h)))
  · intro z hz
    simp [q, hz]

/-- Compact interior support and native finite energy imply signed-curvature
integrability and the integrated energy identity. Area integrability is proved
by using smoothness on the compact core and equality with energy outside it. -/
theorem component_energy_and_curvature_integrable {n : ℕ}
    (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n)
    {u : ℂ → Dart E → UnitSphere}
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) (sphereProductModel (Dart E)) ∞ u d.surface)
    {C : Set ℂ} (hC : IsCompact C) (hCsub : C ⊆ openDisc)
    (hK : ∀ z ∈ openDisc, z ∉ C → ∀ p,
      K.realPart n X d z p = 0 ∧ K.imagPart n X d z p = 0)
    (hE : IntegrableOn ((polygonData D K n X d).energyDensity u) openDisc) :
    IntegrableOn (fun z ↦ hamiltonianCurvature K n X d z (u z)) openDisc ∧
    (∫ z in openDisc, (polygonData D K n X d).energyDensity u z) =
      (∫ z in openDisc, areaDensity u z) -
        ∫ z in openDisc, hamiltonianCurvature K n X d z (u z) := by
  have hu' := hu.mono (openDisc_subset_surface d)
  have hcomp : MapsTo (fun w ↦ (w, u w)) openDisc (d.surface ×ˢ univ) :=
    fun w hw ↦ ⟨openDisc_subset_surface d hw, mem_univ _⟩
  have hs : ContDiffOn ℝ 1 (fun w ↦ K.realPart n X d w (u w)) openDisc :=
    contMDiffOn_iff_contDiffOn.mp
      (((K.smoothReal n X d).comp (contMDiffOn_id.prodMk hu') hcomp).of_le (by simp))
  have ht : ContDiffOn ℝ 1 (fun w ↦ K.imagPart n X d w (u w)) openDisc :=
    contMDiffOn_iff_contDiffOn.mp
      (((K.smoothImag n X d).comp (contMDiffOn_id.prodMk hu') hcomp).of_le (by simp))
  obtain ⟨s, hsc, hss, hsC, hsf⟩ := compact_extension hs hC hCsub
    (fun z hz hc ↦ (hK z hz hc (u z)).1)
  obtain ⟨t, htc, hts, htC, htf⟩ := compact_extension ht hC hCsub
    (fun z hz hc ↦ (hK z hz hc (u z)).2)
  let dK := fun z ↦ fderiv ℝ t z 1 - fderiv ℝ s z Complex.I
  have hdKi : Integrable dK :=
    (integrable_fderiv_apply_of_hasCompactSupport htc hts 1).sub
      (integrable_fderiv_apply_of_hasCompactSupport hsc hss Complex.I)
  have hdK : ∫ z in openDisc, dK z = 0 :=
    setIntegral_fderiv_apply_sub_fderiv_apply_eq_zero htc hts (htC.trans hCsub)
      hsc hss (hsC.trans hCsub) 1 Complex.I
  have hpt : ∀ z ∈ openDisc,
      (polygonData D K n X d).energyDensity u z = areaDensity u z + dK z -
        hamiltonianCurvature K n X d z (u z) := by
    intro z hz
    have hsEq := (hsf.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).fderiv_eq (𝕜 := ℝ)
    have htEq := (htf.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).fderiv_eq (𝕜 := ℝ)
    dsimp [dK]
    rw [hsEq, htEq]
    exact energyDensity_eq_area_add_exterior_sub_curvature D K X d hz
      ((hu'.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp))
  have hacont : ContinuousOn (areaDensity u) openDisc := by
    have h := ((sphereProductForm (Dart E)).isSmoothForm.of_le (by simp))
      |>.continuousOn_apply_mfderiv isOpen_ball (hu'.of_le (by simp)) (1 : ℂ) Complex.I
    change ContinuousOn (fun z ↦ (sphereProductForm (Dart E)).eval₂ (u z)
      (mfderiv 𝓘(ℝ, ℂ) (sphereProductModel (Dart E)) u z (1 : ℂ))
      (mfderiv 𝓘(ℝ, ℂ) (sphereProductModel (Dart E)) u z Complex.I)) openDisc
    simpa only [← SmoothBundleForm.eval₂_apply] using h
  have haC : IntegrableOn (areaDensity u) C :=
    (hacont.mono hCsub).integrableOn_compact hC
  have haout : IntegrableOn (areaDensity u) (openDisc \ C) := by
    refine (hE.mono_set sdiff_subset).congr_fun (fun w hw ↦ ?_)
      (isOpen_ball.measurableSet.diff hC.measurableSet)
    have hs₀ : K.realPart n X d w = fun _ ↦ 0 := funext fun p ↦ (hK w hw.1 hw.2 p).1
    have ht₀ : K.imagPart n X d w = fun _ ↦ 0 := funext fun p ↦ (hK w hw.1 hw.2 p).2
    simp only [PolygonData.energyDensity, PolygonData.derivative, polygonData, hs₀, ht₀,
      SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, smul_zero, sub_zero, areaDensity]
  have harea : IntegrableOn (areaDensity u) openDisc :=
    (haC.union haout).mono_set (fun w hw ↦ by
      by_cases hc : w ∈ C
      · exact Or.inl hc
      · exact Or.inr ⟨hw, hc⟩)
  have hR : IntegrableOn (fun z ↦ hamiltonianCurvature K n X d z (u z)) openDisc :=
    ((harea.add hdKi.integrableOn).sub hE).congr_fun
      (fun z hz ↦ by simp only [Pi.add_apply, Pi.sub_apply, hpt z hz]; ring)
      isOpen_ball.measurableSet
  refine ⟨hR, ?_⟩
  rw [setIntegral_congr_fun isOpen_ball.measurableSet hpt]
  have hi := integral_sub (harea.add hdKi.integrableOn) hR
  simp only [Pi.add_apply] at hi
  rw [hi, integral_add harea hdKi.integrableOn, hdK, add_zero]

/-- The integrated native energy is its actual symplectic area minus the signed
curvature integral. No curvature-integrability hypothesis is needed. -/
theorem component_energy_eq_area_sub_curvature {n : ℕ}
    (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n)
    {u : ℂ → Dart E → UnitSphere}
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) (sphereProductModel (Dart E)) ∞ u d.surface)
    {C : Set ℂ} (hC : IsCompact C) (hCsub : C ⊆ openDisc)
    (hK : ∀ z ∈ openDisc, z ∉ C → ∀ p,
      K.realPart n X d z p = 0 ∧ K.imagPart n X d z p = 0)
    (hE : IntegrableOn ((polygonData D K n X d).energyDensity u) openDisc) :
    (∫ z in openDisc, (polygonData D K n X d).energyDensity u z) =
      (∫ z in openDisc, areaDensity u z) -
        ∫ z in openDisc, hamiltonianCurvature K n X d z (u z) :=
  (component_energy_and_curvature_integrable D K X d hu hC hCsub hK hE).2

variable (φ : ∀ v, Fin 3 ≃ G.Incident v) (F : FlowData (V := V) (E := E))

/-- Compatibility makes the actual perturbed component density nonnegative on a solution. -/
theorem component_energyDensity_nonneg {n : ℕ}
    {X : Fin (n + 1) → Option V2.Label} {d : PolygonDomain n}
    {u : ℂ → Dart E → UnitSphere} {z : ℂ} (hz : z ∈ openDisc)
    (heq : (polygonData D K n X d).derivative u z Complex.I =
      (polygonData D K n X d).complexStructure z (u z)
        ((polygonData D K n X d).derivative u z 1)) :
    0 ≤ (polygonData D K n X d).energyDensity u z := by
  rw [PolygonData.energyDensity, heq]
  by_cases hv : (polygonData D K n X d).derivative u z 1 = 0
  · simp [hv]
  · exact ((SmoothTwoForm.tames_iff.mp
      ((polygonData D K n X d).compatible z (openDisc_subset_surface d hz)).tames)
        (u z) _ hv).le

/-- The actual sum of native component energies is nonnegative, including constant vertices. -/
theorem treeEnergy_nonneg {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    (u : TreeConfiguration D K φ F X x z) : 0 ≤ treeEnergy D K u.val := by
  apply Finset.sum_nonneg
  intro v _
  apply integral_nonneg_of_ae
  apply ae_restrict_of_forall_mem isOpen_ball.measurableSet
  intro w hw
  exact component_energyDensity_nonneg D K hw ((u.property.2.2.1 v).2.1 w hw)

omit [Fintype V] in
/-- The absolute curvature cost of a raw tree is always nonnegative. -/
theorem treeCurvatureCost_nonneg {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : TreedMap (V := V) (E := E) X) : 0 ≤ treeCurvatureCost K u :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _

/-- The signed curvature integral of a raw tree, with the same component domains as its energy. -/
def treeCurvature {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : TreedMap (V := V) (E := E) X) : ℝ :=
  ∑ v, ∫ z in openDisc, hamiltonianCurvature K _
    (X ∘ u.shape.position v) (u.domain v) z (closedExtension (u.map v) z)

/-- The actual symplectic area integral summed over the components of a raw tree. -/
def treeArea {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : TreedMap (V := V) (E := E) X) : ℝ :=
  ∑ v, ∫ z in openDisc, areaDensity (closedExtension (u.map v)) z

omit [Fintype V] in
/-- A componentwise absolute-curvature cost controls the signed tree integral. -/
theorem abs_treeCurvature_le_cost {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    (u : TreedMap (V := V) (E := E) X) :
    |treeCurvature K u| ≤ treeCurvatureCost K u := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro v _
  exact abs_integral_le_integral_abs

/-- Native tree energies equal actual areas minus signed curvature. Compact interior
support is required on every component; curvature integrability follows. -/
theorem treeEnergy_eq_area_sub_curvature {n : ℕ}
    {X : Fin (n + 1) → Option V2.Label}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    (u : TreeConfiguration D K φ F X x z)
    (hsupport : ∀ v, ∃ C : Set ℂ, IsCompact C ∧ C ⊆ openDisc ∧
      ∀ w ∈ openDisc, w ∉ C → ∀ p,
        K.realPart _ (X ∘ u.val.shape.position v) (u.val.domain v) w p = 0 ∧
        K.imagPart _ (X ∘ u.val.shape.position v) (u.val.domain v) w p = 0) :
    treeEnergy D K u.val = treeArea u.val - treeCurvature K u.val := by
  rw [treeEnergy, treeArea, treeCurvature, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  obtain ⟨C, hC, hCsub, hK⟩ := hsupport v
  exact component_energy_eq_area_sub_curvature D K
    (X ∘ u.val.shape.position v) (u.val.domain v) (u.property.2.2.1 v).1
      hC hCsub hK (u.property.2.2.1 v).2.2.1

end JainFirst.Floer.V5_1.NativeCompactness
