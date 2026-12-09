module

public import JainFirst.Unconditional.Extraction.SmallEnergy.NativeReparametrization
public import JainFirst.Unconditional.Polygon.Spec.SelectedCoherence
import all JainFirst.Floer.Polygon
import all JainFirst.Floer.PerturbationConditions
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.V3.Coherence
import all JainFirst.Floer.V4.Coherence

/-!
# Boundary data of the selected polygons in a local source gauge

The real-axis derivative of a trace in the source circle lies in the circle tangent.
The selected one-form vanishes on that tangent, and the selected almost complex
structure restricts to the product structure at every point of the labelled side.
-/

public noncomputable section

open Complex Filter Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.SmallEnergy

open Floer
open JainFirst.Unconditional.Polygon
  (selectedGeometry selectedGeometry_boundaryStructureAt selectedGeometry_perturbationCoherence)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

/-- A real trace in the unit circle differentiates into the real span of the circle tangent. -/
theorem fderiv_real_eq_smul_I_of_eventually_mem_discBoundary {g : ℂ → ℂ} {t : ℝ}
    (hg : DifferentiableAt ℝ g (t : ℂ))
    (htrace : ∀ᶠ s in 𝓝 t, g (Complex.ofReal s) ∈ discBoundary) :
    ∃ r : ℝ, fderiv ℝ g (t : ℂ) (1 : ℂ) = r • (Complex.I * g (t : ℂ)) := by
  let c : ℝ → ℂ := fun s ↦ g (s : ℂ)
  let w := fderiv ℝ g (t : ℂ) (1 : ℂ)
  have hc : HasDerivAt c w t := by
    have hh := hg.hasFDerivAt.comp_hasDerivAt t
      (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt
    simpa [c, w, Function.comp_def] using hh
  have hr : HasDerivAt (fun s ↦ (c s).re) w.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc
  have hi : HasDerivAt (fun s ↦ (c s).im) w.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hc
  have hnorm : ∀ᶠ s in 𝓝 t, (c s).re * (c s).re + (c s).im * (c s).im = 1 := by
    filter_upwards [htrace] with s hs
    have h : ‖c s‖ = 1 := mem_sphere_zero_iff_norm.mp hs
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h, one_pow]
  have hconst := (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hnorm
  have hzero := ((hr.mul hr).add (hi.mul hi)).unique hconst
  let z := c t
  have hdot : z.re * w.re + z.im * w.im = 0 := by
    dsimp [z]
    linear_combination (1 / 2 : ℝ) * hzero
  have hsq : z.re * z.re + z.im * z.im = 1 := hnorm.self_of_nhds
  change ∃ r : ℝ, w = r • (Complex.I * z)
  refine ⟨w.im * z.re - w.re * z.im, Complex.ext ?_ ?_⟩
  · simp [Complex.real_smul, Complex.mul_re]
    linear_combination z.re * hdot - w.re * hsq
  · simp [Complex.real_smul, Complex.mul_im]
    linear_combination z.im * hdot - w.im * hsq

private theorem side_subset_discBoundary {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) :
    d.side i ⊆ discBoundary := by
  rintro _ ⟨t, _, rfl⟩
  rw [mem_sphere_zero_iff_norm, Complex.norm_exp_ofReal_mul_I]

section General

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : PolygonDomain n}

/-- Compatibility on the original surface gives tameness of the native readout at every
point read through the gauge. -/
theorem nativeChartStructure_tames (hω : form.IsNondegenerate) (P : PolygonData d form)
    (g : ℂ → ℂ) {q : ℝ × ℝ} (hq : g (equivRealProdCLM.symm q) ∈ d.surface) (x : M) :
    (hω.symplecticFormAt x).Tames (nativeChartStructure P g q x) :=
  (hω.tames_iff.mp (P.compatible _ hq).tames) x

end General

section Selected

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : V5.Native.HamiltonianSeedParameters)

local notation "Mₛ" => (Dart E → UnitSphere)
local notation "J₀" => V4.potentialProductStructure (Dart E)
local notation "Dₛ" => selectedGeometry G φ a

/-- The selected native structure reads the product structure at a point of the labelled side. -/
theorem selected_nativeChartStructure_eq_on_side {n : ℕ} (X : Fin (n + 2) → Option V2.Label)
    (d : PolygonDomain (n + 1)) (i : Fin (n + 2)) (g : ℂ → ℂ) {q : ℝ × ℝ}
    (hSide : g (equivRealProdCLM.symm q) ∈ d.side i) (x : Mₛ) :
    nativeChartStructure ((Dₛ).polygonData (n + 1) X d) g q x = (J₀).almostComplexStructureAt x := by
  have hJ : ((Dₛ).polygonData (n + 1) X d).complexStructure (g (equivRealProdCLM.symm q)) = J₀ :=
    selectedGeometry_boundaryStructureAt G φ a (FloerGeometry.sideLabels X i)
      n X d i ⟨_, hSide⟩ rfl
  change (((Dₛ).polygonData (n + 1) X d).complexStructure (g (equivRealProdCLM.symm q))).almostComplexStructureAt x =
    (J₀).almostComplexStructureAt x
  rw [hJ]

/-- The real coefficient of the pulled-back selected Hamiltonian vanishes along a local
real-axis trace in one of the source sides. -/
theorem selected_nativeChartHamiltonian_zero_of_boundaryTrace {n : ℕ}
    (X : Fin (n + 2) → Option V2.Label) (d : PolygonDomain (n + 1)) (i : Fin (n + 2))
    (g : ℂ → ℂ) {q : ℝ × ℝ} (hq0 : q.2 = 0)
    (hg : DifferentiableAt ℝ g (equivRealProdCLM.symm q))
    (hTrace : ∀ᶠ t in 𝓝 q.1, g (Complex.ofReal t) ∈ d.side i) (x : Mₛ) :
    nativeChartHamiltonian ((Dₛ).polygonData (n + 1) X d) g stdComplexLineReal q x = 0 := by
  have hqReal : equivRealProdCLM.symm q = (q.1 : ℂ) := by
    simp [equivRealProdCLM_symm_apply, hq0]
  have hCircle : ∀ᶠ t in 𝓝 q.1, g (Complex.ofReal t) ∈ discBoundary :=
    hTrace.mono fun _ ht ↦ side_subset_discBoundary d i ht
  obtain ⟨r, hr⟩ := fderiv_real_eq_smul_I_of_eventually_mem_discBoundary (hqReal ▸ hg) hCircle
  have hDeriv : fderiv ℝ g (equivRealProdCLM.symm q) (1 : ℂ) =
      r • (Complex.I * g (equivRealProdCLM.symm q)) := hqReal.symm ▸ hr
  have hSide : g (equivRealProdCLM.symm q) ∈ d.side i := hqReal.symm ▸ hTrace.self_of_nhds
  have hZero : (selectedGeometry G φ a).ZeroBoundaryPerturbation :=
    (selectedGeometry_perturbationCoherence G φ a).1.2.1
  have hK : ((Dₛ).polygonData (n + 1) X d).hamiltonianForm (g (equivRealProdCLM.symm q)) x
      (Complex.I * g (equivRealProdCLM.symm q)) = 0 := by
    rw [PolygonData.hamiltonianForm_apply]
    exact hZero (n + 1) X d i _ hSide x
  calc
    _ = ((Dₛ).polygonData (n + 1) X d).hamiltonianForm (g (equivRealProdCLM.symm q)) x
        (fderiv ℝ g (equivRealProdCLM.symm q) (1 : ℂ)) := by
      rw [nativeChartHamiltonian_apply ((Dₛ).polygonData (n + 1) X d) g hg stdComplexLineReal x,
        equivRealProdCLM_symm_stdComplexLineReal, PolygonData.hamiltonianForm_apply]
    _ = 0 := by rw [hDeriv, map_smul, hK, smul_zero]

/-- The two prescribed boundary readings hold on an open real-coordinate chart whose
edge maps into a single labelled source side. -/
theorem selected_nativeChart_boundaryData {n : ℕ} (X : Fin (n + 2) → Option V2.Label)
    (d : PolygonDomain (n + 1)) (i : Fin (n + 2)) (g : ℂ → ℂ) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U)
    (hEdge : ∀ q ∈ U, q.2 = 0 → g (equivRealProdCLM.symm q) ∈ d.side i)
    {q : ℝ × ℝ} (hq : q ∈ U) (hq0 : q.2 = 0)
    (hg : DifferentiableAt ℝ g (equivRealProdCLM.symm q)) (x : Mₛ) :
    nativeChartStructure ((Dₛ).polygonData (n + 1) X d) g q x = (J₀).almostComplexStructureAt x ∧
      nativeChartHamiltonian ((Dₛ).polygonData (n + 1) X d) g stdComplexLineReal q x = 0 := by
  have hqPair : (q.1, (0 : ℝ)) = q := Prod.ext rfl hq0.symm
  have hline : ContinuousAt (fun t : ℝ ↦ (t, (0 : ℝ))) q.1 :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hnear : ∀ᶠ t in 𝓝 q.1, (t, (0 : ℝ)) ∈ U :=
    hline.preimage_mem_nhds (hU.mem_nhds (hqPair.symm ▸ hq))
  have hTrace : ∀ᶠ t in 𝓝 q.1, g (Complex.ofReal t) ∈ d.side i := by
    filter_upwards [hnear] with t ht
    simpa [equivRealProdCLM_symm_apply] using hEdge (t, 0) ht rfl
  exact ⟨selected_nativeChartStructure_eq_on_side G φ a X d i g (hEdge q hq hq0) x,
    selected_nativeChartHamiltonian_zero_of_boundaryTrace G φ a X d i g hq0 hg hTrace x⟩

end Selected

end JainFirst.Unconditional.Extraction.SmallEnergy
