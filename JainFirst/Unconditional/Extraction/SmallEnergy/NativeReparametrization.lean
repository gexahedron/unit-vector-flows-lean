module

public import JainFirst.Unconditional.Extraction.SmallEnergy.Normalization
public import JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryEnergy
public import JainFirst.Floer.V4.Coherence
public import JainFirst.Floer.PolygonDataTransport
import JainFirst.DiscBoundaryExpansionEmbedding
import TauCeti.Geometry.Symplectic.JHolomorphic.RealChart
import Mathlib.MeasureTheory.Function.Jacobian
import all JainFirst.Floer.Disc
import all JainFirst.Floer.V4.Coherence
import all TauCeti.Analysis.Complex.RealChart

/-! The reparametrized equation, labelled boundary, and energy of an actual native polygon. -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.SmallEnergy

open JainFirst.Floer
open TauCeti.Complex (realChart realChart_apply equivRealProdCLM_symm_realChart
  hasFDerivAt_realChart det_fderiv_realChart)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Point" => (ℝ × ℝ)
local notation "R" => stdComplexLineReal
local notation "T" => stdComplexLineImag

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : PolygonDomain n}
  {P : PolygonData d form} {L : Fin (n + 1) → Set M} {chord : Fin (n + 1) → C(ChordInterval, M)}

/-- Read the original polygon in the real coordinates of a new source gauge. -/
def nativeChartMap (u : Polygon P L chord) (g : ℂ → ℂ) : Point → M :=
  toReal (u.toFun ∘ g)

/-- Evaluate the actual target structure at the point of the original source. -/
def nativeChartStructure (P : PolygonData d form) (g : ℂ → ℂ) :
    Point → (x : M) → AlmostComplexStructure (TangentSpace I x) :=
  toRealStructure (P.complexStructure ∘ g)

/-- The native Hamiltonian one-form pulled back along the actual source gauge. -/
def nativeChartHamiltonian (P : PolygonData d form) (g : ℂ → ℂ) (v : Point) :
    Point → M → ℝ :=
  TauCeti.Floer.perturbationPullback (realChart g)
    (toReal P.hamiltonianReal) (toReal P.hamiltonianImag) v

/-- The actual Floer density in the real coordinates of the new source. -/
def nativeChartEnergy (u : Polygon P L chord) (g : ℂ → ℂ) : Point → ℝ :=
  form.floerEnergyDensity (nativeChartHamiltonian P g R) (nativeChartHamiltonian P g T)
    (nativeChartMap u g)

/-- The same pulled-back one-form before reading the source in real coordinates. -/
def nativeComplexHamiltonian (P : PolygonData d form) (g : ℂ → ℂ) (v : ℂ) : ℂ → M → ℝ :=
  fun z x ↦ P.hamiltonianForm (g z) x (fderiv ℝ g z v)

private theorem nativeChartMap_eq_comp (u : Polygon P L chord) (g : ℂ → ℂ) :
    nativeChartMap u g = toReal u.toFun ∘ realChart g := by
  funext z
  simp only [nativeChartMap, toReal, Function.comp_apply, equivRealProdCLM_symm_realChart]

/-- The two coefficients at a real tangent vector are the corresponding components of the
ordinary real derivative of the gauge. This formula applies at a smooth boundary point. -/
theorem nativeChartHamiltonian_apply (P : PolygonData d form) (g : ℂ → ℂ) {q : Point}
    (hg : DifferentiableAt ℝ g (equivRealProdCLM.symm q)) (v : Point) (x : M) :
    nativeChartHamiltonian P g v q x =
      let w := fderiv ℝ g (equivRealProdCLM.symm q) (equivRealProdCLM.symm v)
      w.re * P.hamiltonianReal (g (equivRealProdCLM.symm q)) x +
        w.im * P.hamiltonianImag (g (equivRealProdCLM.symm q)) x := by
  have h := equivRealProdCLM.hasFDerivAt.comp q
    (hg.hasFDerivAt.comp q equivRealProdCLM.symm.hasFDerivAt)
  have hder : fderiv ℝ (realChart g) q v =
      equivRealProdCLM (fderiv ℝ g (equivRealProdCLM.symm q) (equivRealProdCLM.symm v)) := by
    rw [show fderiv ℝ (realChart g) q = _ from h.fderiv]
    rfl
  rw [nativeChartHamiltonian, TauCeti.Floer.perturbationPullback_apply, hder]
  simp only [toReal, equivRealProdCLM_symm_realChart, equivRealProdCLM_apply]

theorem nativeChartHamiltonian_eq_toReal (P : PolygonData d form) (g : ℂ → ℂ) {q : Point}
    (hg : DifferentiableAt ℝ g (equivRealProdCLM.symm q)) (v : Point) :
    nativeChartHamiltonian P g v q =
      toReal (nativeComplexHamiltonian P g (equivRealProdCLM.symm v)) q := by
  funext x
  rw [nativeChartHamiltonian_apply P g hg v x]
  exact (P.hamiltonianForm_apply _ _ _).symm

/-- A smooth extension of a component gauge reads the same Hamiltonian one-form as its
closed-disc within derivative, including on the labelled edges. -/
theorem nativeChartHamiltonian_eq_componentHamiltonian {O : Type} {labels : O → Set M}
    (A : FloerGeometry (form := form) labels) {k : ℕ} (X : Fin (k + 2) → O)
    (d₀ : PolygonDomain (k + 1)) (φ : DiscAutomorphism) {g : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ closedDisc) (hg : DifferentiableAt ℝ g z) (heq : EqOn g φ.toFun closedDisc)
    (v : ℂ) (x : M) :
    nativeChartHamiltonian (A.polygonData (k + 1) X d₀) g (equivRealProdCLM v)
        (equivRealProdCLM z) x = V4.componentHamiltonian A X d₀ φ v z x := by
  have hd : fderivWithin ℝ φ.toFun closedDisc z = fderiv ℝ g z := by
    calc
      _ = fderivWithin ℝ g closedDisc z := fderivWithin_congr' heq.symm hz
      _ = _ := hg.hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (DiscAutomorphism.uniqueDiffOn_closedDisc z hz)
  rw [nativeChartHamiltonian_apply _ _ (by simpa only [ContinuousLinearEquiv.symm_apply_apply]
      using hg), V4.componentHamiltonian]
  simp only [ContinuousLinearEquiv.symm_apply_apply, heq hz, hd]

private theorem polygon_mdifferentiableAt (u : Polygon P L chord) {z : ℂ} (hz : z ∈ openDisc) :
    MDifferentiableAt 𝓘(ℝ, ℂ) I u.toFun z :=
  ((u.smooth.mono (DiscBoundaryExpansion.openDisc_subset_surface d)).contMDiffAt
    (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)

private theorem polygon_fibreHamiltonians_mdifferentiableAt (P : PolygonData d form)
    {z : ℂ} (hz : z ∈ openDisc) (x : M) :
    MDifferentiableAt I 𝓘(ℝ) (P.hamiltonianReal z) x ∧
      MDifferentiableAt I 𝓘(ℝ) (P.hamiltonianImag z) x := by
  have hi : ContMDiff I (𝓘(ℝ, ℂ).prod I) ∞ (fun y : M ↦ (z, y)) :=
    contMDiff_const.prodMk contMDiff_id
  have hm : MapsTo (fun y : M ↦ (z, y)) univ (d.surface ×ˢ univ) :=
    fun y _ ↦ ⟨DiscBoundaryExpansion.openDisc_subset_surface d hz, mem_univ y⟩
  exact ⟨((P.smoothReal.comp hi.contMDiffOn hm).contMDiffAt univ_mem).mdifferentiableAt (by simp),
    ((P.smoothImag.comp hi.contMDiffOn hm).contMDiffAt univ_mem).mdifferentiableAt (by simp)⟩

private theorem polygon_toReal_mdifferentiableAt (u : Polygon P L chord) {q : Point}
    (hq : equivRealProdCLM.symm q ∈ openDisc) :
    MDifferentiableAt 𝓘(ℝ, Point) I (toReal u.toFun) q := by
  have he : MDifferentiableAt 𝓘(ℝ, Point) 𝓘(ℝ, ℂ) (equivRealProdCLM.symm : Point → ℂ) q :=
    mdifferentiableAt_iff_differentiableAt.2 equivRealProdCLM.symm.differentiableAt
  exact (polygon_mdifferentiableAt u hq).comp q he

/-- The reparametrized polygon remains smooth on any patch mapped into the punctured disc,
including a patch that meets an ordinary labelled edge. -/
theorem nativeChart_smoothOn (u : Polygon P L chord) (g : ℂ → ℂ) {S : Set Point}
    (hg : ContDiffOn ℝ ∞ (toReal g) S) (hS : MapsTo (toReal g) S d.surface) :
    ContMDiffOn 𝓘(ℝ, Point) I ∞ (nativeChartMap u g) S :=
  u.smooth.comp (contMDiffOn_iff_contDiffOn.2 hg) hS

/-- A source edge mapped into the actual side of the polygon has the actual boundary label. -/
theorem nativeChart_onSide (u : Polygon P L chord) (g : ℂ → ℂ) (i : Fin (n + 1))
    {S : Set Point} (hS : MapsTo (toReal g) S (d.side i)) :
    MapsTo (nativeChartMap u g) S (L i) :=
  (u.onSide i).comp hS

/-- The actual polygon equation in the real coordinates of a holomorphic source gauge. -/
theorem nativeChart_solvesAt (u : Polygon P L chord) (g : ℂ → ℂ) {q : Point} {g' : ℂ}
    (hg : HasDerivAt g g' (equivRealProdCLM.symm q))
    (hq : g (equivRealProdCLM.symm q) ∈ openDisc) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (nativeChartStructure P g q (nativeChartMap u g q))
      (form.perturbedMFDeriv (nativeChartHamiltonian P g R) (nativeChartHamiltonian P g T)
        (nativeChartMap u g) q).toLinearMap := by
  have hq' : equivRealProdCLM.symm (realChart g q) ∈ openDisc := by
    rwa [equivRealProdCLM_symm_realChart]
  have hu := polygon_toReal_mdifferentiableAt u hq'
  obtain ⟨hKr, hKi⟩ := polygon_fibreHamiltonians_mdifferentiableAt P hq'
    (toReal u.toFun (realChart g q))
  have he := (isComplexLinearMap_toReal_iff P.hamiltonianReal P.hamiltonianImag
    P.complexStructure (polygon_mdifferentiableAt u hq')).2 (polygon_solvesAt u hq')
  rw [nativeChartMap_eq_comp]
  have hJ (x : M) : nativeChartStructure P g q x =
      toRealStructure P.complexStructure (realChart g q) x := by
    simp only [nativeChartStructure, toRealStructure, Function.comp_apply,
      equivRealProdCLM_symm_realChart]
  rw [hJ]
  exact form.isComplexLinearMap_perturbedMFDeriv_perturbationPullback
    (hasFDerivAt_realChart hg).differentiableAt hu hKr hKi
    (isComplexLinearMap_fderiv_realChart hg) he

/-- The actual polygon density is multiplied by the squared modulus of the complex derivative. -/
theorem nativeChart_energyDensity (u : Polygon P L chord) (g : ℂ → ℂ) {q : Point} {g' : ℂ}
    (hg : HasDerivAt g g' (equivRealProdCLM.symm q))
    (hq : g (equivRealProdCLM.symm q) ∈ openDisc) :
    nativeChartEnergy u g q = Complex.normSq g' *
      P.energyDensity u.toFun (g (equivRealProdCLM.symm q)) := by
  have hq' : equivRealProdCLM.symm (realChart g q) ∈ openDisc := by
    rwa [equivRealProdCLM_symm_realChart]
  have hu := polygon_toReal_mdifferentiableAt u hq'
  obtain ⟨hKr, hKi⟩ := polygon_fibreHamiltonians_mdifferentiableAt P hq'
    (toReal u.toFun (realChart g q))
  rw [nativeChartEnergy, nativeChartMap_eq_comp, nativeChartHamiltonian, nativeChartHamiltonian,
    form.floerEnergyDensity_perturbationPullback (hasFDerivAt_realChart hg).differentiableAt
      hu hKr hKi, det_fderiv_realChart hg,
    floerEnergyDensity_toReal P.hamiltonianReal P.hamiltonianImag (polygon_mdifferentiableAt u hq'),
    ← polygonData_energyDensity_eq, equivRealProdCLM_symm_realChart]

private theorem nativeComplex_toReal_perturbedMFDeriv (u : Polygon P L chord) (g : ℂ → ℂ)
    {q : Point} (hg : DifferentiableAt ℝ g (equivRealProdCLM.symm q)) :
    form.perturbedMFDeriv (toReal (nativeComplexHamiltonian P g 1))
        (toReal (nativeComplexHamiltonian P g Complex.I)) (toReal (u.toFun ∘ g)) q =
      form.perturbedMFDeriv (nativeChartHamiltonian P g R) (nativeChartHamiltonian P g T)
        (nativeChartMap u g) q := by
  have hr := nativeChartHamiltonian_eq_toReal P g hg R
  have ht := nativeChartHamiltonian_eq_toReal P g hg T
  rw [equivRealProdCLM_symm_stdComplexLineReal] at hr
  rw [equivRealProdCLM_symm_stdComplexLineImag] at ht
  apply ContinuousLinearMap.ext
  intro v
  simp only [SmoothTwoForm.perturbedMFDeriv_apply, nativeChartMap, hr, ht]

private theorem nativeComplex_mdifferentiableAt (u : Polygon P L chord) (g : ℂ → ℂ)
    {q : Point} {g' : ℂ} (hg : HasDerivAt g g' (equivRealProdCLM.symm q))
    (hq : g (equivRealProdCLM.symm q) ∈ openDisc) :
    MDifferentiableAt 𝓘(ℝ, ℂ) I (u.toFun ∘ g) (equivRealProdCLM.symm q) :=
  (polygon_mdifferentiableAt u hq).comp _
    ((hg.hasFDerivAt.restrictScalars ℝ).differentiableAt.mdifferentiableAt)

/-- The literal native equation with the pulled-back complex coefficients. -/
theorem nativeComplex_solvesAt (u : Polygon P L chord) (g : ℂ → ℂ) {z g' : ℂ}
    (hg : HasDerivAt g g' z) (hz : g z ∈ openDisc) :
    SolvesAt form (nativeComplexHamiltonian P g 1) (nativeComplexHamiltonian P g Complex.I)
      (P.complexStructure ∘ g) (u.toFun ∘ g) z := by
  let q := equivRealProdCLM z
  have hq : equivRealProdCLM.symm q = z := equivRealProdCLM.symm_apply_apply z
  have hg' : HasDerivAt g g' (equivRealProdCLM.symm q) := hq.symm ▸ hg
  have hz' : g (equivRealProdCLM.symm q) ∈ openDisc := by rwa [hq]
  have he := nativeChart_solvesAt u g hg' hz'
  rw [← nativeComplex_toReal_perturbedMFDeriv u g
    (hg'.hasFDerivAt.restrictScalars ℝ).differentiableAt] at he
  have hu := nativeComplex_mdifferentiableAt u g hg' hz'
  exact hq ▸ (isComplexLinearMap_toReal_iff (nativeComplexHamiltonian P g 1)
    (nativeComplexHamiltonian P g Complex.I) (P.complexStructure ∘ g) hu).mp he

private theorem nativeChartEnergy_eq_nativeComplex (u : Polygon P L chord) (g : ℂ → ℂ)
    {q : Point} {g' : ℂ} (hg : HasDerivAt g g' (equivRealProdCLM.symm q))
    (hq : g (equivRealProdCLM.symm q) ∈ openDisc) :
    nativeChartEnergy u g q = perturbedDensity form (nativeComplexHamiltonian P g 1)
      (nativeComplexHamiltonian P g Complex.I) (u.toFun ∘ g) (equivRealProdCLM.symm q) := by
  have hu := nativeComplex_mdifferentiableAt u g hg hq
  have he := floerEnergyDensity_toReal (form := form) (nativeComplexHamiltonian P g 1)
    (nativeComplexHamiltonian P g Complex.I) hu
  rw [SmoothTwoForm.floerEnergyDensity_def] at he
  rw [nativeChartEnergy, SmoothTwoForm.floerEnergyDensity_def,
    ← nativeComplex_toReal_perturbedMFDeriv u g (hg.hasFDerivAt.restrictScalars ℝ).differentiableAt]
  exact he

/-- The conformal Jacobian identity for the native complex density. -/
theorem nativeComplex_energyDensity (u : Polygon P L chord) (g : ℂ → ℂ) {z g' : ℂ}
    (hg : HasDerivAt g g' z) (hz : g z ∈ openDisc) :
    perturbedDensity form (nativeComplexHamiltonian P g 1) (nativeComplexHamiltonian P g Complex.I)
      (u.toFun ∘ g) z = Complex.normSq g' * P.energyDensity u.toFun (g z) := by
  let q := equivRealProdCLM z
  have hq : equivRealProdCLM.symm q = z := equivRealProdCLM.symm_apply_apply z
  have hg' : HasDerivAt g g' (equivRealProdCLM.symm q) := hq.symm ▸ hg
  have hz' : g (equivRealProdCLM.symm q) ∈ openDisc := by rwa [hq]
  simpa only [hq] using (nativeChartEnergy_eq_nativeComplex u g hg' hz').symm.trans
    (nativeChart_energyDensity u g hg' hz')

/-- Energy on an injective interior gauge patch is integrable and is exactly the original
polygon energy over its image. -/
theorem nativeChart_energyOn (u : Polygon P L chord) (g : ℂ → ℂ) {S : Set Point}
    (hS : MeasurableSet S) (hinj : InjOn (toReal g) S)
    (hg : ∀ q ∈ S, DifferentiableAt ℂ g (equivRealProdCLM.symm q))
    (hm : MapsTo (toReal g) S openDisc) :
    IntegrableOn (nativeChartEnergy u g) S ∧
      (∫ q in S, nativeChartEnergy u g q) =
        ∫ z in toReal g '' S, P.energyDensity u.toFun z := by
  let f := toReal (P.energyDensity u.toFun)
  have hinj' : InjOn (realChart g) S := by
    intro p hp q hq h
    exact hinj hp hq (equivRealProdCLM.injective (by simpa only [realChart_apply, toReal] using h))
  have himg : equivRealProdCLM ⁻¹' (realChart g '' S) = toReal g '' S := by
    ext z
    constructor
    · rintro ⟨q, hq, hz⟩
      exact ⟨q, hq, equivRealProdCLM.injective (by simpa only [realChart_apply, toReal] using hz)⟩
    · rintro ⟨q, hq, hz⟩
      exact ⟨q, hq, by simpa only [realChart_apply, toReal] using congrArg equivRealProdCLM hz⟩
  have hf : f ∘ equivRealProdCLM = P.energyDensity u.toFun := by
    funext z
    exact toReal_apply (P.energyDensity u.toFun) z
  have hem := equivRealProdCLM.toHomeomorph.measurableEmbedding
  have hvol : MeasurePreserving equivRealProdCLM := Complex.volume_preserving_equiv_real_prod
  have hfi : IntegrableOn f (realChart g '' S) := by
    apply (hvol.integrableOn_comp_preimage hem).1
    rw [himg, hf]
    exact u.finiteEnergy.mono_set (image_subset_iff.mpr hm)
  have hD (q : Point) (hq : q ∈ S) :
      HasFDerivWithinAt (realChart g) (fderiv ℝ (realChart g) q) S q :=
    (hasFDerivAt_realChart (hg q hq).hasDerivAt).differentiableAt.hasFDerivAt.hasFDerivWithinAt
  have hE (q : Point) (hq : q ∈ S) :
      |(fderiv ℝ (realChart g) q).det| • f (realChart g q) = nativeChartEnergy u g q := by
    have h := (hg q hq).hasDerivAt
    rw [det_fderiv_realChart h, abs_of_nonneg (Complex.normSq_nonneg _),
      nativeChart_energyDensity u g h (hm hq)]
    simp only [f, smul_eq_mul, toReal, equivRealProdCLM_symm_realChart]
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  refine ⟨((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS hD hinj' f).mp hfi)
    |>.congr_fun hE hS, ?_⟩
  calc
    (∫ q in S, nativeChartEnergy u g q) =
        ∫ q in S, |(fderiv ℝ (realChart g) q).det| • f (realChart g q) :=
      setIntegral_congr_fun hS fun q hq ↦ (hE q hq).symm
    _ = ∫ w in realChart g '' S, f w :=
      (integral_image_eq_integral_abs_det_fderiv_smul volume hS hD hinj' f).symm
    _ = _ := by
      rw [← hvol.setIntegral_preimage_emb hem f, himg]
      exact integral_congr_ae (ae_of_all _ (congrFun hf))

/-- The real edge of a half-plane patch contributes zero measure. Thus integrability and the
exact image integral on its positive half also give the intrinsic energy on the closed half. -/
theorem nativeChart_energyOn_halfPlane (u : Polygon P L chord) (g : ℂ → ℂ) {S : Set Point}
    (hS : MeasurableSet S) (hinj : InjOn (toReal g) (S ∩ {q | 0 < q.2}))
    (hg : ∀ q ∈ S ∩ {q | 0 < q.2}, DifferentiableAt ℂ g (equivRealProdCLM.symm q))
    (hm : MapsTo (toReal g) (S ∩ {q | 0 < q.2}) openDisc) :
    IntegrableOn (nativeChartEnergy u g) (S ∩ upperHalf) ∧
      (∫ q in S ∩ upperHalf, nativeChartEnergy u g q) =
        ∫ z in toReal g '' (S ∩ {q | 0 < q.2}), P.energyDensity u.toFun z := by
  have hnull : ∀ᵐ q : Point, q.2 ≠ 0 := by
    rw [ae_iff]
    simpa using volume_setOf_snd_eq_zero
  have hAE : S ∩ upperHalf =ᵐ[(volume : Measure Point)] S ∩ {q | 0 < q.2} := by
    filter_upwards [hnull] with q hq
    change (q ∈ S ∧ 0 ≤ q.2) ↔ (q ∈ S ∧ 0 < q.2)
    exact and_congr_right (fun _ ↦ ⟨fun h ↦ lt_of_le_of_ne h hq.symm, le_of_lt⟩)
  have hp := nativeChart_energyOn u g
    (hS.inter (isOpen_lt continuous_const continuous_snd).measurableSet) hinj hg hm
  have hm' := Measure.restrict_congr_set hAE
  simpa only [IntegrableOn, hm'] using hp

end JainFirst.Unconditional.Extraction.SmallEnergy
