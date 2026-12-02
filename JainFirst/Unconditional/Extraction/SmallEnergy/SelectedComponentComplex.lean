module

public import JainFirst.Unconditional.Extraction.SmallEnergy.NativeReparametrization
public import JainFirst.Unconditional.Extraction.SmallEnergy.ComponentJets
public import JainFirst.Unconditional.Extraction.SmallEnergy.SelectedComponentInterior
public import JainFirst.Unconditional.Extraction.SmallEnergy.SelectedComponentBoundary
import JainFirst.Native.CompactnessEnergy
import JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryChartFree
import JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryDensity
import TauCeti.Analysis.Complex.Basic
import all JainFirst.Floer.Polygon
import all JainFirst.Unconditional.Extraction.SmallEnergy.Normalization

/-! The selected component estimates on complex balls and relative half-discs. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction.SmallEnergy

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Point" => (ℝ × ℝ)
local notation "coords" => Complex.equivRealProdCLM
set_option quotPrecheck false in
local notation "Hℂ" => ({z : ℂ | 0 ≤ z.im})
set_option quotPrecheck false in
local notation "positiveℂ" => ({z : ℂ | 0 < z.im})
set_option quotPrecheck false in
local notation "positiveℝ" => ({q : Point | 0 < q.2})

private theorem complex_im_of_realCoordinates (q : Point) : (equivRealProdCLM.symm q).im = q.2 := by
  simp [Complex.equivRealProdCLM_symm_apply]

private theorem realSquare_mapsTo_complexBall (z : ℂ) (r : ℝ) :
    MapsTo equivRealProdCLM.symm (ball (coords z) (r / 2)) (ball z r) := by
  intro q hq
  have h := dist_equivRealProdCLM_symm_le q (coords z)
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  exact mem_ball.2 (h.trans_lt (by linarith [mem_ball.1 hq]))

private theorem norm_complexCoordinates_le_one : ‖equivRealProdCLM.toContinuousLinearMap‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
  change ‖coords w‖ ≤ 1 * ‖w‖
  simpa only [one_mul, map_zero, dist_zero_right] using
    Complex.dist_equivRealProdCLM_le w (0 : Point)

private theorem norm_fderivWithin_toReal_le {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (v : ℂ → W) {S : Set Point} (hS : UniqueDiffOn ℝ S) {z : ℂ} (hz : coords z ∈ S) :
    ‖fderivWithin ℝ v (coords ⁻¹' S) z‖ ≤ ‖fderivWithin ℝ (toReal v) S (coords z)‖ := by
  have hDiff := (equivRealProdCLM.uniqueDiffOn_preimage_iff.mpr hS) z hz
  have he := equivRealProdCLM.comp_right_fderivWithin (f := toReal v) hDiff
  rw [show toReal v ∘ (coords : ℂ → Point) = v from funext (toReal_apply v)] at he
  rw [he]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) norm_complexCoordinates_le_one)

private theorem norm_fderiv_toReal_le {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (v : ℂ → W) (z : ℂ) : ‖fderiv ℝ v z‖ ≤ ‖fderiv ℝ (toReal v) (coords z)‖ := by
  simpa only [preimage_univ, fderivWithin_univ] using
    norm_fderivWithin_toReal_le v uniqueDiffOn_univ (mem_univ (coords z))

private theorem rescale_square_bound {r C mR mC p : ℝ} (hC : 0 ≤ C) (hMass : mR ≤ mC)
    (h : (r / 2) ^ 2 * p ≤ C * mR) : r ^ 2 * p ≤ (4 * C) * mC := by
  calc
    _ = 4 * ((r / 2) ^ 2 * p) := by ring
    _ ≤ 4 * (C * mR) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hMass (mul_nonneg (by norm_num) hC)

private theorem componentGauge_mapsTo_openDisc (f : DiscAutomorphism) {g : ℂ → ℂ}
    {S : Set ℂ} (h : MapsTo g S openDisc) : MapsTo (componentGaugeExtension f ∘ g) S openDisc := by
  intro z hz
  change componentGaugeExtension f (g z) ∈ openDisc
  rw [componentGaugeExtension_eqOn f (ball_subset_closedBall (h hz))]
  exact f.interior (h hz)

section Energy

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : PolygonDomain n} {P : PolygonData d form}
  {L : Fin (n + 1) → Set M} {chord : Fin (n + 1) → C(ChordInterval, M)}

private theorem polygonEnergy_mono (u : Polygon P L chord) {S T : Set ℂ}
    (hST : S ⊆ T) (hT : T ⊆ openDisc) :
    (∫ w in S, P.energyDensity u.toFun w) ≤ ∫ w in T, P.energyDensity u.toFun w := by
  have h : ∀ᵐ w ∂(volume.restrict openDisc), 0 ≤ P.energyDensity u.toFun w :=
    ae_restrict_of_forall_mem isOpen_ball.measurableSet
      (fun _ hw ↦ NativeCompactness.polygon_energyDensity_nonneg P u hw)
  exact setIntegral_mono_set (u.finiteEnergy.mono_set hT)
    (h.filter_mono (ae_mono (Measure.restrict_mono_set volume hT))) (Eventually.of_forall hST)

private theorem nativeComplex_energy_eq_real (u : Polygon P L chord) (f : ℂ → ℂ) {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hz : f z ∈ openDisc) :
    perturbedDensity form (nativeComplexHamiltonian P f 1) (nativeComplexHamiltonian P f Complex.I)
      (u.toFun ∘ f) z = nativeChartEnergy u f (coords z) := by
  have hf' : HasDerivAt f (deriv f z) (equivRealProdCLM.symm (coords z)) := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hf.hasDerivAt
  have hz' : f (equivRealProdCLM.symm (coords z)) ∈ openDisc := by
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  rw [nativeComplex_energyDensity u f hf.hasDerivAt hz, nativeChart_energyDensity u f hf' hz',
    ContinuousLinearEquiv.symm_apply_apply]

omit [IsManifold I ∞ M] in
private theorem mfderivWithin_toReal_complexHalf (w : ℂ → M) {z : ℂ} (hz : z ∈ Hℂ)
    (v : Point) :
    mfderivWithin 𝓘(ℝ, Point) I (toReal w) upperHalf (coords z) v =
      mfderivWithin 𝓘(ℝ, ℂ) I w Hℂ z (equivRealProdCLM.symm v) := by
  by_cases hw : MDifferentiableWithinAt 𝓘(ℝ, ℂ) I w Hℂ z
  · have he : MDifferentiableAt 𝓘(ℝ, Point) 𝓘(ℝ, ℂ) (equivRealProdCLM.symm : Point → ℂ)
        (coords z) :=
      mdifferentiableAt_iff_differentiableAt.2 equivRealProdCLM.symm.differentiableAt
    have hmap : MapsTo equivRealProdCLM.symm upperHalf Hℂ := by
      intro p hp
      change 0 ≤ (equivRealProdCLM.symm p).im
      rwa [complex_im_of_realCoordinates]
    have hdiff := uniqueDiffOn_upperHalf (coords z) hz
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, Point) upperHalf (coords z) :=
      uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hdiff
    have hh := mfderivWithin_comp_of_eq hw he.mdifferentiableWithinAt hmap hu
      (equivRealProdCLM.symm_apply_apply z)
    rw [mfderivWithin_eq_fderivWithin,
      equivRealProdCLM.symm.hasFDerivAt.hasFDerivWithinAt.fderivWithin hdiff] at hh
    exact DFunLike.congr_fun hh v
  · have hnot : ¬ MDifferentiableWithinAt 𝓘(ℝ, Point) I (toReal w) upperHalf (coords z) := by
      intro h
      have he : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Point) (coords : ℂ → Point) z :=
        mdifferentiableAt_iff_differentiableAt.2 equivRealProdCLM.differentiableAt
      have hc := h.comp z he.mdifferentiableWithinAt (show MapsTo coords Hℂ upperHalf from fun _ hp ↦ hp)
      rw [show toReal w ∘ (coords : ℂ → Point) = w from funext (toReal_apply w)] at hc
      exact hw hc
    rw [mfderivWithin_zero_of_not_mdifferentiableWithinAt hnot,
      mfderivWithin_zero_of_not_mdifferentiableWithinAt hw]
    rfl

/-- The native perturbed density using the complex within-half-plane derivative. -/
def nativeComplexEnergyWithin (u : Polygon P L chord) (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  let w := u.toFun ∘ f
  form.eval₂ (w z)
    (mfderivWithin 𝓘(ℝ, ℂ) I w Hℂ z (1 : ℂ) -
      form.hamiltonianVectorField (nativeComplexHamiltonian P f 1 z) (w z))
    (mfderivWithin 𝓘(ℝ, ℂ) I w Hℂ z Complex.I -
      form.hamiltonianVectorField (nativeComplexHamiltonian P f Complex.I z) (w z))

private theorem nativeComplexEnergyWithin_eq_real (u : Polygon P L chord) (f : ℂ → ℂ) {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hz : z ∈ Hℂ) :
    nativeComplexEnergyWithin u f z = floerEnergyDensityWithin form
      (nativeChartHamiltonian P f stdComplexLineReal) (nativeChartHamiltonian P f stdComplexLineImag)
      (nativeChartMap u f) upperHalf (coords z) := by
  have hf' : DifferentiableAt ℝ f (equivRealProdCLM.symm (coords z)) := by
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  have hR := nativeChartHamiltonian_eq_toReal P f hf' stdComplexLineReal
  have hT := nativeChartHamiltonian_eq_toReal P f hf' stdComplexLineImag
  simp only [equivRealProdCLM_symm_stdComplexLineReal, equivRealProdCLM_symm_stdComplexLineImag,
    toReal_apply] at hR hT
  have hd := mfderivWithin_toReal_complexHalf (I := I) (u.toFun ∘ f) hz
  simp only [nativeComplexEnergyWithin, floerEnergyDensityWithin, perturbedMFDerivWithin_apply,
    nativeChartMap]
  rw [hd stdComplexLineReal, hd stdComplexLineImag, equivRealProdCLM_symm_stdComplexLineReal,
    equivRealProdCLM_symm_stdComplexLineImag, hR, hT, toReal_apply]
  simp only [stdComplexLineReal_eq, stdComplexLineImag_eq, zero_smul, one_smul, sub_zero]

end Energy

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (χ : ∀ v, Fin 3 ≃ G.Incident v) (a : V5.Native.HamiltonianSeedParameters)

local notation "Dt" => Dart E
local notation "Mₛ" => (Dt → UnitSphere)
local notation "Dₛ" => Polygon.selectedGeometry G χ a
local notation "ω" => sphereProductForm Dt

/-- The selected interior component estimate on true complex balls in the fixed gauge.
Its mass is native polygon energy on the exact image of the complex ball. -/
theorem selectedComponent_smallEnergy_interior_complex {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (X : Fin (n + 2) → Option V2.Label) (Y : Fin (m + 2) → Option V2.Label)
    (ds : ℕ → PolygonDomain (n + 1)) (d : PolygonDomain (m + 1))
    (φ : ℕ → DiscAutomorphism) {π : Fin (n + 2) → Fin (m + 2)}
    (hφ : V4.ComponentLimit X Y ds d φ π)
    (g : ℂ → ℂ) {U W : Set ℂ} (hU : IsOpen U) (hW : IsCompact W) (hWU : W ⊆ U)
    (hg : ∀ q ∈ U, ContDiffAt ℝ ∞ g q) (hhol : ∀ q ∈ U, DifferentiableAt ℂ g q)
    (hmap : MapsTo g U openDisc) (hinj : InjOn g U) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ (k : ℕ),
      ∀ (chord : Fin (n + 2) → C(ChordInterval, Mₛ))
        (u : Polygon ((Dₛ).polygonData (n + 1) X (ds k))
          (fun i ↦ V2.decoratedLabels G (FloerGeometry.sideLabels X i)) chord)
        ⦃z : ℂ⦄ ⦃r : ℝ⦄, 0 < r → ball z r ⊆ W →
      let f := componentGaugeExtension (φ k) ∘ g
      let P := (Dₛ).polygonData (n + 1) X (ds k)
      let mass := r ^ 2 + ∫ y in f '' ball z r, P.energyDensity u.toFun y
      mass < δ → r ^ 2 * ‖fderiv ℝ (V4.sphereProductInclusion Dt ∘ u.toFun ∘ f) z‖ ^ 2 ≤ C * mass ∧
        r ^ 2 * perturbedDensity (ω) (nativeComplexHamiltonian P f 1) (nativeComplexHamiltonian P f Complex.I)
          (u.toFun ∘ f) z ≤ C * mass := by
  obtain ⟨δ, hδ, C, hC, hbound⟩ := selectedComponent_smallEnergy_interior G χ a hn hm X Y ds d φ hφ g
    (U := equivRealProdCLM.symm ⁻¹' U) (W := equivRealProdCLM.symm ⁻¹' W)
    (hU.preimage equivRealProdCLM.symm.continuous)
    (equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 hW) (preimage_mono hWU)
    (fun q hq ↦ hg _ hq) (fun q hq ↦ hhol _ hq) (fun _ hq ↦ hmap hq)
    (fun _ hp _ hq he ↦ equivRealProdCLM.symm.injective (hinj hp hq he))
  refine ⟨δ, hδ, 4 * C, by positivity, ?_⟩
  intro k chord u z r hr hBall
  dsimp only
  intro hSmall
  let f := componentGaugeExtension (φ k) ∘ g
  let P := (Dₛ).polygonData (n + 1) X (ds k)
  let S := ball (coords z) (r / 2)
  let T := ball z r
  have hST : MapsTo equivRealProdCLM.symm S T := realSquare_mapsTo_complexBall z r
  have hSquare : S ⊆ equivRealProdCLM.symm ⁻¹' W := fun _ hq ↦ hBall (hST hq)
  have hTU : T ⊆ U := hBall.trans hWU
  have hTarget : f '' T ⊆ openDisc := image_subset_iff.mpr
    (componentGauge_mapsTo_openDisc (φ k) (hmap.mono_left hTU))
  have hImage : toReal f '' S ⊆ f '' T := by
    rintro w ⟨q, hq, rfl⟩
    exact ⟨equivRealProdCLM.symm q, hST hq, rfl⟩
  let mR := (r / 2) ^ 2 + ∫ y in toReal f '' S, P.energyDensity u.toFun y
  let mC := r ^ 2 + ∫ y in f '' T, P.energyDensity u.toFun y
  have hMass : mR ≤ mC :=
    add_le_add (by nlinarith only [sq_nonneg r]) (polygonEnergy_mono u hImage hTarget)
  obtain ⟨hDeriv, hDensity⟩ := hbound k chord u (z := coords z) (r := r / 2) (half_pos hr) hSquare
    (hMass.trans_lt hSmall)
  have hNorm := norm_fderiv_toReal_le (V4.sphereProductInclusion Dt ∘ u.toFun ∘ f) z
  change _ ≤ ‖fderiv ℝ (V4.sphereProductInclusion Dt ∘ nativeChartMap u f) (coords z)‖ at hNorm
  have hzU : z ∈ U := hTU (mem_ball_self hr)
  have hf : DifferentiableAt ℂ f z :=
    (componentGaugeExtension_differentiableAt (φ k) (hmap hzU)).comp z (hhol z hzU)
  have hfOpen := hTarget (mem_image_of_mem f (mem_ball_self hr))
  refine ⟨rescale_square_bound hC hMass ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hNorm 2) (sq_nonneg _)).trans hDeriv), ?_⟩
  rw [nativeComplex_energy_eq_real u f hf hfOpen]
  exact rescale_square_bound hC hMass hDensity

/-- The selected boundary component estimate on relative complex half-discs in the fixed gauge.
The mass uses the parent polygon energy on the exact image of the positive part. -/
theorem selectedComponent_smallEnergy_boundary_complex {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (X : Fin (n + 2) → Option V2.Label) (Y : Fin (m + 2) → Option V2.Label)
    (ds : ℕ → PolygonDomain (n + 1)) (d : PolygonDomain (m + 1))
    (φ : ℕ → DiscAutomorphism) {π : Fin (n + 2) → Fin (m + 2)}
    (hLimit : V4.ComponentLimit X Y ds d φ π) (i : Fin (m + 2))
    (g : ℂ → ℂ) {U W B : Set ℂ} (hU : IsOpen U) (hW : IsCompact W) (hWU : W ⊆ U ∩ Hℂ)
    (hB : IsCompact B) (hUB : U ∩ Hℂ ⊆ B)
    (hg : ∀ q ∈ B, ContDiffAt ℝ ∞ g q) (hhol : ∀ q ∈ U ∩ positiveℂ, DifferentiableAt ℂ g q)
    (hMapB : MapsTo g B d.surface) (hMapPos : MapsTo g (U ∩ positiveℂ) openDisc)
    (hEdgeB : MapsTo g (B ∩ {z | z.im = 0}) (d.side i)) (hinj : InjOn g (U ∩ Hℂ)) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ᶠ k in atTop,
      ∀ ⦃chord : Fin (n + 2) → C(ChordInterval, Mₛ)⦄
        (u : Polygon ((Dₛ).polygonData (n + 1) X (ds k))
          (V2.decoratedLabels G ∘ FloerGeometry.sideLabels X) chord)
        ⦃z : ℂ⦄ ⦃r : ℝ⦄, 0 < r → z ∈ Hℂ → ball z r ∩ Hℂ ⊆ W →
      let f := componentGaugeExtension (φ k) ∘ g
      let mass := r ^ 2 + ∫ y in f '' (ball z r ∩ positiveℂ),
        ((Dₛ).polygonData (n + 1) X (ds k)).energyDensity u.toFun y
      mass < δ → r ^ 2 * ‖fderivWithin ℝ (V4.sphereProductInclusion Dt ∘ u.toFun ∘ f) Hℂ z‖ ^ 2
          ≤ C * mass ∧ r ^ 2 * nativeComplexEnergyWithin u f z ≤ C * mass := by
  have hHalf (q : Point) (hq : q ∈ upperHalf) : equivRealProdCLM.symm q ∈ Hℂ := by
    change 0 ≤ (equivRealProdCLM.symm q).im
    rw [complex_im_of_realCoordinates]
    exact mem_upperHalf.1 hq
  have hPos (q : Point) (hq : q ∈ positiveℝ) : equivRealProdCLM.symm q ∈ positiveℂ := by
    change 0 < (equivRealProdCLM.symm q).im
    rw [complex_im_of_realCoordinates]
    exact hq
  have hWU' : equivRealProdCLM.symm ⁻¹' W ⊆ equivRealProdCLM.symm ⁻¹' U ∩ upperHalf := by
    intro q hq
    obtain ⟨hUq, hHq⟩ := hWU hq
    change 0 ≤ (equivRealProdCLM.symm q).im at hHq
    rw [complex_im_of_realCoordinates] at hHq
    exact ⟨hUq, mem_upperHalf.2 hHq⟩
  have hUB' : equivRealProdCLM.symm ⁻¹' U ∩ upperHalf ⊆ equivRealProdCLM.symm ⁻¹' B :=
    fun q hq ↦ hUB ⟨hq.1, hHalf q hq.2⟩
  obtain ⟨δ, hδ, C, hC, hbound⟩ := selectedComponent_smallEnergy_boundary G χ a hn hm X Y ds d φ hLimit i g
    (U := equivRealProdCLM.symm ⁻¹' U) (W := equivRealProdCLM.symm ⁻¹' W)
    (B := equivRealProdCLM.symm ⁻¹' B) (hU.preimage equivRealProdCLM.symm.continuous)
    (equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 hW) hWU'
    (equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 hB) hUB' (fun q hq ↦ hg _ hq)
    (fun q hq ↦ hhol _ ⟨hq.1, hPos q hq.2⟩) (fun _ hq ↦ hMapB hq)
    (fun q hq ↦ hMapPos ⟨hq.1, hPos q hq.2⟩)
    (fun q hq ↦ hEdgeB ⟨hq.1, by
      change (equivRealProdCLM.symm q).im = 0
      rw [complex_im_of_realCoordinates]
      exact Set.mem_singleton_iff.mp (show q.2 ∈ ({0} : Set ℝ) from hq.2)⟩)
    (fun p hp q hq he ↦ equivRealProdCLM.symm.injective
      (hinj ⟨hp.1, hHalf p hp.2⟩ ⟨hq.1, hHalf q hq.2⟩ he))
  refine ⟨δ, hδ, 4 * C, by positivity, ?_⟩
  filter_upwards [hbound] with k hk
  intro chord u z r hr hz hBall
  dsimp only
  intro hSmall
  let f := componentGaugeExtension (φ k) ∘ g
  let P := (Dₛ).polygonData (n + 1) X (ds k)
  let S := ball (coords z) (r / 2)
  let T := ball z r
  have hST : MapsTo equivRealProdCLM.symm S T := realSquare_mapsTo_complexBall z r
  have hSquare : S ∩ upperHalf ⊆ equivRealProdCLM.symm ⁻¹' W :=
    fun q hq ↦ hBall ⟨hST hq.1, hHalf q hq.2⟩
  have hTU : T ∩ positiveℂ ⊆ U ∩ positiveℂ := by
    intro q hq
    have hqPos : 0 < q.im := hq.2
    have hqHalf : q ∈ Hℂ := hqPos.le
    exact ⟨(hWU (hBall ⟨hq.1, hqHalf⟩)).1, hq.2⟩
  have hTarget : f '' (T ∩ positiveℂ) ⊆ openDisc := image_subset_iff.mpr
    (componentGauge_mapsTo_openDisc (φ k) (hMapPos.mono_left hTU))
  have hImage : toReal f '' (S ∩ positiveℝ) ⊆ f '' (T ∩ positiveℂ) := by
    rintro w ⟨q, hq, rfl⟩
    exact ⟨equivRealProdCLM.symm q, ⟨hST hq.1, hPos q hq.2⟩, rfl⟩
  let mR := (r / 2) ^ 2 + ∫ y in toReal f '' (S ∩ positiveℝ), P.energyDensity u.toFun y
  let mC := r ^ 2 + ∫ y in f '' (T ∩ positiveℂ), P.energyDensity u.toFun y
  have hMass : mR ≤ mC :=
    add_le_add (by nlinarith only [sq_nonneg r]) (polygonEnergy_mono u hImage hTarget)
  have hzR : coords z ∈ upperHalf := hz
  obtain ⟨hDeriv, hDensity⟩ := hk u (q := coords z) (r := r / 2) (half_pos hr) hzR hSquare
    (hMass.trans_lt hSmall)
  have hNorm := norm_fderivWithin_toReal_le (V4.sphereProductInclusion Dt ∘ u.toFun ∘ f)
    uniqueDiffOn_upperHalf (z := z) hzR
  rw [preimage_upperHalf_equivRealProdCLM] at hNorm
  change _ ≤ ‖fderivWithin ℝ (V4.sphereProductInclusion Dt ∘ nativeChartMap u f)
    upperHalf (coords z)‖ at hNorm
  have hzB : z ∈ B := hUB (hWU (hBall ⟨mem_ball_self hr, hz⟩))
  have hf : DifferentiableAt ℝ f z :=
    ((componentGaugeExtension_contDiffAt (φ k) (hMapB hzB).1).comp z (hg z hzB)).differentiableAt (by simp)
  refine ⟨rescale_square_bound hC hMass ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hNorm 2) (sq_nonneg _)).trans hDeriv), ?_⟩
  rw [nativeComplexEnergyWithin_eq_real u f hf hz]
  exact rescale_square_bound hC hMass hDensity

end JainFirst.Unconditional.Extraction.SmallEnergy
