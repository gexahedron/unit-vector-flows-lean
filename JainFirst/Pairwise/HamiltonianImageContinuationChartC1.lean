module

public import JainFirst.Pairwise.HamiltonianImageContinuationChartCompactness
public import TauCeti.Geometry.Symplectic.Floer.DerivativeConvergence
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Local C¹ compactness for literal native continuation strips

In a fixed compact target chart, the coordinate limits away from actual
concentration points are C¹ and the derivatives converge on compact
subsets. Variable chart symplectic forms cause no extra assumption: the
derivative convergence argument uses the actual Hamiltonian one-form and
the chart almost complex family, not a constant ambient model form.
-/

@[expose] public noncomputable section

open Bundle Filter Function MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "R2" => ℝ × ℝ
local notation "ρ" => Complex.equivRealProdCLM

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Floer derivative convergence theorem in real source coordinates for
arbitrary smooth coefficient fields; no constant target symplectic form is
involved in this local elliptic step. -/
theorem tendstoLocallyUniformlyOn_fderiv_of_floerRealCoefficients [FiniteDimensional ℝ E]
    {J : R2 × E → E →L[ℝ] E} {X : R2 × E → R2 →L[ℝ] E}
    {W : Set (R2 × E)} (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 1 J W) (hX : ContDiffOn ℝ 1 X W) {Ω : Set R2} (hΩ : IsOpen Ω)
    {u : ℕ → R2 → E} {v : R2 → E}
    (hvW : ∀ z ∈ Ω, (z, v z) ∈ W) (hu : ∀ n, ContDiffOn ℝ ∞ (u n) Ω)
    (hJsq : ∀ n, ∀ z ∈ Ω, ∀ w, J (z, u n z) (J (z, u n z) w) = -w)
    (hCR : ∀ n, ∀ z ∈ Ω, fderiv ℝ (u n) z (0, 1) - X (z, u n z) (0, 1) =
      J (z, u n z) (fderiv ℝ (u n) z (1, 0) - X (z, u n z) (1, 0)))
    (hbd : ∀ C, IsCompact C → C ⊆ Ω → ∃ B, ∀ n, ∀ z ∈ C, ‖fderiv ℝ (u n) z‖ ≤ B)
    (hlim : ∀ z ∈ Ω, Tendsto (fun n ↦ u n z) atTop (𝓝 (v z))) :
    ContDiffOn ℝ 1 v Ω ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ v) atTop Ω ∧
      ∀ z ∈ Ω, fderiv ℝ v z (0, 1) - X (z, v z) (0, 1) =
        J (z, v z) (fderiv ℝ v z (1, 0) - X (z, v z) (1, 0)) := by
  let g : ℂ × E → R2 × E := fun q ↦ (ρ q.1, q.2)
  have hg {k : WithTop ℕ∞} : ContDiff ℝ k g := ((ρ).contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hbd' : ∀ C, IsCompact C → C ⊆ ρ ⁻¹' Ω →
      ∃ B, ∀ n, ∀ y ∈ C, ‖fderiv ℝ (u n ∘ ρ) y‖ ≤ B := by
    intro C hC hCΩ
    obtain ⟨B, hB⟩ := hbd (ρ '' C) (hC.image (ρ).continuous) (image_subset_iff.2 hCΩ)
    refine ⟨B * ‖(ρ : ℂ →L[ℝ] R2)‖, fun n y hy ↦ ?_⟩
    rw [(ρ).comp_right_fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hB n _ (mem_image_of_mem ρ hy)) (norm_nonneg _))
  have hre : ρ (1 : ℂ) = (1, 0) := by simp [Complex.equivRealProdCLM_apply]
  have him : ρ Complex.I = (0, 1) := by simp [Complex.equivRealProdCLM_apply]
  have hreL : (ρ : ℂ →L[ℝ] R2) (1 : ℂ) = (1, 0) := hre
  have himL : (ρ : ℂ →L[ℝ] R2) Complex.I = (0, 1) := him
  obtain ⟨hv', hc', hCR'⟩ := TauCeti.Floer.tendstoLocallyUniformlyOn_fderiv_of_floer
    (J := fun q ↦ J (g q)) (X := fun q ↦ X (g q) ∘L (ρ : ℂ →L[ℝ] R2))
    (W := g ⁻¹' W) (Ω := ρ ⁻¹' Ω) (u := fun n ↦ u n ∘ ρ) (v := v ∘ ρ)
    (hW.preimage (hg (k := 0)).continuous) (hJ.comp hg.contDiffOn (mapsTo_preimage g W))
    ((hX.comp hg.contDiffOn (mapsTo_preimage g W)).clm_comp contDiffOn_const)
    (hΩ.preimage (ρ).continuous) (fun y hy ↦ hvW (ρ y) hy)
    (fun n ↦ (hu n).comp (ρ).contDiff.contDiffOn (mapsTo_preimage ρ Ω))
    (fun n y hy w ↦ hJsq n (ρ y) hy w)
    (fun n y hy ↦ by
      simpa only [(ρ).comp_right_fderiv, ContinuousLinearMap.comp_apply, g, comp_apply, hreL, himL]
        using hCR n (ρ y) hy)
    hbd' (fun y hy ↦ hlim (ρ y) hy)
  have hmaps : MapsTo (ρ).symm Ω (ρ ⁻¹' Ω) := fun z hz ↦ by simpa using hz
  have hfd (w : R2 → E) (z : R2) :
      fderiv ℝ w z = fderiv ℝ (w ∘ ρ) ((ρ).symm z) ∘L ((ρ).symm : R2 →L[ℝ] ℂ) := by
    rw [(ρ).comp_right_fderiv, (ρ).apply_symm_apply, ContinuousLinearMap.comp_assoc]
    simp
  refine ⟨?_, ?_, fun z hz ↦ ?_⟩
  · have h := hv'.comp (ρ).symm.contDiff.contDiffOn hmaps
    exact h.congr fun z _ ↦ by simp
  · have h := ((ContinuousLinearMap.compL ℝ R2 ℂ E).flip
      ((ρ).symm : R2 →L[ℝ] ℂ)).uniformContinuous.comp_tendstoLocallyUniformlyOn
        (hc'.comp (ρ).symm hmaps (ρ).symm.continuous.continuousOn)
    convert h using 1
    · funext n z
      exact hfd (u n) z
    · funext z
      exact hfd v z
  · have h := hCR' ((ρ).symm z) (hmaps hz)
    simpa only [(ρ).comp_right_fderiv, ContinuousLinearMap.comp_apply, g, comp_apply,
      (ρ).apply_symm_apply, hreL, himL] using h

variable [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {form : SmoothTwoForm 𝓘(ℝ, E) M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "I" => 𝓘(ℝ, E)

/-- On a fixed compact target-chart piece, a sequence of actual
continuation strips converges in C¹ in the interior off finitely many
actual energy concentration points. Its chart limit solves the exact
inhomogeneous limiting equation there. -/
theorem exists_continuationChart_C1_subseq_off_finset
    (hω : form.IsNondegenerate) (a : M) {C : Set E} (hC : IsCompact C)
    (hCa : C ⊆ (extChartAt I a).target) {K : Set R2} (hK : IsCompact K) :
    ∃ δ > 0, ∀ {Ω : Set R2}, IsOpen Ω → Ω ⊆ K → Ω ⊆ openStrip →
      ∀ (u : ℕ → ContinuationStrip D lower upper input output) {A : ℝ},
      (∀ j, MapsTo (stripMap (u j).map) Ω ((extChartAt I a).source ∩ extChartAt I a ⁻¹' C)) →
      (∀ j, (u j).energy ≤ A) →
      ∃ (φ : ℕ → ℕ) (Z : Finset R2) (v : R2 → E), StrictMono φ ∧
        ↑Z ⊆ Ω ∧ Z.card * δ ≤ A ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in Metric.ball z ε ∩ Ω, continuationDensity D (u (φ n)).map y) ∧
        MapsTo v (Ω \ ↑Z) C ∧ ContDiffOn ℝ 1 v (Ω \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ extChartAt I a ∘ stripMap (u (φ n)).map) v atTop (Ω \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I a ∘ stripMap (u (φ n)).map))
          (fderiv ℝ v) atTop (Ω \ ↑Z) ∧
        ∀ z ∈ Ω \ ↑Z, fderiv ℝ v z (0, 1) -
            form.hamiltonianVectorFieldInChartAt a (fun w x ↦ D.hamiltonian (w, x)) (z, v z) =
          TauCeti.Floer.almostComplexInChartAt I a D.targetStructure (z, v z) (fderiv ℝ v z (1, 0)) := by
  obtain ⟨δ, hδ, h⟩ := exists_continuationChart_subseq_off_finset
    (D := D) (lower := lower) (upper := upper) (input := input) (output := output) hω a hC hCa hK
  refine ⟨δ, hδ, ?_⟩
  intro Ω hΩ hΩK hΩstrip u A huC hA
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hconc, hbd, _, hvC, hc, _⟩ :=
    h hΩ hΩK hΩstrip u huC hA
  let W : Set (R2 × E) := univ ×ˢ (chartAt E a).target
  let U := Ω \ (Z : Set R2)
  let J := TauCeti.Floer.almostComplexInChartAt I a D.targetStructure
  let X := form.hamiltonianOneFormInChartAt a (fun _ _ ↦ 0) (fun w x ↦ D.hamiltonian (w, x))
  let f (n : ℕ) := extChartAt I a ∘ stripMap (u (φ n)).map
  have hW : IsOpen W := isOpen_univ.prod (chartAt E a).open_target
  have hU : IsOpen U := hΩ.sdiff Z.finite_toSet.isClosed
  have hJ : ContDiffOn ℝ 1 J W :=
    (JainFirst.UREG.contDiffOn_almostComplexInChartAt D.complexStructure a).of_le (by simp)
  have hX0 : ContDiffOn ℝ 1 (form.hamiltonianVectorFieldInChartAt a (fun _ _ ↦ 0)) W :=
    JainFirst.UREG.contDiffOn_hamiltonianVectorFieldInChartAt form hω (by simp) contMDiff_const a
  have hXt : ContDiffOn ℝ 1
      (form.hamiltonianVectorFieldInChartAt a (fun z x ↦ D.hamiltonian (z, x))) W :=
    JainFirst.UREG.contDiffOn_hamiltonianVectorFieldInChartAt form hω (by simp)
      (D.hamiltonian.contMDiff.of_le (by simp)) a
  have hX : ContDiffOn ℝ 1 X W := form.contDiffOn_hamiltonianOneFormInChartAt hX0 hXt
  have hXz (p : R2 × E) : form.hamiltonianVectorFieldInChartAt a (fun _ _ ↦ 0) p = 0 := by
    rw [SmoothTwoForm.hamiltonianVectorFieldInChartAt_apply]
    simp
  have hf (n : ℕ) : ContDiffOn ℝ ∞ (f n) U := by
    have hs : ContMDiffOn 𝓘(ℝ, R2) I ∞ (stripMap (u (φ n)).map) U :=
      (u (φ n)).smooth.mono (fun _ hz ↦ Ioo_subset_Icc_self (hΩstrip hz.1))
    exact ((contMDiffOn_extChartAt (x := a)).comp hs
      (fun z hz ↦ by rw [← extChartAt_source I]; exact (huC (φ n) hz.1).1)).contDiffOn
  have hJsq : ∀ n, ∀ z ∈ U, ∀ w, J (z, f n z) (J (z, f n z) w) = -w :=
    fun n z hz ↦ TauCeti.Floer.almostComplexInChartAt_apply_apply
      ((extChartAt I a).map_source (huC (φ n) hz.1).1) z
  have hCR : ∀ n, ∀ z ∈ U, fderiv ℝ (f n) z (0, 1) - X (z, f n z) (0, 1) =
      J (z, f n z) (fderiv ℝ (f n) z (1, 0) - X (z, f n z) (1, 0)) := by
    intro n z hz
    have hm := (((u (φ n)).smooth.mono (fun _ hp ↦ Ioo_subset_Icc_self hp)).contMDiffAt
      ((isOpen_Ioo.preimage continuous_snd).mem_nhds (hΩstrip hz.1))).mdifferentiableAt (by simp)
    simpa only [X, J, f, comp_apply, ← stdComplexLineImag_eq, ← stdComplexLineReal_eq,
      SmoothTwoForm.hamiltonianOneFormInChartAt_stdComplexLineImag,
      SmoothTwoForm.hamiltonianOneFormInChartAt_stdComplexLineReal] using
      form.fderiv_extChartAt_comp_stdComplexLineImag_sub hm (huC (φ n) hz.1).1
        ((u (φ n)).isComplexLinearMap_perturbedMFDeriv (hΩstrip hz.1))
  obtain ⟨hv, hfd, hlim⟩ := tendstoLocallyUniformlyOn_fderiv_of_floerRealCoefficients hW hJ hX hU
    (fun z hz ↦ ⟨mem_univ _, by simpa using hCa (hvC hz)⟩) hf hJsq hCR hbd (fun _ hz ↦ hc.tendsto_at hz)
  refine ⟨φ, Z, v, hφ, hZ, hcard, hconc, hvC, hv, hc, hfd, ?_⟩
  intro z hz
  simpa only [X, J, ← stdComplexLineImag_eq, ← stdComplexLineReal_eq,
    SmoothTwoForm.hamiltonianOneFormInChartAt_stdComplexLineImag,
    SmoothTwoForm.hamiltonianOneFormInChartAt_stdComplexLineReal, hXz, sub_zero] using hlim z hz

end JainFirst.Floer
