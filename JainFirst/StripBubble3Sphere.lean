module

public import JainFirst.StripBubble2Limits
public import JainFirst.StripBubble3NativePlane
import all JainFirst.StripBubble3NativePlane
import all JainFirst.StripBubble2Native
import all JainFirst.StableExtraction3PlaneRescaling
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff
import all Mathlib.Analysis.Complex.Basic
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Native interior spheres with the C¹ limit constructed

Embedded derivative blow-up in the hybrid zero-Hamiltonian model gives a
nonconstant C¹ plane by actual extraction. Intrinsic convergence supplies the
native finite-area theorem, and the plane compactifies to a sphere. The final
theorem has no supplied limiting map or C¹ convergence premise.
-/

public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.StripCompactness

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : Floer.StripData form} {L₀ L₁ : Set M}
  {input output : Floer.HamiltonianChord D L₀ L₁}
  {u : ℕ → Floer.Strip D input output} {c : ℕ → ℝ × ℝ} {ε : ℕ → ℝ}
  {z₀ : ℝ × ℝ} {v : ℝ × ℝ → M}

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
private theorem mfderiv_complexify3 {f : ℝ × ℝ → M}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 f) (z a : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) I (f ∘ Complex.equivRealProdCLM) z a =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I f (Complex.equivRealProdCLM z)
        (Complex.equivRealProdCLM a) := by
  have he : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) Complex.equivRealProdCLM z :=
    (Complex.equivRealProdCLM.contDiff.contMDiff :
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ Complex.equivRealProdCLM).mdifferentiableAt (by simp)
  rw [mfderiv_comp z (hf.mdifferentiable (by simp) _) he, mfderiv_eq_fderiv,
    Complex.equivRealProdCLM.fderiv]
  rfl

/-- A nonconstant native C¹ rescaled limit compactifies to an actual sphere of
area at most the native energy bound. This also applies to gradient-normalized
limits, whose native density normalization need not equal one. -/
theorem exists_sphere_of_nonconstant_native_C1_limit (hω : form.IsSymplectic)
    (hz₀ : z₀ ∈ Floer.openStrip) (hc : Tendsto c atTop (𝓝 z₀))
    (hε : Tendsto ε atTop (𝓝 0)) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v)
    (hC1 : ∀ w a, Tendsto (fun n ↦
      (⟨Floer.stripMap (u n).map (c n + ε n • w),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I
          (fun q ↦ Floer.stripMap (u n).map (c n + ε n • q)) w a⟩ : TangentBundle I M))
      atTop (𝓝 ⟨v w, mfderiv 𝓘(ℝ, ℝ × ℝ) I v w a⟩))
    (hnc : ∃ x y, v x ≠ v y) :
    ∃ s : Floer.HolomorphicSphere (D.complexStructure.freezeSmooth z₀.2),
      (∃ x y, s.val x ≠ s.val y) ∧
      (∀ z : ℂ, s.val (z : OnePoint ℂ) = v (Complex.equivRealProdCLM z)) ∧
      s.area form ≤ A := by
  let f := v ∘ Complex.equivRealProdCLM
  let J := D.complexStructure.freezeSmooth z₀.2
  have hJ : form.Tames J := by
    rw [SmoothTwoForm.tames_iff]
    intro x a ha
    change 0 < form.eval₂ x a (J.toEndomorphism x a)
    dsimp only [J]
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
    exact D.tame z₀.2 x a ha
  have hsource : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) 1 Complex.equivRealProdCLM :=
    Complex.equivRealProdCLM.contDiff.contMDiff
  have hf : ContMDiff 𝓘(ℝ, ℂ) I 1 f := hv.comp hsource
  have hcr (z : ℂ) : mfderiv 𝓘(ℝ, ℂ) I f z Complex.I =
      J (f z) (mfderiv 𝓘(ℝ, ℂ) I f z (1 : ℂ)) := by
    rw [show f = v ∘ Complex.equivRealProdCLM from rfl,
      mfderiv_complexify3 hv z Complex.I, mfderiv_complexify3 hv z 1]
    have h := native_rescaled_limit_equation hω.2 hz₀ hc hε hC1
      (Complex.equivRealProdCLM z)
    rw [isComplexLinearMap_stdComplexLine_iff, ContinuousLinearMap.coe_coe] at h
    change _ = J.toEndomorphism _ _
    dsimp only [J]
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
    exact h
  have hnn (z : ℂ) : 0 ≤ boundaryAreaDensity form f univ z := by
    rw [boundaryAreaDensity, mfderivWithin_univ, hcr]
    by_cases ha : mfderiv 𝓘(ℝ, ℂ) I f z (1 : ℂ) = 0
    · simp [ha]
    · exact ((SmoothTwoForm.tames_iff.1 hJ) _ _ ha).le
  have hread (z : ℂ) : boundaryAreaDensity form f univ z =
      form.eval₂ (v (Complex.equivRealProdCLM z))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I v (Complex.equivRealProdCLM z) stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I v (Complex.equivRealProdCLM z) stdComplexLineImag) := by
    simp only [boundaryAreaDensity, mfderivWithin_univ, f, mfderiv_complexify3 hv]
    rfl
  have harea : (∫⁻ z, ENNReal.ofReal (boundaryAreaDensity form f univ z)) ≤
      ENNReal.ofReal A := by
    have hmp : MeasurePreserving Complex.equivRealProdCLM :=
      Complex.volume_preserving_equiv_real_prod
    let a (w : ℝ × ℝ) := ENNReal.ofReal (form.eval₂ (v w)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineImag))
    calc
      _ = ∫⁻ z, a (Complex.equivRealProdCLM z) :=
        lintegral_congr fun z ↦ congrArg ENNReal.ofReal (hread z)
      _ = ∫⁻ w, a w := hmp.lintegral_comp_emb
        Complex.equivRealProdCLM.toHomeomorph.measurableEmbedding a
      _ ≤ _ := native_rescaled_limit_area_le hω.2 hz₀ hc hε hA hC1
  have hcont : Continuous (boundaryAreaDensity form f univ) := continuousOn_univ.1
    (StableExtraction.continuousOn_boundaryAreaDensity form uniqueDiffOn_univ hf.contMDiffOn)
  have hint : Integrable (boundaryAreaDensity form f univ) :=
    (lintegral_ofReal_ne_top_iff_integrable hcont.aestronglyMeasurable
      (Eventually.of_forall hnn)).1 ((lt_of_le_of_lt harea ENNReal.ofReal_lt_top).ne)
  have hsmooth : ContMDiff 𝓘(ℝ, ℂ) I ∞ f := contMDiffOn_univ.1
    (Floer.contMDiffOn_of_contMDiffOn_one_of_discEquation J isOpen_univ hf.contMDiffOn
      (fun z _ ↦ hcr z))
  obtain ⟨s, hs, he, -⟩ := StableExtraction.exists_holomorphicSphere_of_finite_area_plane
    hω hJ (hsmooth.of_le (by norm_num)) hcr hint
  obtain ⟨x, y, hxy⟩ := hnc
  refine ⟨s, ⟨(Complex.equivRealProdCLM.symm x : OnePoint ℂ),
    (Complex.equivRealProdCLM.symm y : OnePoint ℂ), ?_⟩, hs, ?_⟩
  · simpa only [hs, f, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using hxy
  · rw [he]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top harea
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn),
      ENNReal.toReal_ofReal (integral_nonneg hnn),
      ENNReal.toReal_ofReal ((u 0).energy_nonneg.trans (hA 0))] at h
    exact h


variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Interior derivative blow-up of actual zero-Hamiltonian native strips produces
an actual nonconstant sphere for the structure frozen at the attaching time.
The C¹ plane and intrinsic convergence are constructed. Its area is bounded by
the uniform native energy bound. -/
theorem exists_sphere_of_native_interior_derivative_blowup
    (hω : form.IsSymplectic) {e : M → W}
    (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (u : ℕ → Floer.Strip D input output) (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    {z : ℕ → ℂ} {z₀ : ℂ} (hz : ∀ n, z n ∈ complexStrip)
    (hz₀ : z₀.im ∈ Ioo (0 : ℝ) 1) (hlim : Tendsto z atTop (𝓝 z₀))
    (hblow : Tendsto (fun n ↦
      ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip (z n)‖) atTop atTop)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) :
    ∃ s : Floer.HolomorphicSphere (D.complexStructure.freezeSmooth z₀.im),
      (∃ x y, s.val x ≠ s.val y) ∧ s.area form ≤ A := by
  obtain ⟨σ, c, ε, v, hσ, hε, hc, hε₀, hv, hnc, hval, hC1⟩ :=
    exists_nonconstant_C1_native_plane_of_derivative_blowup he he' u hH hz hz₀ hlim hblow
  let C := Complex.equivRealProdCLM
  let vR := v ∘ C.symm
  let cR := fun n ↦ C (c n)
  let g (n : ℕ) := StableExtraction.planeRescale (c n) (ε n)
  let w (n : ℕ) := (u (σ n)).complexMap ∘ g n
  have hpre (n : ℕ) :
      (fun q ↦ Floer.stripMap (u (σ n)).map (cR n + ε n • q)) = w n ∘ C.symm := by
    funext q
    simp only [w, g, Floer.Strip.complexMap, Function.comp_apply,
      StableExtraction.planeRescale, map_add, map_smul]
    rfl
  have hu (q : ℝ × ℝ) : ∀ᶠ n in atTop,
      MDifferentiableAt 𝓘(ℝ, ℂ) I (w n) (C.symm q) := by
    have hpoint : Tendsto (fun n ↦ c n + ε n • C.symm q) atTop (𝓝 z₀) := by
      simpa using hc.add (hε₀.smul_const (C.symm q))
    filter_upwards [hpoint.eventually ((isOpen_Ioo.preimage continuous_im).mem_nhds hz₀)]
      with n hn
    have hg : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (g n) := by
      apply ContDiff.contMDiff
      change ContDiff ℝ ∞ (fun z : ℂ ↦ c n + ε n • z)
      fun_prop
    exact (((u (σ n)).complexMap_smoothOn (Ω := {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1})
      Subset.rfl).contMDiffAt ((isOpen_Ioo.preimage continuous_im).mem_nhds hn))
      |>.mdifferentiableAt (by simp) |>.comp (C.symm q) (hg.mdifferentiable (by simp) _)
  have hvR : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 vR :=
    hv.comp (C.symm.contDiff.contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) 1 C.symm)
  have hR (q a : ℝ × ℝ) : Tendsto (fun n ↦
      (⟨Floer.stripMap (u (σ n)).map (cR n + ε n • q),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I
          (fun p ↦ Floer.stripMap (u (σ n)).map (cR n + ε n • p)) q a⟩ : TangentBundle I M))
      atTop (𝓝 ⟨vR q, mfderiv 𝓘(ℝ, ℝ × ℝ) I vR q a⟩) := by
    have h := tendsto_tangent_precomp_linearEquiv C.symm (hu q)
      (hv.mdifferentiable (by simp) (C.symm q)) (hC1 (C.symm q)) a
    have hvec (n : ℕ) := congrArg (fun f : (ℝ × ℝ) → M ↦
      (⟨f q, mfderiv 𝓘(ℝ, ℝ × ℝ) I f q a⟩ : TangentBundle I M)) (hpre n)
    exact h.congr' (Eventually.of_forall fun n ↦ (hvec n).symm)
  have hncR : ∃ x y, vR x ≠ vR y := by
    obtain ⟨x, y, hxy⟩ := hnc
    exact ⟨C x, C y, by simpa only [vR, Function.comp_apply,
      ContinuousLinearEquiv.symm_apply_apply] using hxy⟩
  obtain ⟨s, hs, -, harea⟩ := exists_sphere_of_nonconstant_native_C1_limit
    (u := fun n ↦ u (σ n)) hω hz₀
    (C.continuous.tendsto z₀ |>.comp hc) hε₀ (fun n ↦ hA (σ n)) hvR hR hncR
  exact ⟨s, hs, harea⟩

end JainFirst.StripCompactness
