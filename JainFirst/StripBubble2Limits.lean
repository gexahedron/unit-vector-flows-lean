module

public import JainFirst.StripBubble2Native
import all JainFirst.StripBubble2Native
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff
public import JainFirst.StableExtraction2Bubbles
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all Mathlib.Analysis.Complex.Basic
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all Mathlib.Topology.VectorBundle.Basic
import all JainFirst.Floer.Strip

/-!
# Native interior rescalings and their limits

Density blow-up of actual strips gives normalized expanding rescalings. If their
derivatives converge in the actual tangent bundle, the limit solves the equation
for the frozen native structure, is nonconstant, and has area at most the original
energy bound. The C¹ extraction premise is explicit; no existence of that limit
is encoded as a structure field. Hamiltonians are unrestricted throughout.
-/

public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.StripCompactness

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}
  {D : Floer.StripData form} {L₀ L₁ : Set M}
  {input output : Floer.HamiltonianChord D L₀ L₁}

variable [FiniteDimensional ℝ E]

private theorem continuous_native_hamiltonian_field (hω : form.IsNondegenerate) :
    Continuous (fun p : (ℝ × ℝ) × M ↦
      (⟨p.2, form.hamiltonianVectorField (fun x ↦ D.hamiltonian (p.1.2, x)) p.2⟩ :
        TangentBundle I M)) := by
  have hH : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1
      (Function.uncurry (fun t x ↦ D.hamiltonian (t, x))) :=
    D.hamiltonian.contMDiff.of_le (by simp)
  have h := (hω.contMDiff_hamiltonianVectorField_uncurry (n := 0) (by simp) hH).continuous
  exact h.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)

omit [FiniteDimensional ℝ E] in
private theorem continuous_zero_hamiltonian_field :
    Continuous (fun p : (ℝ × ℝ) × M ↦
      (⟨p.2, form.hamiltonianVectorField (fun _ ↦ 0) p.2⟩ : TangentBundle I M)) := by
  have h : Continuous (fun p : (ℝ × ℝ) × M ↦
      (⟨p.2, (0 : TangentSpace I p.2)⟩ : TangentBundle I M)) :=
    (Bundle.Trivialization.continuous_zeroSection ℝ (F := E) (E := TangentSpace I)).comp
      (continuous_snd : Continuous (Prod.snd : (ℝ × ℝ) × M → M))
  simpa only [SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply] using h

omit [FiniteDimensional ℝ E] in
/-- Density blow-up at an interior point of a native strip sequence produces
positive shrinking scales, expanding solution windows, normalized density one
at the origin and density at most four on each expanding window. -/
theorem exists_normalized_native_interior_rescaling
    (u : ℕ → Floer.Strip D input output) {z : ℕ → ℝ × ℝ} {z₀ : ℝ × ℝ}
    (hz₀ : z₀ ∈ Floer.openStrip) (hz : Tendsto z atTop (𝓝 z₀))
    (hblow : Tendsto (fun n ↦ Floer.stripDensity D (u n).map (z n)) atTop atTop) :
    ∃ (c : ℕ → ℝ × ℝ) (ε R : ℕ → ℝ), (∀ n, 0 < ε n) ∧
      Tendsto c atTop (𝓝 z₀) ∧ Tendsto ε atTop (𝓝 0) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n ↦ ε n * R n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ε n ^ 2 * Floer.stripDensity D (u n).map (c n) = 1 ∧
        ∀ w, ‖w‖ ≤ R n → c n + ε n • w ∈ Floer.openStrip ∧
          ε n ^ 2 * Floer.stripDensity D (u n).map (c n + ε n • w) ≤ 4 ∧
          IsComplexLinearMap (AlmostComplexStructure.product ℝ)
            (D.domainStructure (c n + ε n • w)
              (Floer.stripMap (u n).map (c n + ε n • w)))
            (form.perturbedMFDeriv (fun _ _ ↦ 0)
              (fun q x ↦ ε n * D.hamiltonian ((c n + ε n • q).2, x))
              (fun q ↦ Floer.stripMap (u n).map (c n + ε n • q)) w).toLinearMap := by
  obtain ⟨c, ε, R, hε, hc, he, hR, hεR, hscale⟩ :=
    form.exists_rescale_isComplexLinearMap_perturbedMFDeriv
      (Ks := fun _ _ ↦ 0) (Kt := fun z x ↦ D.hamiltonian (z.2, x))
      (u := fun n ↦ Floer.stripMap (u n).map) (J := D.domainStructure)
      (isOpen_Ioo.preimage continuous_snd) hz₀
      (fun n ↦ (u n).density_continuousOn.congr
        (fun z _ ↦ ((u n).density_eq_intrinsic_floerEnergyDensity z).symm))
      (Eventually.of_forall fun n z hz ↦ (u n).intrinsic_equation hz) hz
      (by simpa only [← Floer.Strip.density_eq_intrinsic_floerEnergyDensity] using hblow)
  refine ⟨c, ε, R, hε, hc, he, hR, hεR, ?_⟩
  filter_upwards [hscale] with n hn
  refine ⟨?_, fun w hw ↦ ?_⟩
  · simpa only [mul_zero, (u n).rescaled_density, smul_zero, add_zero] using hn.1
  · obtain ⟨hm, hb, -⟩ := hn.2 w hw
    refine ⟨hm, ?_, (u n).rescaled_intrinsic_equation (hε n).ne' hm⟩
    simpa only [mul_zero, (u n).rescaled_density] using hb

variable [I.Boundaryless]

private theorem continuousAt_native_structure_coordinates (D : Floer.StripData form)
    (z₀ : ℝ × ℝ) (x : M) :
    ContinuousAt (fun p : (ℝ × ℝ) × M ↦
      ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I)
        x p.2 x p.2 (D.domainStructure p.1 p.2).toLinearMap.toContinuousLinearMap)
      (z₀, x) := by
  let χ := extChartAt I x
  have hp : (z₀.2, χ x) ∈ (univ : Set ℝ) ×ˢ (extChartAt I x).target :=
    ⟨mem_univ _, χ.map_source (mem_extChartAt_source x)⟩
  have hJ : ContinuousAt (D.complexStructure.inChart (0, x)) (z₀.2, χ x) :=
    (contDiffOn_native_structure_inChart D x).continuousOn.continuousAt
    ((isOpen_univ.prod (isOpen_extChartAt_target x)).mem_nhds hp)
  have hχ := (mdifferentiableAt_extChartAt (I := I) (x := x)
    (mem_chart_source H x)).continuousAt
  have hpair : ContinuousAt (fun p : (ℝ × ℝ) × M ↦ (p.1.2, χ p.2)) (z₀, x) :=
    (continuous_snd.comp continuous_fst).continuousAt.prodMk
      (hχ.comp continuous_snd.continuousAt)
  have h := hJ.comp (f := fun p : (ℝ × ℝ) × M ↦ (p.1.2, χ p.2))
    (x := (z₀, x)) hpair
  apply h.congr_of_eventuallyEq
  filter_upwards [((isOpen_extChartAt_source x).preimage continuous_snd).mem_nhds
    (show (z₀, x) ∈ Prod.snd ⁻¹' χ.source from mem_extChartAt_source x)] with p hp
  rw [Function.comp_apply, ContMDiffAlmostComplexStructureFamily.inChart_mk,
    extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id_eq,
    ContMDiffAlmostComplexStructure.inChart_def, χ.left_inv hp]
  rfl

variable {u : ℕ → Floer.Strip D input output} {c : ℕ → ℝ × ℝ} {ε : ℕ → ℝ}
  {z₀ : ℝ × ℝ} {v : ℝ × ℝ → M}

/-- A tangent-bundle C¹ limit of native interior strip rescalings solves the
unperturbed equation at the attaching time. Native smoothness discharges all
coefficient and Hamiltonian continuity premises. -/
theorem native_rescaled_limit_equation (hω : form.IsNondegenerate)
    (hz₀ : z₀ ∈ Floer.openStrip) (hc : Tendsto c atTop (𝓝 z₀))
    (hε : Tendsto ε atTop (𝓝 0))
    (hC1 : ∀ w a, Tendsto (fun n ↦
      (⟨Floer.stripMap (u n).map (c n + ε n • w),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I
          (fun q ↦ Floer.stripMap (u n).map (c n + ε n • q)) w a⟩ : TangentBundle I M))
      atTop (𝓝 ⟨v w, mfderiv 𝓘(ℝ, ℝ × ℝ) I v w a⟩)) (w : ℝ × ℝ) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (D.domainStructure z₀ (v w))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w).toLinearMap := by
  have hpoint : Tendsto (fun n ↦ c n + ε n • w) atTop (𝓝 z₀) := by
    simpa using hc.add (hε.smul_const w)
  exact form.isComplexLinearMap_of_tendsto_rescale hc hε (hC1 w)
    (continuousAt_native_structure_coordinates D z₀ (v w))
    continuous_zero_hamiltonian_field.continuousAt
    (continuous_native_hamiltonian_field hω).continuousAt
    ((hpoint.eventually ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz₀)).mono
      fun n hn ↦ (u n).intrinsic_equation hn)

omit [I.Boundaryless] in
/-- The total area of a native tangent-bundle rescaled limit is bounded by the
uniform native strip energy bound. This proves finite area without assuming
convergence of total strip energies or a stable energy identity. -/
theorem native_rescaled_limit_area_le (hω : form.IsNondegenerate)
    (hz₀ : z₀ ∈ Floer.openStrip) (hc : Tendsto c atTop (𝓝 z₀))
    (hε : Tendsto ε atTop (𝓝 0)) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (hC1 : ∀ w a, Tendsto (fun n ↦
      (⟨Floer.stripMap (u n).map (c n + ε n • w),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I
          (fun q ↦ Floer.stripMap (u n).map (c n + ε n • q)) w a⟩ : TangentBundle I M))
      atTop (𝓝 ⟨v w, mfderiv 𝓘(ℝ, ℝ × ℝ) I v w a⟩)) :
    (∫⁻ w, ENNReal.ofReal (form.eval₂ (v w)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineReal)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I v w stdComplexLineImag))) ≤ ENNReal.ofReal A := by
  obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.preimage continuous_snd) z₀ hz₀
  have hlim := form.lintegral_eval₂_le_liminf_of_tendsto_rescale_of_contMDiffOn
    (Ks := fun _ _ ↦ 0) (Kt := fun z x ↦ D.hamiltonian (z.2, x))
    (u := fun n ↦ Floer.stripMap (u n).map)
    (isOpen_Ioo.preimage continuous_snd) hz₀
    (fun n ↦ ((u n).smooth.mono (fun _ hz ↦ Ioo_subset_Icc_self hz)).of_le (by simp))
    continuous_zero_hamiltonian_field.continuousOn
    (continuous_native_hamiltonian_field hω).continuousOn hc hε hC1 hr
  apply hlim.trans
  refine liminf_le_of_le (isBoundedUnder_of ⟨0, fun _ ↦ bot_le⟩) ?_
  intro b hb
  have hbound (n : ℕ) :
      (∫⁻ z in ball z₀ r, ENNReal.ofReal (form.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w x ↦ D.hamiltonian (w.2, x)) (Floer.stripMap (u n).map) z)) ≤
      ENNReal.ofReal A := by
    calc
      _ ≤ ∫⁻ z in Floer.openStrip,
          ENNReal.ofReal (Floer.stripDensity D (u n).map z) := by
        simp_rw [← (u n).density_eq_intrinsic_floerEnergyDensity]
        exact lintegral_mono_set hrS
      _ = ENNReal.ofReal (u n).energy :=
        (ofReal_integral_eq_lintegral_ofReal (u n).finiteEnergy
          (ae_restrict_of_forall_mem (isOpen_Ioo.preimage continuous_snd).measurableSet
            (fun z hz ↦ (u n).density_nonneg hz))).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hA n)
  obtain ⟨n, hn⟩ := hb.exists
  exact hn.trans (hbound n)

omit [I.Boundaryless] in
/-- Normalized native density cannot disappear in a tangent-bundle C¹ limit.
The nonconstant conclusion uses the actual native density, for any Hamiltonian. -/
theorem native_rescaled_limit_nonconstant (hω : form.IsNondegenerate)
    (hc : Tendsto c atTop (𝓝 z₀)) (hε : Tendsto ε atTop (𝓝 0))
    (hC1 : ∀ w a, Tendsto (fun n ↦
      (⟨Floer.stripMap (u n).map (c n + ε n • w),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I
          (fun q ↦ Floer.stripMap (u n).map (c n + ε n • q)) w a⟩ : TangentBundle I M))
      atTop (𝓝 ⟨v w, mfderiv 𝓘(ℝ, ℝ × ℝ) I v w a⟩))
    (hnorm : ∀ᶠ n in atTop, ε n ^ 2 * Floer.stripDensity D (u n).map (c n) = 1) :
    ∃ x y, v x ≠ v y := by
  have h := form.tendsto_floerEnergyDensity_rescale
    (Ks := fun _ _ ↦ 0) (Kt := fun z x ↦ D.hamiltonian (z.2, x))
    (u := fun n ↦ Floer.stripMap (u n).map) hc hε (hC1 0)
    continuous_zero_hamiltonian_field.continuousAt
    (continuous_native_hamiltonian_field hω).continuousAt
  simp only [smul_zero, add_zero, ← Floer.Strip.density_eq_intrinsic_floerEnergyDensity] at h
  have hone := tendsto_nhds_unique h
    (tendsto_const_nhds.congr' (hnorm.mono fun n hn ↦ hn.symm))
  by_contra! hconst
  have heq : v = fun _ ↦ v 0 := funext fun x ↦ hconst x 0
  have hd : mfderiv 𝓘(ℝ, ℝ × ℝ) I v 0 = 0 := by
    rw [heq]
    exact mfderiv_const
  have hbad : (0 : ℝ) = 1 := by
    simpa only [hd, zero_apply, SmoothBundleForm.eval₂_zero_left] using hone
  exact zero_ne_one hbad

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem mfderiv_complexify {f : ℝ × ℝ → M}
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

variable [CompactSpace M]

/-- A normalized native interior rescaling with a C¹ tangent-bundle limit produces
an actual nonconstant sphere for the frozen native structure, with area at most
the uniform strip energy bound. Existence of the C¹ limit remains explicit. -/
theorem exists_sphere_of_native_rescaled_limit (hω : form.IsSymplectic)
    (hz₀ : z₀ ∈ Floer.openStrip) (hc : Tendsto c atTop (𝓝 z₀))
    (hε : Tendsto ε atTop (𝓝 0)) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v)
    (hC1 : ∀ w a, Tendsto (fun n ↦
      (⟨Floer.stripMap (u n).map (c n + ε n • w),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I
          (fun q ↦ Floer.stripMap (u n).map (c n + ε n • q)) w a⟩ : TangentBundle I M))
      atTop (𝓝 ⟨v w, mfderiv 𝓘(ℝ, ℝ × ℝ) I v w a⟩))
    (hnorm : ∀ᶠ n in atTop, ε n ^ 2 * Floer.stripDensity D (u n).map (c n) = 1) :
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
      mfderiv_complexify hv z Complex.I, mfderiv_complexify hv z 1]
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
    simp only [boundaryAreaDensity, mfderivWithin_univ, f, mfderiv_complexify hv]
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
  have hnonconst := native_rescaled_limit_nonconstant hω.2 hc hε hC1 hnorm
  obtain ⟨x, y, hxy⟩ := hnonconst
  refine ⟨s, ⟨(Complex.equivRealProdCLM.symm x : OnePoint ℂ),
    (Complex.equivRealProdCLM.symm y : OnePoint ℂ), ?_⟩, hs, ?_⟩
  · simpa only [hs, f, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using hxy
  · rw [he]
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top harea
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn),
      ENNReal.toReal_ofReal (integral_nonneg hnn),
      ENNReal.toReal_ofReal ((u 0).energy_nonneg.trans (hA 0))] at h
    exact h

end JainFirst.StripCompactness
