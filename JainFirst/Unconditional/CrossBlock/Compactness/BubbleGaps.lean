module

public import JainFirst.StripBubbleEnergy
public import JainFirst.Unconditional.CrossBlock.Compactness.PlaneGap
public import JainFirst.Unconditional.CrossBlock.Compactness.HalfPlaneGap
import all JainFirst.HolomorphicDiscEnergyGap
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Confined sphere and disc energy gaps

Confined copies of

* `JainFirst.StripCompactness.exists_pos_frozen_sphere_energy_gap` (StripBubbleEnergy): one positive energy gap
  for all nonconstant spheres, for the structures frozen at strip times in `[0, 1]`, with values in a compact set
  `K` of a possibly noncompact target;
* `JainFirst.exists_pos_disc_area_gap` (HolomorphicDiscEnergyGap): one positive area gap for nonconstant discs on a
  closed embedded Lagrangian with values in `K`;
* `JainFirst.Floer.HolomorphicDisc.le_area_of_gap` (UniformDiscEnergyGap): the gap applied to a disc of the Floer
  interface with values in `K`.

On a noncompact target the base statements, which quantify over all spheres or discs, are not available; the
confined statements quantify over curves with values in `K`. The proofs are the base proofs, with the confined plane
and half-plane gaps in place of the global ones.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CrossBlock.Confined

set_option autoImplicit false

section Sphere

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- Confined copy of `JainFirst.StripCompactness.exists_pos_frozen_sphere_energy_gap`. All nonconstant spheres
with values in the compact set `K`, for structures frozen at native strip times in `[0,1]`, have one positive
energy gap. The target need not be compact; the given embedding `e` replaces the Whitney embedding. -/
theorem exists_pos_frozen_sphere_energy_gap_confined (D : Floer.StripData form)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : M → W} (hemb : IsEmbedding e) (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    {K : Set M} (hK : IsCompact K) :
    ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ u : Floer.HolomorphicSphere (D.complexStructure.freezeSmooth t),
        (∀ x, u.val x ∈ K) → (∃ x y, u.val x ≠ u.val y) → δ ≤ u.area form := by
  let gap (δ t : ℝ) : Prop :=
    ∀ u : Floer.HolomorphicSphere (D.complexStructure.freezeSmooth t),
      (∀ x, u.val x ∈ K) → (∃ x y, u.val x ≠ u.val y) → δ ≤ u.area form
  change ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, gap δ t
  by_contra hn
  let a (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hbad (n : ℕ) : ∃ t ∈ Icc (0 : ℝ) 1, ¬ gap (a n) t := by
    by_contra h
    apply hn
    refine ⟨a n, by dsimp [a]; positivity, fun t ht ↦ ?_⟩
    by_contra hg
    exact h ⟨t, ht, hg⟩
  choose t ht hbad using hbad
  obtain ⟨t₀, ht₀, σ, hσ, htend⟩ := isCompact_Icc.isSeqCompact ht
  let p (q : OnePoint ℕ) : ℝ := q.elim t₀ (t ∘ σ)
  have hp : Continuous p := (OnePoint.continuous_iff_from_nat p).2 (by
    simpa [p, Function.comp_def] using htend)
  have hJ (q : OnePoint ℕ) : form.Tames (D.complexStructure.freezeSmooth (p q)) := by
    rw [SmoothTwoForm.tames_iff]
    intro x v hv
    change 0 < form.eval₂ x v ((D.complexStructure.freezeSmooth (p q)).toEndomorphism x v)
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
    simpa only [ContMDiffAlmostComplexStructureFamily.tangentEndomorphism] using
      D.tame (p q) x v hv
  have hconv (x : M) (z : E) (hz : z ∈ (extChartAt I x).target) :
      TendstoContDiffAt ℝ 3 (fun q ↦ (D.complexStructure.freezeSmooth (p q)).inChart x)
        ((D.complexStructure.freezeSmooth (p OnePoint.infty)).inChart x)
        (𝓝 OnePoint.infty) z := by
    rw [tendstoContDiffAt_iff]
    intro k _
    have hcont := (StripCompactness.continuousOn_frozen_structure_jets D x k).comp
      (hp.comp continuous_fst |>.prodMk continuous_snd).continuousOn
      (show MapsTo (fun q : OnePoint ℕ × E ↦ (p q.1, q.2))
        (univ ×ˢ (extChartAt I x).target) (univ ×ˢ (extChartAt I x).target) from
        fun q hq ↦ ⟨mem_univ _, hq.2⟩)
    have hnear : univ ×ˢ (extChartAt I x).target ∈ 𝓝 ((OnePoint.infty : OnePoint ℕ), z) :=
      (isOpen_univ.prod (isOpen_extChartAt_target x)).mem_nhds ⟨mem_univ _, hz⟩
    have h := (hcont.continuousAt hnear).tendsto
    rw [nhds_prod_eq] at h
    exact h
  obtain ⟨δ, hδ, hgap⟩ := exists_eventually_pos_plane_area_gap_confined hJ hconv hemb he hK
  have hnat : Tendsto (fun n : ℕ ↦ (n : OnePoint ℕ)) atTop (𝓝 OnePoint.infty) :=
    (OnePoint.continuous_iff_from_nat id).1 continuous_id
  have ha : ∀ᶠ n in atTop, a (σ n) < δ :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop) (Iio_mem_nhds hδ)
  obtain ⟨n, hnδ, hg⟩ := (ha.and (hnat.eventually hgap)).exists
  apply hbad (σ n)
  intro u huK hnc
  have hc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 3 (fun z : ℂ ↦ (z : OnePoint ℂ)) := by
    simpa using ((OnePoint.contMDiff_coe (𝕜 := ℂ)).restrictScalars ℝ).of_le
      (show (3 : ℕ∞ω) ≤ ω from le_top)
  have hnonconst : ¬ ∃ x, EqOn (fun z : ℂ ↦ u.val (z : OnePoint ℂ))
      (fun _ ↦ x) univ := by
    rintro ⟨x, hx⟩
    have heq : ∀ z, u.val z = x := fun z ↦ OnePoint.denseRange_coe.induction_on z
      (isClosed_singleton.preimage u.property.1.continuous) (fun w ↦ hx (mem_univ w))
    obtain ⟨y, z, hyz⟩ := hnc
    exact hyz ((heq y).trans (heq z).symm)
  exact hnδ.le.trans (hg ((u.property.1.of_le (by simp)).comp hc)
    u.property.2 (StripCompactness.integrable_sphere_areaDensity u) (fun z ↦ huK z) hnonconst)

end Sphere

section Disc

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

/-- Confined copy of `JainFirst.exists_pos_disc_area_gap`. For a fixed smooth tame structure and a closed embedded
Lagrangian, every nonconstant pseudoholomorphic disc of class `C³` up to the boundary with values in the compact set
`K` has area bounded below by a common strictly positive number. Neither the target nor the label carrier need be
compact; the given embedding `e` replaces the Whitney embedding. -/
theorem exists_pos_disc_area_gap_confined {form : SmoothTwoForm I M}
    {J : SmoothAlmostComplexStructure I M} (hJ : form.Tames J) {hω : form.IsNondegenerate}
    {i : N → M} (hL : hω.IsLagrangianEmbedding I' i) (hC : IsClosed (range i))
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : M → W} (hemb : IsEmbedding e) (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    {K : Set M} (hK : IsCompact K) :
    ∃ ε > 0, ∀ ⦃u : ℂ → M⦄,
      ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (closedBall 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1,
        mfderiv 𝓘(ℝ, ℂ) I u z Complex.I = J (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ))) →
      MapsTo u (sphere 0 1) (range i) →
      MapsTo u (closedBall 0 1) K →
      (¬ ∃ x, EqOn u (fun _ ↦ x) (closedBall 0 1)) →
      ε ≤ ∫ z in closedBall (0 : ℂ) 1, boundaryAreaDensity form u (closedBall 0 1) z := by
  obtain ⟨ε, hε, hgap⟩ := exists_pos_halfPlane_area_gap_confined hJ hL hC hemb he hK
  refine ⟨ε, hε, fun u hu hCRi huL huK hnc ↦ ?_⟩
  have hCR := cr_on_closedDisc_of_interior J (hu.of_le (by norm_num)) hCRi
  let S := closedBall (0 : ℂ) 1
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_unitDisc
  have hint := (continuousOn_areaDensity form hS (hu.of_le (by norm_num))).integrableOn_compact
    (μ := volume) (isCompact_closedBall (0 : ℂ) 1)
  let T := boundaryHalfPlane
  let v := u ∘ cayley
  have hT : MeasurableSet T := (isClosed_le continuous_const Complex.continuous_im).measurableSet
  have hbij : BijOn cayley T (S \ {1}) := bijOn_sub_I_div_add_I_im_nonneg
  have hmaps : MapsTo cayley T S := hbij.mapsTo.mono_right sdiff_subset
  have hc : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 3 cayley T :=
    contMDiffOn_iff_contDiffOn.mpr fun z hz ↦
      ((contDiffAt_cayley hz).of_le (by simp)).contDiffWithinAt
  have hv := hu.comp hc hmaps
  have hD (z : ℂ) (hz : z ∈ T) (q : ℂ) :
      mfderivWithin 𝓘(ℝ, ℂ) I v T z q =
        mfderivWithin 𝓘(ℝ, ℂ) I u S (cayley z) (deriv cayley z * q) := by
    exact mfderivWithin_comp_complex_apply (uniqueDiffOn_setOfPred_le_im 0 z hz) hmaps
      (differentiableAt_cayley hz) (hu.mdifferentiableOn (by norm_num) _ (hmaps hz)) q
  have hvCR (z : ℂ) (hz : z ∈ T) :
      mfderivWithin 𝓘(ℝ, ℂ) I v T z Complex.I =
        J (v z) (mfderivWithin 𝓘(ℝ, ℂ) I v T z (1 : ℂ)) := by
    let D : ℂ →L[ℝ] TangentSpace I (u (cayley z)) := mfderivWithin 𝓘(ℝ, ℂ) I u S (cayley z)
    let A := J.toEndomorphism (u (cayley z))
    let a := deriv cayley z
    have hCR' : D Complex.I = A (D 1) := hCR _ (hmaps hz)
    have hAA (w : TangentSpace I (u (cayley z))) : A (A w) = -w := J.apply_apply _ w
    rw [hD z hz, hD z hz, mul_one]
    change D (a * Complex.I) = A (D a)
    exact D.toLinearMap.apply_mul_I_eq_of_apply_I_eq (A := A.toLinearMap) hCR' hAA a
  have ha (z : ℂ) (hz : z ∈ T) : boundaryAreaDensity form v T z =
      ‖deriv cayley z‖ ^ 2 • boundaryAreaDensity form u S (cayley z) := by
    exact areaDensity_comp_complex form (uniqueDiffOn_setOfPred_le_im 0 z hz) hmaps
      (differentiableAt_cayley hz) (hu.mdifferentiableOn (by norm_num) _ (hmaps hz))
  have hint' : IntegrableOn (boundaryAreaDensity form v T) T := by
    apply (integrableOn_congr_fun ha hT).2
    apply (integrableOn_image_iff_integrableOn_norm_deriv_sq_smul
      (fun z hz ↦ differentiableAt_cayley hz) hT hbij.injOn _).1
    rw [hbij.image_eq]
    exact hint.mono_set sdiff_subset
  have hvL (z : ℂ) (hz : z.im = 0) : v z ∈ range i := by
    have hz' : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hz]
    apply huL
    rw [mem_sphere_zero_iff_norm, hz']
    simp [cayley]
  have hvK : MapsTo v T K := huK.comp hmaps
  have hvnc : ¬ ∃ x, EqOn v (fun _ ↦ x) T := by
    rintro ⟨x, hx⟩
    apply hnc
    refine ⟨x, ?_⟩
    have hb : EqOn u (fun _ ↦ x) (ball (0 : ℂ) 1) := by
      intro w hw
      have h1 : w ≠ 1 := fun h ↦ by simp [h] at hw
      obtain ⟨z, hz, rfl⟩ := hbij.surjOn ⟨ball_subset_closedBall hw, h1⟩
      exact hx hz
    exact hb.of_subset_closure hu.continuousOn continuousOn_const ball_subset_closedBall
      (by rw [closure_ball _ one_ne_zero])
  have harea := integral_image_eq_integral_norm_deriv_sq_smul
    (fun z hz ↦ differentiableAt_cayley hz) hT hbij.injOn (boundaryAreaDensity form u S)
  rw [hbij.image_eq, ← setIntegral_congr_fun hT ha] at harea
  have hrestrict : (volume : Measure ℂ).restrict (S \ {1}) = volume.restrict S := by
    apply Measure.restrict_congr_set
    have hnull : ∀ᵐ z : ℂ ∂volume, z ∉ ({1} : Set ℂ) :=
      ae_iff.2 (by
        simp only [not_not]
        change (volume : Measure ℂ) ({1} : Set ℂ) = 0
        exact measure_singleton _)
    filter_upwards [hnull] with z hz
    simp [hz]
  exact (hgap hv hvCR hvL hint' hvK hvnc).trans_eq (harea.symm.trans (by rw [hrestrict]))

end Disc

section DiscCard

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- Confined copy of `JainFirst.Floer.HolomorphicDisc.le_area_of_gap`. A confined area gap applies to a holomorphic
disc of the Floer interface whose values on the closed disc lie in `K`. -/
theorem HolomorphicDisc.le_area_of_gap_confined {J : SmoothAlmostComplexStructure I M}
    {L K : Set M} {ε : ℝ}
    (hgap : ∀ ⦃u : ℂ → M⦄, ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (closedBall 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1,
        mfderiv 𝓘(ℝ, ℂ) I u z Complex.I = J (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ))) →
      MapsTo u (sphere 0 1) L →
      MapsTo u (closedBall 0 1) K →
      (¬ ∃ x, EqOn u (fun _ ↦ x) (closedBall 0 1)) →
      ε ≤ ∫ z in closedBall (0 : ℂ) 1, boundaryAreaDensity form u (closedBall 0 1) z)
    (u : Floer.HolomorphicDisc I L J) (huK : MapsTo u.val (closedBall 0 1) K)
    (hu : u.val.Nonconstant) : ε ≤ u.val.area form := by
  refine hgap (u.val.smooth.of_le (by norm_num)) u.property u.val.boundary huK ?_
  rintro ⟨x, hx⟩
  obtain ⟨z, w, hzw⟩ := hu
  exact hzw ((hx z.property).trans (hx w.property).symm)

end DiscCard

end JainFirst.Unconditional.CrossBlock.Confined
