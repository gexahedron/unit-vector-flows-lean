module

public import JainFirst.Native.BlockC2Bubbles
public import JainFirst.CompactnessG3dHalfPlane
public import JainFirst.StripBubble4Area
public import JainFirst.StripCompactnessConcentration
public import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Calculus.TangentCone.Basic
import all JainFirst.Floer.StripClass
import all JainFirst.StripBubble2Native
import all JainFirst.StripBubble3Boundary
import all JainFirst.StripCompactnessRescaling
import all JainFirst.TiltedTorusTransverse

/-!
# Actual block mean-value estimates at both strip edges

The compact target and either compact embedded Lagrangian give uniform ambient
half-plane estimates for the fixed product structure. The native adapter uses
the actual strip equation, including the source edge, and the actual native
energy on its affine footprint. No mean-value inequality is an input.

Image confinement and a small footprint mass are the usual local hypotheses.
The source windows below cover either half of the strip after a real translation.
Global concentration and compatible stable extraction remain separate steps.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.StripCompactness
open JainFirst.TiltedTorus
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

private theorem block_constant_structure_jets (x : Fin 3 → UnitSphere)
    (z : Fin 3 → EuclideanSpace ℝ (Fin 2)) (hz : z ∈ (extChartAt vertexModel x).target) :
    TendstoContDiffAt ℝ 3
      (fun _ : OnePoint ℕ ↦ (potentialProductStructure (Fin 3)).inChart x)
      ((potentialProductStructure (Fin 3)).inChart x) (𝓝 OnePoint.infty) z :=
  (((potentialProductStructure (Fin 3)).contDiffOn_inChart x).contDiffAt
    ((isOpen_extChartAt_target x).mem_nhds hz)).of_le
      (by simp : (3 : ℕ∞ω) ≤ ∞) |>.tendstoContDiffAt_const

private theorem exists_block_halfPlane_meanValue (t : ℝ) (upper : Bool) :
    ∃ η > 0, ∃ δ > 0, ∃ B > 0,
      ∀ ⦃u : ℂ → (Fin 3 → UnitSphere)⦄ ⦃z : ℂ⦄ ⦃r : ℝ⦄,
        z ∈ boundaryHalfPlane → 0 < r →
        let S := ball z r ∩ boundaryHalfPlane
        let a := boundaryAreaDensity (sphereProductForm (Fin 3)) u boundaryHalfPlane
        ContMDiffOn 𝓘(ℝ, ℂ) vertexModel 3 u S →
        (∀ w ∈ S, mfderivWithin 𝓘(ℝ, ℂ) vertexModel u boundaryHalfPlane w I =
          potentialProductStructure (Fin 3) (u w)
            (mfderivWithin 𝓘(ℝ, ℂ) vertexModel u boundaryHalfPlane w (1 : ℂ))) →
        (∀ w ∈ ball z r, w.im = 0 →
          u w ∈ stripLabels (TiltedTorus.vertexTorus t) trine upper) →
        MapsTo u S (blockAmbient ⁻¹' ball (blockAmbient (u z)) η) →
        IntegrableOn a S → (∫ w in S, a w) < δ →
        r ^ 2 * ‖fderivWithin ℝ (blockAmbient ∘ u) boundaryHalfPlane z‖ ^ 2 ≤
          B * ∫ w in S, a w := by
  cases upper
  · obtain ⟨η, hη, δ, hδ, B, hB, h⟩ :=
      exists_eventually_uniform_relativeBall_area_estimate_halfPlane
        blockAmbient_isEmbedding blockAmbient_smooth
        (fun _ : OnePoint ℕ ↦ (productStructure_compatible (Fin 3)).tames)
        (lowerParam_lagrangian t) block_constant_structure_jets
    refine ⟨η, hη, δ, hδ, B, hB, ?_⟩
    simpa only [Set.mem_ofPred_eq, range_lowerParam, stripLabels] using mem_of_mem_nhds h
  · obtain ⟨η, hη, δ, hδ, B, hB, h⟩ :=
      exists_eventually_uniform_relativeBall_area_estimate_halfPlane
        blockAmbient_isEmbedding blockAmbient_smooth
        (fun _ : OnePoint ℕ ↦ (productStructure_compatible (Fin 3)).tames)
        upperParam_lagrangian block_constant_structure_jets
    refine ⟨η, hη, δ, hδ, B, hB, ?_⟩
    simpa only [Set.mem_ofPred_eq, range_upperParam, stripLabels] using mem_of_mem_nhds h

private theorem boundaryAffine_unit_injective (upper : Bool) (s : ℝ) :
    Injective (boundaryAffine upper s 1) := by
  intro z w h
  cases upper <;> simpa only [boundaryAffine, Bool.false_eq_true, ↓reduceIte,
    Complex.ofReal_one, one_mul, add_left_cancel_iff, sub_right_inj] using h

/-- Uniform actual native mean-value estimates on either edge, paid by the full native
footprint mass. No derivative estimate, extraction or index hypothesis is assumed. -/
theorem exists_block_edge_meanValue (t : ℝ) (upper : Bool) :
    ∃ η > 0, ∃ δ > 0, ∃ B > 0,
      ∀ {input output : Chord t} (u : NativeInterface.Strip input output)
        (s : ℝ) {z : ℂ} {r : ℝ}, z ∈ boundaryHalfPlane → ‖z‖ ≤ 1 / 2 →
        0 < r → r < 1 / 4 →
        let g := boundaryAffine upper s 1
        let S := ball z r ∩ boundaryHalfPlane
        MapsTo (u.complexMap ∘ g) S
          (blockAmbient ⁻¹' ball (blockAmbient (u.complexMap (g z))) η) →
        (∫ w in g '' S, u.complexDensity w) < δ →
        r ^ 2 * ‖fderivWithin ℝ (blockAmbient ∘ u.complexMap ∘ g)
          boundaryHalfPlane z‖ ^ 2 ≤ B * ∫ w in g '' S, u.complexDensity w := by
  obtain ⟨η, hη, δ, hδ, B, hB, hmean⟩ := exists_block_halfPlane_meanValue t upper
  refine ⟨η, hη, δ, hδ, B, hB, ?_⟩
  intro input output u s z r hz hzn hr hrsmall g S hmap hsmall
  have hSm : MeasurableSet S :=
    measurableSet_ball.inter (isClosed_le continuous_const continuous_im).measurableSet
  have hSsub : S ⊆ boundaryHalfPlane ∩ closedBall 0 (3 / 4) := by
    intro w hw
    refine ⟨hw.2, mem_closedBall_zero_iff.2 ?_⟩
    have hd : ‖w - z‖ < r := by simpa only [dist_eq_norm] using mem_ball.1 hw.1
    have hn := norm_le_norm_sub_add w z
    linarith
  have hinto : MapsTo g S complexStrip := fun w hw ↦
    boundaryAffine_mem_strip upper s (by norm_num) (by norm_num) (hSsub hw)
  have huniq : UniqueDiffOn ℝ S := by
    dsimp only [S]
    rw [inter_comm]
    exact (uniqueDiffOn_setOfPred_le_im 0).inter isOpen_ball
  have hcr (w : ℂ) (hw : w ∈ S) :
      mfderivWithin 𝓘(ℝ, ℂ) vertexModel (u.complexMap ∘ g) boundaryHalfPlane w I =
        potentialProductStructure (Fin 3) (u.complexMap (g w))
          (mfderivWithin 𝓘(ℝ, ℂ) vertexModel (u.complexMap ∘ g)
            boundaryHalfPlane w (1 : ℂ)) := by
    have h := u.complexMap_comp_equationWithin stripData_hamiltonian hw
      (huniq w hw) hinto (hasDerivAt_boundaryAffine upper s 1 w).differentiableAt
    simpa only [S, inter_comm (ball z r) boundaryHalfPlane,
      mfderivWithin_inter (isOpen_ball.mem_nhds hw.1), block_freezeSmooth,
      Function.comp_apply] using h
  have harea : boundaryAreaDensity (sphereProductForm (Fin 3))
        (u.complexMap ∘ g) boundaryHalfPlane =ᵐ[volume.restrict S]
      fun w ↦ u.complexDensity (g w) := by
    have h := ae_restrict_of_ae_restrict_of_subset hSsub
      (boundaryAffine_areaDensity_ae u stripData_hamiltonian upper s
        (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) * (3 / 4) < 1))
    filter_upwards [h] with w hw
    simpa only [one_pow, one_mul] using hw
  have hg (w : ℂ) : DifferentiableAt ℂ g w :=
    (hasDerivAt_boundaryAffine upper s 1 w).differentiableAt
  have hgsmooth : ContDiff ℝ ∞ g := by
    cases upper
    · change ContDiff ℝ ∞ (fun w : ℂ ↦ (s : ℂ) + (1 : ℂ) * w)
      fun_prop
    · change ContDiff ℝ ∞ (fun w : ℂ ↦ (s : ℂ) + I - (1 : ℂ) * w)
      fun_prop
  have hder (w : ℂ) : ‖deriv g w‖ ^ 2 = 1 := by
    dsimp only [g]
    rw [(hasDerivAt_boundaryAffine upper s 1 w).deriv]
    cases upper <;> norm_num
  have hint : IntegrableOn (fun w ↦ u.complexDensity (g w)) S := by
    have h := (integrableOn_image_iff_integrableOn_norm_deriv_sq_smul
      (fun w _ ↦ hg w) hSm (boundaryAffine_unit_injective upper s).injOn u.complexDensity).1
        u.integrable_complexDensity.integrableOn
    simpa only [hder, one_smul] using h
  have heq : (∫ w in S, boundaryAreaDensity (sphereProductForm (Fin 3))
        (u.complexMap ∘ g) boundaryHalfPlane w) =
      ∫ w in g '' S, u.complexDensity w := by
    rw [integral_congr_ae harea]
    simpa only [one_pow, one_mul] using
      (integral_boundaryAffine_density upper s (by norm_num : (0 : ℝ) < 1) hSm u).symm
  have h := hmean hz hr
    (u.complexMap_smooth.comp hgsmooth.contMDiff.contMDiffOn hinto |>.of_le (by simp))
    hcr (fun w _ hw ↦ by
      cases upper
      · simpa only [stripLabels, g, Function.comp_apply, Bool.false_eq_true, ↓reduceIte] using
          u.boundaryAffine_boundary false s 1 hw
      · simpa only [stripLabels, g, Function.comp_apply, ↓reduceIte] using
          u.boundaryAffine_boundary true s 1 hw) hmap
    (hint.congr_fun_ae harea.symm) (by rw [heq]; exact hsmall)
  change r ^ 2 * ‖fderivWithin ℝ (blockAmbient ∘ u.complexMap ∘ g)
    boundaryHalfPlane z‖ ^ 2 ≤ B * ∫ w in S,
      boundaryAreaDensity (sphereProductForm (Fin 3)) (u.complexMap ∘ g)
        boundaryHalfPlane w at h
  rwa [heq] at h

private def edgeIsometry (upper : Bool) (s : ℝ) : ℂ ≃ᵢ ℂ :=
  if upper then IsometryEquiv.subLeft ((s : ℂ) + I) else IsometryEquiv.addLeft (s : ℂ)

private theorem edgeIsometry_apply (upper : Bool) (s : ℝ) (w : ℂ) :
    edgeIsometry upper s w = boundaryAffine upper s 1 w := by
  cases upper <;> simp [edgeIsometry, boundaryAffine]

private theorem edge_meanValue_to_strip {t : ℝ} (upper : Bool) {η δ B : ℝ}
    (hmean : ∀ {input output : Chord t} (u : NativeInterface.Strip input output)
      (s : ℝ) {z : ℂ} {r : ℝ}, z ∈ boundaryHalfPlane → ‖z‖ ≤ 1 / 2 →
      0 < r → r < 1 / 4 →
      let g := boundaryAffine upper s 1
      let S := ball z r ∩ boundaryHalfPlane
      MapsTo (u.complexMap ∘ g) S
        (blockAmbient ⁻¹' ball (blockAmbient (u.complexMap (g z))) η) →
      (∫ w in g '' S, u.complexDensity w) < δ →
      r ^ 2 * ‖fderivWithin ℝ (blockAmbient ∘ u.complexMap ∘ g)
        boundaryHalfPlane z‖ ^ 2 ≤ B * ∫ w in g '' S, u.complexDensity w)
    {input output : Chord t} (u : NativeInterface.Strip input output)
    {z : ℂ} (_hz : z ∈ complexStrip)
    (hside : (if upper then 1 - z.im else z.im) ∈ Icc (0 : ℝ) (1 / 2))
    {r : ℝ} (hr : 0 < r) (hrsmall : r < 1 / 4)
    (hmap : MapsTo u.complexMap (ball z r ∩ complexStrip)
      (blockAmbient ⁻¹' ball (blockAmbient (u.complexMap z)) η))
    (hsmall : (∫ w in ball z r ∩ complexStrip, u.complexDensity w) < δ) :
    r ^ 2 * ‖fderivWithin ℝ (blockAmbient ∘ u.complexMap) complexStrip z‖ ^ 2 ≤
      B * ∫ w in ball z r ∩ complexStrip, u.complexDensity w := by
  let d : ℝ := if upper then 1 - z.im else z.im
  let ζ : ℂ := (d : ℂ) * I
  let e := edgeIsometry upper z.re
  let g := boundaryAffine upper z.re 1
  let S := ball ζ r ∩ boundaryHalfPlane
  have hdnonneg : 0 ≤ d := hside.1
  have hdle : d ≤ 1 / 2 := hside.2
  have hζH : ζ ∈ boundaryHalfPlane := by simpa [ζ, boundaryHalfPlane] using hside.1
  have hζnorm : ‖ζ‖ ≤ 1 / 2 := by
    simpa only [ζ, norm_mul, Complex.norm_real, norm_I, mul_one, Real.norm_eq_abs,
      abs_of_nonneg hdnonneg] using hdle
  have hcenter : g ζ = z := by
    cases upper <;> apply Complex.ext <;> simp [g, boundaryAffine, ζ, d]
  have heg : ∀ w, e w = g w := edgeIsometry_apply upper z.re
  have hinto : MapsTo g S complexStrip := by
    intro w hw
    apply boundaryAffine_mem_strip upper z.re (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) * (3 / 4) ≤ 1)
    refine ⟨hw.2, mem_closedBall_zero_iff.2 ?_⟩
    have hd : ‖w - ζ‖ < r := by simpa only [dist_eq_norm] using mem_ball.1 hw.1
    have hn := norm_le_norm_sub_add w ζ
    linarith
  have himage : g '' S = ball z r ∩ complexStrip := by
    apply Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨mem_ball.2 ?_, hinto hw⟩
      rw [← hcenter, ← heg w, ← heg ζ, e.dist_eq]
      exact mem_ball.1 hw.1
    · intro w hw
      refine ⟨e.symm w, ⟨mem_ball.2 ?_, ?_⟩, ?_⟩
      · have hz' : e.symm z = ζ := by
          apply e.injective
          simp only [e.apply_symm_apply, heg, hcenter]
        rw [← hz', e.symm.dist_eq]
        exact mem_ball.1 hw.1
      · change 0 ≤ (e.symm w).im
        have hw' : w.im ∈ Icc (0 : ℝ) 1 := hw.2
        cases upper
        · simpa [e, edgeIsometry] using hw'.1
        · simpa [e, edgeIsometry] using sub_nonneg.2 hw'.2
      · rw [← heg, e.apply_symm_apply]
  have hSuniq : UniqueDiffOn ℝ S := by
    dsimp only [S]
    rw [inter_comm]
    exact (uniqueDiffOn_setOfPred_le_im 0).inter isOpen_ball
  have hζS : ζ ∈ S := ⟨mem_ball_self hr, hζH⟩
  have hnorm := u.norm_boundaryAffine_derivative (blockAmbient_smooth.of_le (by simp))
    upper z.re 1 hζS (hSuniq ζ hζS) hinto
  change ‖fderivWithin ℝ (blockAmbient ∘ u.complexMap ∘ g) S ζ‖ =
    |(1 : ℝ)| * ‖fderivWithin ℝ (blockAmbient ∘ u.complexMap) complexStrip (g ζ)‖ at hnorm
  simp only [S, inter_comm (ball ζ r) boundaryHalfPlane,
    fderivWithin_inter (isOpen_ball.mem_nhds hζS.1), abs_one, one_mul, hcenter] at hnorm
  have hlocalMap : MapsTo (u.complexMap ∘ g) S
      (blockAmbient ⁻¹' ball (blockAmbient (u.complexMap (g ζ))) η) := by
    intro w hw
    rw [hcenter]
    exact hmap (himage ▸ mem_image_of_mem g hw)
  have hsmall' : (∫ w in g '' S, u.complexDensity w) < δ := by
    rw [himage]
    exact hsmall
  have hm := hmean u z.re (z := ζ) (r := r) hζH hζnorm hr hrsmall hlocalMap hsmall'
  change r ^ 2 * ‖fderivWithin ℝ (blockAmbient ∘ u.complexMap ∘ g)
    boundaryHalfPlane ζ‖ ^ 2 ≤ B * ∫ w in g '' S, u.complexDensity w at hm
  rwa [hnorm, himage] at hm

/-- The usual image-local mean-value inequality holds uniformly on the entire actual
closed block strip, with its native density and full ambient derivative. -/
theorem exists_block_strip_meanValue (t : ℝ) :
    ∃ η > 0, ∃ δ > 0, ∃ B > 0,
      ∀ {input output : Chord t} (u : NativeInterface.Strip input output)
        {z : ℂ} {r : ℝ}, z ∈ complexStrip → 0 < r → r < 1 / 4 →
        MapsTo u.complexMap (ball z r ∩ complexStrip)
          (blockAmbient ⁻¹' ball (blockAmbient (u.complexMap z)) η) →
        (∫ w in ball z r ∩ complexStrip, u.complexDensity w) < δ →
        r ^ 2 * ‖fderivWithin ℝ (blockAmbient ∘ u.complexMap) complexStrip z‖ ^ 2 ≤
          B * ∫ w in ball z r ∩ complexStrip, u.complexDensity w := by
  obtain ⟨η₀, hη₀, δ₀, hδ₀, B₀, hB₀, h₀⟩ := exists_block_edge_meanValue t false
  obtain ⟨η₁, hη₁, δ₁, hδ₁, B₁, hB₁, h₁⟩ := exists_block_edge_meanValue t true
  refine ⟨min η₀ η₁, lt_min hη₀ hη₁, min δ₀ δ₁, lt_min hδ₀ hδ₁,
    max B₀ B₁, hB₀.trans_le (le_max_left _ _), ?_⟩
  intro input output u z r hz hr hrsmall hmap hsmall
  have hz' : z.im ∈ Icc (0 : ℝ) 1 := hz
  have hnonneg : 0 ≤ ∫ w in ball z r ∩ complexStrip, u.complexDensity w :=
    setIntegral_nonneg_of_ae (Eventually.of_forall u.complexDensity_nonneg)
  by_cases hhalf : z.im ≤ 1 / 2
  · have h := edge_meanValue_to_strip false h₀ u hz ⟨hz'.1, hhalf⟩ hr hrsmall
      (hmap.mono_right (preimage_mono (ball_subset_ball (min_le_left _ _))))
      (hsmall.trans_le (min_le_left _ _))
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnonneg)
  · have hside : (if true then 1 - z.im else z.im) ∈ Icc (0 : ℝ) (1 / 2) := by
      change 1 - z.im ∈ Icc (0 : ℝ) (1 / 2)
      constructor <;> linarith [hz'.2]
    have h := edge_meanValue_to_strip true h₁ u hz hside hr hrsmall
      (hmap.mono_right (preimage_mono (ball_subset_ball (min_le_right _ _))))
      (hsmall.trans_le (min_le_right _ _))
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hnonneg)

/-- Every energy-bounded actual block sequence has one finite concentration set on the
whole closed strip, with locally uniform convergence and compact-set gradient bounds.
The sequence may range over arbitrary integral classes. Energy can still escape at the ends. -/
theorem exists_block_concentration_subseq (t : ℝ) :
    ∃ ε > 0, ∀ {input output : Chord t} (u : ℕ → NativeInterface.Strip input output)
      {A : ℝ}, (∀ n, (u n).energy ≤ A) →
      ∃ (σ : ℕ → ℕ) (Z : Finset ℂ) (v : ℂ → (Fin 3 → Vec3)),
        StrictMono σ ∧ ↑Z ⊆ complexStrip ∧ (Z.card : ℝ) * ε ≤ A ∧
        (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
          ε ≤ ∫ w in ball z r ∩ complexStrip, (u (σ n)).complexDensity w) ∧
        ContinuousOn v (complexStrip \ ↑Z) ∧
        MapsTo v (complexStrip \ ↑Z) (range blockAmbient) ∧
        TendstoLocallyUniformlyOn (fun n ↦ blockAmbient ∘ (u (σ n)).complexMap) v atTop
          (complexStrip \ ↑Z) ∧
        ∀ K, IsCompact K → K ⊆ complexStrip \ ↑Z →
          ∃ C, ∀ n, ∀ z ∈ K,
            ‖fderivWithin ℝ (blockAmbient ∘ (u (σ n)).complexMap) complexStrip z‖ ≤ C := by
  obtain ⟨η, hη, δ, hδ, B, hB, hmean⟩ := exists_block_strip_meanValue t
  refine ⟨min δ ((η / 3) ^ 2 / B),
    lt_min hδ (div_pos (pow_pos (div_pos hη (by norm_num)) 2) hB), ?_⟩
  intro input output u A hA
  apply exists_strip_subseq_off_finset_of_meanValue
    (isCompact_range blockAmbient_smooth.continuous)
    (u := fun n ↦ blockAmbient ∘ (u n).complexMap)
    (e := fun n ↦ (u n).complexDensity)
    (fun n ↦ (contMDiffOn_iff_contDiffOn.1
      (blockAmbient_smooth.comp_contMDiffOn (u n).complexMap_smooth)).of_le (by simp))
    (fun n z _ ↦ mem_range_self _) (fun n z _ ↦ (u n).complexDensity_nonneg z)
    (fun n ↦ (u n).integrable_complexDensity.integrableOn)
    (fun n ↦ (footprint_energy_le (u n) complexStrip).trans (hA n))
    hη hδ hB (by norm_num : (0 : ℝ) < 1 / 4)
  intro n z hz r hr hmap hsmall
  exact hmean (u n) hz hr.1 hr.2 hmap hsmall

end JainFirst.Native.Slice.Block
