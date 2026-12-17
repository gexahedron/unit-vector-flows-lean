module

public import JainFirst.StripBubble3Boundary
public import JainFirst.StripBubble3Footprints
public import JainFirst.StableExtraction2Area
import TauCeti.Analysis.Complex.ReImTopology
import JainFirst.BoundaryBootstrapMeasure

import TauCeti.Analysis.Calculus.TangentCone.Basic

import all JainFirst.LagrangianBoundaryEnergy
import all JainFirst.StripBubble2Separation
import all JainFirst.StripBubble3Boundary

/-!
# Native boundary footprints and local area convergence

Closed-edge C¹ convergence needs smoothness only on expanding windows. Boundary
source changes transport the actual native density to measurable footprints;
the real edge has zero planar measure.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Embedded C¹ convergence on the closed half-plane gives convergence of its
compact area integrals when smoothness holds only on exhausting tails. -/
theorem tendsto_compact_halfPlane_area_of_eventual_embedded_C1
    (form : SmoothTwoForm I M) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion I 𝓘(ℝ, W) ∞ e) {u : ℕ → ℂ → M} {v : ℂ → M}
    (hu : ∀ m : ℕ, ∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℂ) I 1 (u n)
      (boundaryHalfPlane ∩ ball 0 ((m : ℝ) + 2)))
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) I 1 v boundaryHalfPlane)
    (hval : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) (e ∘ v) atTop boundaryHalfPlane)
    (hder : TendstoLocallyUniformlyOn
      (fun n ↦ fderivWithin ℝ (e ∘ u n) boundaryHalfPlane)
      (fderivWithin ℝ (e ∘ v) boundaryHalfPlane) atTop boundaryHalfPlane)
    {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ boundaryHalfPlane) :
    Tendsto (fun n ↦ ∫ z in K, boundaryAreaDensity form (u n) boundaryHalfPlane z)
      atTop (𝓝 (∫ z in K, boundaryAreaDensity form v boundaryHalfPlane z)) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨m, hm⟩ := exists_nat_gt R
  let S := boundaryHalfPlane ∩ ball (0 : ℂ) ((m : ℝ) + 2)
  have hKS' : K ⊆ S := fun z hz ↦ ⟨hKS hz,
    mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 (hR hz)).trans_lt (by linarith))⟩
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_setOfPred_le_im 0).inter isOpen_ball
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hu m)
  have hs : StrictMono (fun n : ℕ ↦ n + N₀) := fun _ _ h ↦ Nat.add_lt_add_right h _
  have hd : TendstoLocallyUniformlyOn
      (fun n ↦ fderivWithin ℝ (e ∘ u (n + N₀)) S)
      (fderivWithin ℝ (e ∘ v) S) atTop S := by
    apply ((hder.comp_tendsto hs.tendsto_atTop).mono inter_subset_left).congr
      (fun n z hz ↦ (fderivWithin_inter (isOpen_ball.mem_nhds hz.2)).symm) |>.congr_right
    exact fun z hz ↦ (fderivWithin_inter (isOpen_ball.mem_nhds hz.2)).symm
  have h := StableExtraction.tendsto_setIntegral_areaDensity_of_embedded_C1 form he he'
    hS hS Subset.rfl (fun n ↦ hN₀ _ (Nat.le_add_left _ _)) (hv.mono inter_subset_left)
    ((hval.comp_tendsto hs.tendsto_atTop).mono inter_subset_left) hd hK hKS'
  have heq (f : ℂ → M) :
      (∫ z in K, boundaryAreaDensity form f S z) =
        ∫ z in K, boundaryAreaDensity form f boundaryHalfPlane z := by
    apply setIntegral_congr_fun hK.measurableSet
    intro z hz
    simp only [boundaryAreaDensity, S,
      mfderivWithin_inter (isOpen_ball.mem_nhds (hKS' hz).2)]
  simp only [heq] at h
  exact (tendsto_add_atTop_iff_nat N₀).1 h

variable {form : SmoothTwoForm I M} {D : Floer.StripData form} {L₀ L₁ : Set M}
  {input output : Floer.HamiltonianChord D L₀ L₁}

/-- The actual source footprint of either boundary coordinate is an affine
footprint, with a negative scale at the upper edge. -/
theorem boundaryAffine_image (upper : Bool) (s ε : ℝ) (K : Set ℂ) :
    boundaryAffine upper s ε '' K =
      affineFootprint (if upper then (s : ℂ) + Complex.I else (s : ℂ))
        (if upper then -ε else ε) K := by
  unfold affineFootprint
  apply congrArg (fun f : ℂ → ℂ ↦ f '' K)
  funext z
  cases upper <;> simp [boundaryAffine, real_smul, sub_eq_add_neg]

omit [I.Boundaryless] in
/-- At positive scale, boundary source mass is exactly the native energy of
its actual footprint. This identity requires no limiting map or energy limit. -/
theorem integral_boundaryAffine_density (upper : Bool) (s : ℝ) {ε : ℝ}
    (hε : 0 < ε) {K : Set ℂ} (hK : MeasurableSet K) (u : Floer.Strip D input output) :
    (∫ z in boundaryAffine upper s ε '' K, u.complexDensity z) =
      ∫ z in K, ε ^ 2 * u.complexDensity (boundaryAffine upper s ε z) := by
  rw [boundaryAffine_image, integral_affineFootprint hK _
    (by cases upper <;> simpa using hε.ne')]
  apply setIntegral_congr_fun hK
  intro z _
  cases upper <;> simp [boundaryAffine, real_smul, sub_eq_add_neg]

omit [I.Boundaryless] in
/-- Fixed-window native boundary mass limits give compact shrinking footprints
carrying the entire limiting half-plane area along one strict subsequence. -/
theorem exists_shrinking_boundaryFootprints_of_local_mass_limits
    (u : ℕ → Floer.Strip D input output) (upper : Bool) {s ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) {a : ℂ → ℝ}
    (ha : IntegrableOn a boundaryHalfPlane)
    (hlocal : ∀ m : ℕ, Tendsto (fun n ↦ ∫ z in
      boundaryAffine upper (s n) (ε n) ''
        (boundaryHalfPlane ∩ closedBall 0 ((m : ℝ) + 1)), (u n).complexDensity z)
      atTop (𝓝 (∫ z in boundaryHalfPlane ∩ closedBall 0 ((m : ℝ) + 1), a z))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun m ↦ |ε (σ m)| * ((m : ℝ) + 1)) atTop (𝓝 0) ∧
      Tendsto (fun m ↦ ∫ z in boundaryAffine upper (s (σ m)) (ε (σ m)) ''
        (boundaryHalfPlane ∩ closedBall 0 ((m : ℝ) + 1)), (u (σ m)).complexDensity z)
        atTop (𝓝 (∫ z in boundaryHalfPlane, a z)) ∧
      ∀ m, IsCompact (boundaryAffine upper (s (σ m)) (ε (σ m)) ''
        (boundaryHalfPlane ∩ closedBall 0 ((m : ℝ) + 1))) := by
  let K (m : ℕ) := boundaryHalfPlane ∩ closedBall (0 : ℂ) ((m : ℝ) + 1)
  have hK (m : ℕ) : IsCompact (K m) := (isCompact_closedBall _ _).of_isClosed_subset
    ((isClosed_le continuous_const continuous_im).inter isClosed_closedBall) inter_subset_right
  have hUnion : (⋃ m, K m) = boundaryHalfPlane := by
    ext z
    constructor
    · intro hz
      obtain ⟨m, hm⟩ := mem_iUnion.1 hz
      exact hm.1
    · intro hz
      obtain ⟨m, hm⟩ := exists_nat_gt ‖z‖
      exact mem_iUnion.2 ⟨m, hz, mem_closedBall_zero_iff.2 (by linarith)⟩
  have hex := tendsto_setIntegral_of_monotone (μ := volume) (f := a)
    (fun m ↦ (hK m).measurableSet)
    (fun m n hmn ↦ inter_subset_inter_right _ (closedBall_subset_closedBall
      (add_le_add (Nat.cast_le.2 hmn) (le_refl (1 : ℝ)))))
    (show IntegrableOn a (⋃ m, K m) by rwa [hUnion])
  rw [hUnion] at hex
  obtain ⟨σ, hσ, hm, hr⟩ := exists_shrinking_mass_diagonal hlocal hex hε
  refine ⟨σ, hσ, hr, hm, fun m ↦ (hK m).image ?_⟩
  cases upper
  · change Continuous (fun z : ℂ ↦ (s (σ m) : ℂ) + (ε (σ m) : ℂ) * z)
    fun_prop
  · change Continuous (fun z : ℂ ↦ (s (σ m) : ℂ) + Complex.I - (ε (σ m) : ℂ) * z)
    fun_prop

omit [I.Boundaryless] in
/-- On a bounded half-plane window, actual area and rescaled native density
agree almost everywhere. Both closed strip edges are covered by the same formula. -/
theorem boundaryAffine_areaDensity_ae (u : Floer.Strip D input output)
    (hH : ∀ t x, D.hamiltonian (t, x) = 0) (upper : Bool) (s : ℝ)
    {ε R : ℝ} (hε : 0 < ε) (hR : ε * R < 1) :
    ∀ᵐ z ∂volume.restrict (boundaryHalfPlane ∩ closedBall 0 R),
      boundaryAreaDensity form (u.complexMap ∘ boundaryAffine upper s ε)
        boundaryHalfPlane z = ε ^ 2 * u.complexDensity (boundaryAffine upper s ε z) := by
  let S := boundaryHalfPlane ∩ ball (0 : ℂ) (R + 1)
  have hmeas : MeasurableSet (boundaryHalfPlane ∩ closedBall (0 : ℂ) R) :=
    (isClosed_le continuous_const continuous_im).measurableSet.inter measurableSet_closedBall
  filter_upwards [ae_restrict_mem hmeas, ae_restrict_of_ae Complex.ae_im_ne_zero] with z hz hz₀
  have hzi : 0 < z.im := lt_of_le_of_ne hz.1 (Ne.symm hz₀)
  have hbound : z.im ≤ R := (le_abs_self _).trans
    ((abs_im_le_norm z).trans (mem_closedBall_zero_iff.1 hz.2))
  have htime : (boundaryAffine upper s ε z).im ∈ Ioo (0 : ℝ) 1 := by
    have hpos := mul_pos hε hzi
    have hlt := (mul_le_mul_of_nonneg_left hbound hε.le).trans_lt hR
    cases upper <;> simp only [boundaryAffine, Bool.false_eq_true, ↓reduceIte, add_im,
      sub_im, ofReal_im, I_im, mul_im, ofReal_re, zero_mul, add_zero, zero_add] <;>
      constructor <;> linarith
  have hopen : IsOpen {z : ℂ | (0 : ℝ) < z.im} :=
    isOpen_lt continuous_const continuous_im
  have hHPn : boundaryHalfPlane ∈ 𝓝 z := mem_of_superset (hopen.mem_nhds hzi)
    (fun z h ↦ by change 0 ≤ z.im; exact h.le)
  rw [boundaryAreaDensity, mfderivWithin_of_mem_nhds hHPn]
  have hg := (hasDerivAt_boundaryAffine upper s ε z).differentiableAt
  have h := StableExtraction.boundaryAreaDensity_comp_complex form
    (uniqueDiffOn_univ z (mem_univ z)) (mapsTo_univ _ _) hg
    (((u.complexMap_smoothOn Subset.rfl).contMDiffAt
      ((isOpen_Ioo.preimage continuous_im).mem_nhds htime)).mdifferentiableAt (by simp))
  rw [boundaryAreaDensity, mfderivWithin_univ,
    u.complexMap_areaDensity hH htime, (hasDerivAt_boundaryAffine upper s ε z).deriv] at h
  cases upper <;> simpa [sq_abs] using h

end JainFirst.StripCompactness
