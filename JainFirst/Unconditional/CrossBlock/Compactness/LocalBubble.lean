module

public import JainFirst.StripNativeConcentration
public import JainFirst.Unconditional.CrossBlock.Compactness.Interfaces
public import JainFirst.Unconditional.CrossBlock.Compactness.DensityBound
public import JainFirst.Unconditional.CrossBlock.Compactness.LocalSphere
public import JainFirst.Unconditional.CrossBlock.Compactness.LocalDisc
import all JainFirst.StripNativeConcentration

/-!
# The confined local first bubble (G1)

Package P4 (second half) of the confined compactness plan
(`research/agents/cross_block_bubbles/compactness/PLAN.md`), acceptance statement G1:
`confinedLocalBubble`, whose conclusion is `ConfinedLocalBubble P L₀ L₁ K` of `Interfaces.lean`.

For a sequence of zero-Hamiltonian strips with bounded energy and values in a compact set `K`, positive mass
concentration at a point `z` of the strip produces a nonconstant holomorphic sphere for the structure frozen at
`z.im`, or (if `z` is on an edge) a nonconstant holomorphic disc with boundary on the corresponding label, whose
area is at most any eventual bound `C` of the strip mass on a measurable neighbourhood of `z`.

The proof is the body of `exists_native_concentration_cost` (`JainFirst/StripNativeConcentration.lean:150–193`)
with the δ-contradiction replaced by output (PLAN §2.2 item 5):

1. blow-up centres (`exists_native_blowup_centers_of_concentrated_mass_confined`);
2. Hofer-normalized scales (`exists_normalized_strip_scales`) and the trichotomy of rescaled boundary distances
   (`exists_strip_rescaling_trichotomy`);
3. infinite distances: the confined local sphere (`exists_sphere_of_native_infinite_boundary_distances_local_mass_confined`),
   whose area is at most `C` directly; finite distance to an edge: the confined local disc
   (`exists_disc_of_native_finite_boundary_distance_confined`), whose area is the limit of the masses of shrinking
   footprints, which eventually lie in a ball around `z` inside the neighbourhood (`boundary_area_le_eventual_ball_mass`).
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CrossBlock.Confined

open JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private theorem uniqueDiffOn_complexStrip_confined : UniqueDiffOn ℝ complexStrip := by
  apply uniqueDiffOn_convex ((convex_halfSpace_im_ge (0 : ℝ)).inter (convex_halfSpace_im_le (1 : ℝ)))
  let U : Set ℂ := {z | z.im ∈ Ioo (0 : ℝ) 1}
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_im
  have hUS : U ⊆ complexStrip := fun _ hz ↦ Ioo_subset_Icc_self hz
  have hz : Complex.I / 2 ∈ U := by norm_num [U]
  exact ⟨Complex.I / 2, interior_mono hUS (by rwa [hU.interior_eq])⟩

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M}

/-- **The confined local first bubble (G1).** For zero Hamiltonian, closed Lagrangian labels and a given smooth
embedding of the target, every sequence of strips with bounded energy and values in a compact set `K` that
concentrates positive mass at a point `z` produces a nonconstant holomorphic sphere (structure frozen at `z.im`),
or, at an edge, a nonconstant holomorphic disc on the label of that edge, whose area is at most any eventual bound
of the strip mass on a measurable neighbourhood of `z`. -/
theorem confinedLocalBubble (P : Floer.StripData form) (hω : form.IsSymplectic) {e : M → W}
    (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    {L₀ L₁ : Set M} (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    (hH : ∀ t x, P.hamiltonian (t, x) = 0) {K : Set M} (hK : IsCompact K) :
    ConfinedLocalBubble P L₀ L₁ K := by
  subst hL₀ hL₁
  intro input output v B hB hvK z χ hχ hconc U' hU' hnear C hC
  obtain ⟨σ, zs, hσ, hzs, hzlim, hblow⟩ :=
    exists_native_blowup_centers_of_concentrated_mass_confined he he' hH hK v hvK hχ hconc
  have hz : z ∈ complexStrip :=
    isClosed_complexStrip.mem_of_tendsto hzlim (Eventually.of_forall hzs)
  let u (n : ℕ) := v (σ n)
  have huK (n : ℕ) : range (u n).map ⊆ K := hvK (σ n)
  have hf (n : ℕ) : ContDiffOn ℝ ∞ (e ∘ (u n).complexMap) complexStrip :=
    contMDiffOn_iff_contDiffOn.1 (he'.contMDiff.comp_contMDiffOn (u n).complexMap_smooth)
  obtain ⟨c, ε, R, hcS, hε, hc, hε₀, hR, -, hscale⟩ := exists_normalized_strip_scales
    (fun n ↦ ((hf n).continuousOn_fderivWithin uniqueDiffOn_complexStrip_confined (by simp)).norm)
    (fun _ _ _ ↦ norm_nonneg _) hzs hz hzlim hblow
  have hCu : ∀ᶠ n in atTop, ∫ w in U', (u n).complexDensity w ≤ C :=
    hσ.tendsto_atTop.eventually hC
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hnear
  have hball (ψ : ℕ → ℕ) (hψ : Tendsto ψ atTop atTop) :
      ∀ᶠ n in atTop, ∫ w in ball z r, (u (ψ n)).complexDensity w ≤ C :=
    (hψ.eventually hCu).mono fun n hn ↦
      (setIntegral_mono_set (u (ψ n)).integrable_complexDensity.integrableOn
        (Eventually.of_forall (u (ψ n)).complexDensity_nonneg)
        (Eventually.of_forall hrU)).trans hn
  obtain ⟨τ, hτ, hp | hl | ht⟩ := exists_strip_rescaling_trichotomy hcS hε hε₀
  · obtain ⟨s, hsn, harea, -⟩ :=
      exists_sphere_of_native_infinite_boundary_distances_local_mass_confined
        hω he he' hK (fun n ↦ u (τ n)) hH (fun n ↦ huK (τ n)) (hc.comp hτ.tendsto_atTop) hp.1 hp.2
        (fun n ↦ hε (τ n)) (hε₀.comp hτ.tendsto_atTop) (hR.comp hτ.tendsto_atTop)
        (hτ.tendsto_atTop.eventually hscale) hU' hnear (hτ.tendsto_atTop.eventually hCu)
    exact Or.inl ⟨s, hsn, harea⟩
  · obtain ⟨b, hb, hl, -⟩ := hl
    have hi := im_eq_zero_of_finite_lower_distance (hc.comp hτ.tendsto_atTop)
      (fun n ↦ hε (τ n)) (hε₀.comp hτ.tendsto_atTop) hl
    obtain ⟨d, hdn, -, -, ρ, hρ, hradius, hmass, -⟩ :=
      exists_disc_of_native_finite_boundary_distance_confined (J₀ := P.complexStructure.freezeSmooth 0)
        hω he he' hj₀ hC₀ false rfl rfl hK
        (fun n ↦ u (τ n)) hH (fun n ↦ huK (τ n)) (fun n ↦ hcS (τ n)) (fun n ↦ hε (τ n))
        (hε₀.comp hτ.tendsto_atTop) (hR.comp hτ.tendsto_atTop) hb hl
        (hτ.tendsto_atTop.eventually hscale) (fun n ↦ hB (σ (τ n)))
    have harea := boundary_area_le_eventual_ball_mass (fun n ↦ u (τ (ρ n))) false
      ((hc.comp hτ.tendsto_atTop).comp hρ.tendsto_atTop) hi hradius hr
      (hball (fun n ↦ τ (ρ n)) (hτ.tendsto_atTop.comp hρ.tendsto_atTop)) hmass
    exact Or.inr (Or.inl ⟨hi, d, hdn, harea⟩)
  · obtain ⟨b, hb, ht, -⟩ := ht
    have hi := im_eq_one_of_finite_upper_distance (hc.comp hτ.tendsto_atTop)
      (fun n ↦ hε (τ n)) (hε₀.comp hτ.tendsto_atTop) ht
    obtain ⟨d, hdn, -, -, ρ, hρ, hradius, hmass, -⟩ :=
      exists_disc_of_native_finite_boundary_distance_confined (J₀ := P.complexStructure.freezeSmooth 1)
        hω he he' hj₁ hC₁ true rfl rfl hK
        (fun n ↦ u (τ n)) hH (fun n ↦ huK (τ n)) (fun n ↦ hcS (τ n)) (fun n ↦ hε (τ n))
        (hε₀.comp hτ.tendsto_atTop) (hR.comp hτ.tendsto_atTop) hb ht
        (hτ.tendsto_atTop.eventually hscale) (fun n ↦ hB (σ (τ n)))
    have harea := boundary_area_le_eventual_ball_mass (fun n ↦ u (τ (ρ n))) true
      ((hc.comp hτ.tendsto_atTop).comp hρ.tendsto_atTop) hi hradius hr
      (hball (fun n ↦ τ (ρ n)) (hτ.tendsto_atTop.comp hρ.tendsto_atTop)) hmass
    exact Or.inr (Or.inr ⟨hi, d, hdn, harea⟩)

end JainFirst.Unconditional.CrossBlock.Confined
