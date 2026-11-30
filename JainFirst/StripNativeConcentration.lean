module

public import JainFirst.StripBubbleLocalSphere
public import JainFirst.CompactnessG3dSubsequence
import all JainFirst.StripBubble4Rescaling
import all JainFirst.StripBubbleEnergy
import all JainFirst.StripBubbleAccounting
import all JainFirst.StripCompactnessConcentration
import all JainFirst.Floer.Cards.UniformDiscEnergyGap

/-!
# Native concentration for a homogeneous strip with time-dependent structure

Hofer normalization gives either a sphere or a disc. Each branch consumes its
area in any fixed ball around the original blow-up point. A compact strip-time
interval and the two compact boundary branes supply a common positive cost.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : Floer.StripData form} {L₀ L₁ : Set M}
  {input output : Floer.HamiltonianChord D L₀ L₁}

private theorem complexDensity_zero_off_strip (u : Floer.Strip D input output)
    {z : ℂ} (hz : z ∉ complexStrip) : u.complexDensity z = 0 := by
  apply indicator_of_notMem
  exact fun h ↦ hz (Ioo_subset_Icc_self h)

/-- The complex native density vanishes off the closed strip. Adding a complement
of the strip to an accounting window does not change its mass. -/
theorem native_mass_inter_strip (u : Floer.Strip D input output)
    {U : Set ℂ} (hU : MeasurableSet U) :
    (∫ z in U, u.complexDensity z) = ∫ z in U ∩ complexStrip, u.complexDensity z :=
  setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU inter_subset_left fun _ hz ↦
    complexDensity_zero_off_strip u fun hs ↦ hz.2 ⟨hz.1, hs⟩

private theorem eventually_boundaryFootprint_subset_ball (upper : Bool)
    {c : ℕ → ℂ} {ε : ℕ → ℝ} {z₀ : ℂ}
    (hc : Tendsto c atTop (𝓝 z₀)) (hz₀ : z₀.im = if upper then 1 else 0)
    (hε : Tendsto (fun m ↦ |ε m| * ((m : ℝ) + 1)) atTop (𝓝 0))
    {r : ℝ} (hr : 0 < r) : ∀ᶠ m in atTop,
      boundaryAffine upper (c m).re (ε m) ''
        (boundaryHalfPlane ∩ closedBall 0 ((m : ℝ) + 1)) ⊆ ball z₀ r := by
  let a (z : ℂ) : ℂ := if upper then (z.re : ℂ) + Complex.I else (z.re : ℂ)
  have ha : Continuous a := by
    cases upper
    · exact continuous_ofReal.comp continuous_re
    · exact (continuous_ofReal.comp continuous_re).add continuous_const
  have hza : a z₀ = z₀ := by
    cases upper <;> apply Complex.ext <;> simp_all [a]
  have hca : Tendsto (fun n ↦ a (c n)) atTop (𝓝 z₀) :=
    hza ▸ (ha.tendsto _).comp hc
  have hsmall : Tendsto (fun m ↦ |ε m| * ((m : ℝ) + 1) + dist (a (c m)) z₀)
      atTop (𝓝 0) := by
    simpa only [add_zero] using hε.add (tendsto_iff_dist_tendsto_zero.1 hca)
  filter_upwards [hsmall.eventually (gt_mem_nhds hr)] with m hm w hw
  obtain ⟨z, hz, rfl⟩ := hw
  apply mem_ball.2
  have hnorm : dist (boundaryAffine upper (c m).re (ε m) z) (a (c m)) =
      |ε m| * ‖z‖ := by
    rw [dist_eq_norm]
    have heq : boundaryAffine upper (c m).re (ε m) z - a (c m) =
        (if upper then -(ε m : ℂ) else (ε m : ℂ)) * z := by
      cases upper <;> simp only [boundaryAffine, a, Bool.false_eq_true, ite_false, ite_true] <;> ring
    rw [heq, norm_mul]
    cases upper <;> simp
  calc
    dist (boundaryAffine upper (c m).re (ε m) z) z₀ ≤
        dist (boundaryAffine upper (c m).re (ε m) z) (a (c m)) + dist (a (c m)) z₀ :=
      dist_triangle _ _ _
    _ ≤ |ε m| * ((m : ℝ) + 1) + dist (a (c m)) z₀ := by
      rw [hnorm]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (mem_closedBall_zero_iff.1 hz.2) (abs_nonneg _)) le_rfl
    _ < r := hm

private theorem boundary_area_le_eventual_ball_mass (u : ℕ → Floer.Strip D input output)
    (upper : Bool) {c : ℕ → ℂ} {ε : ℕ → ℝ} {z₀ : ℂ}
    (hc : Tendsto c atTop (𝓝 z₀)) (hz₀ : z₀.im = if upper then 1 else 0)
    (hε : Tendsto (fun m ↦ |ε m| * ((m : ℝ) + 1)) atTop (𝓝 0))
    {r A B : ℝ} (hr : 0 < r)
    (hA : ∀ᶠ n in atTop, ∫ z in ball z₀ r, (u n).complexDensity z ≤ A)
    (hMass : Tendsto (fun m ↦ ∫ z in boundaryAffine upper (c m).re (ε m) ''
        (boundaryHalfPlane ∩ closedBall 0 ((m : ℝ) + 1)), (u m).complexDensity z)
      atTop (𝓝 B)) : B ≤ A := by
  apply le_of_tendsto hMass
  filter_upwards [hA, eventually_boundaryFootprint_subset_ball upper hc hz₀ hε hr]
    with n hn hsub
  exact (setIntegral_mono_set (u n).integrable_complexDensity.integrableOn
    (Eventually.of_forall (u n).complexDensity_nonneg) (Eventually.of_forall hsub)).trans hn

variable [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
private theorem native_frozen_tame (t : ℝ) : form.Tames (D.complexStructure.freezeSmooth t) := by
  rw [SmoothTwoForm.tames_iff]
  intro x v hv
  change 0 < form.eval₂ x v ((D.complexStructure.freezeSmooth t).toEndomorphism x v)
  rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
    ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
  exact D.tame t x v hv

/-- A common positive cost in every original ball follows from native derivative
blow-up, including when the blow-up points approach either boundary. The given
compatible structure can vary throughout strip time. -/
theorem exists_native_concentration_cost
    (hω : form.IsSymplectic) {e : M → W}
    (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hH : ∀ t x, D.hamiltonian (t, x) = 0) :
    ∃ δ > 0, ∀ {input output : Floer.HamiltonianChord D L₀ L₁}
      (u : ℕ → Floer.Strip D input output) {A : ℝ}, (∀ n, (u n).energy ≤ A) →
      ∀ {z : ℕ → ℂ} {z₀ : ℂ}, (∀ n, z n ∈ complexStrip) → z₀ ∈ complexStrip →
      Tendsto z atTop (𝓝 z₀) →
      Tendsto (fun n ↦ ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip (z n)‖)
        atTop atTop →
      ∀ r > 0, ∀ᶠ n in atTop, δ ≤ ∫ w in ball z₀ r ∩ complexStrip, (u n).complexDensity w := by
  obtain ⟨s, hs, hSphere⟩ := exists_pos_frozen_sphere_energy_gap D
  obtain ⟨d₀, hd₀, hDisc₀⟩ := exists_pos_disc_area_gap (native_frozen_tame (D := D) 0) hj₀
  obtain ⟨d₁, hd₁, hDisc₁⟩ := exists_pos_disc_area_gap (native_frozen_tame (D := D) 1) hj₁
  let δ := min s (min d₀ d₁) / 2
  have hpos : 0 < min s (min d₀ d₁) := lt_min hs (lt_min hd₀ hd₁)
  have hlt : δ < min s (min d₀ d₁) := half_lt_self hpos
  have hδs : δ < s := hlt.trans_le (min_le_left _ _)
  have hδ₀ : δ < d₀ := hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₁ : δ < d₁ := hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ, half_pos hpos, ?_⟩
  intro input output u A hA z z₀ hz hz₀ hlim hblow r hr
  by_contra hcost
  have hfreq : ∃ᶠ n in atTop, (∫ w in ball z₀ r, (u n).complexDensity w) < δ := by
    simpa only [native_mass_inter_strip _ measurableSet_ball, not_le] using
      (not_eventually.1 hcost)
  obtain ⟨σ, hσ, hσsmall⟩ := extraction_of_frequently_atTop hfreq
  let v (n : ℕ) := u (σ n)
  have hf (n : ℕ) : ContDiffOn ℝ ∞ (e ∘ (v n).complexMap) complexStrip :=
    contMDiffOn_iff_contDiffOn.1 (he'.contMDiff.comp_contMDiffOn (v n).complexMap_smooth)
  obtain ⟨c, ε, R, hcS, hε, hc, hε₀, hR, -, hscale⟩ := exists_normalized_strip_scales
    (fun n ↦ ((hf n).continuousOn_fderivWithin uniqueDiffOn_complexStrip (by simp)).norm)
    (fun _ _ _ ↦ norm_nonneg _) (fun n ↦ hz (σ n)) hz₀
    (hlim.comp hσ.tendsto_atTop) (hblow.comp hσ.tendsto_atTop)
  obtain ⟨τ, hτ, hp | hl | ht⟩ := exists_strip_rescaling_trichotomy hcS hε hε₀
  · obtain ⟨b, hbn, harea, _⟩ := exists_sphere_of_native_infinite_boundary_distances_local_mass
      hω he he' (fun n ↦ v (τ n)) hH (hc.comp hτ.tendsto_atTop) hp.1 hp.2
      (fun n ↦ hε (τ n)) (hε₀.comp hτ.tendsto_atTop) (hR.comp hτ.tendsto_atTop)
      (hτ.tendsto_atTop.eventually hscale) measurableSet_ball (ball_mem_nhds _ hr)
      (Eventually.of_forall fun n ↦ (hσsmall (τ n)).le)
    exact hδs.not_ge ((hSphere z₀.im hz₀ b hbn).trans harea)
  · obtain ⟨b, hb, hl, -⟩ := hl
    have hi := im_eq_zero_of_finite_lower_distance (hc.comp hτ.tendsto_atTop)
      (fun n ↦ hε (τ n)) (hε₀.comp hτ.tendsto_atTop) hl
    obtain ⟨d, hdn, _, ρ, hρ, hradius, hmass, _⟩ :=
      exists_disc_of_native_finite_boundary_distance hω he he' hj₀ false hL₀ rfl
        (fun n ↦ v (τ n)) hH (fun n ↦ hcS (τ n)) (fun n ↦ hε (τ n))
        (hε₀.comp hτ.tendsto_atTop) (hR.comp hτ.tendsto_atTop) hb hl
        (hτ.tendsto_atTop.eventually hscale) (fun n ↦ hA (σ (τ n)))
    have harea := boundary_area_le_eventual_ball_mass (fun n ↦ v (τ (ρ n))) false
      ((hc.comp hτ.tendsto_atTop).comp hρ.tendsto_atTop) hi hradius hr
      (Eventually.of_forall fun n ↦ (hσsmall (τ (ρ n))).le) hmass
    exact hδ₀.not_ge ((Floer.HolomorphicDisc.le_area_of_gap hDisc₀ d hdn).trans harea)
  · obtain ⟨b, hb, ht, -⟩ := ht
    have hi := im_eq_one_of_finite_upper_distance (hc.comp hτ.tendsto_atTop)
      (fun n ↦ hε (τ n)) (hε₀.comp hτ.tendsto_atTop) ht
    obtain ⟨d, hdn, _, ρ, hρ, hradius, hmass, _⟩ :=
      exists_disc_of_native_finite_boundary_distance hω he he' hj₁ true hL₁ rfl
        (fun n ↦ v (τ n)) hH (fun n ↦ hcS (τ n)) (fun n ↦ hε (τ n))
        (hε₀.comp hτ.tendsto_atTop) (hR.comp hτ.tendsto_atTop) hb ht
        (hτ.tendsto_atTop.eventually hscale) (fun n ↦ hA (σ (τ n)))
    have harea := boundary_area_le_eventual_ball_mass (fun n ↦ v (τ (ρ n))) true
      ((hc.comp hτ.tendsto_atTop).comp hρ.tendsto_atTop) hi hradius hr
      (Eventually.of_forall fun n ↦ (hσsmall (τ (ρ n))).le) hmass
    exact hδ₁.not_ge ((Floer.HolomorphicDisc.le_area_of_gap hDisc₁ d hdn).trans harea)

end JainFirst.StripCompactness
