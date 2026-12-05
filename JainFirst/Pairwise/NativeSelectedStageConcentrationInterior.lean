module

public import JainFirst.Pairwise.NativeSelectedStageConcentration
import all JainFirst.StripBubbleLocalSphere
import all JainFirst.StripBubble3NativePlane
import all JainFirst.StripCompactnessRescaling

/-!
# Sharp physical concentration costs on graph stages

An interior concentration produces an actual sphere whose area is paid
by the original density in any prescribed neighborhood of that point.
The argument constructs its Hofer scales and limiting sphere. It does not
require a global energy bound when an eventual local mass bound is given.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeStageConcentration

open Floer Floer.V4 StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "form" => sphereProductForm Dt
local notation "hω" => sphereProductForm_isSymplectic Dt
local notation "incl" => sphereProductInclusion Dt

variable {s : Finset E} {datum : StripData (sphereProductForm (Dart E))}
  {input output : HamiltonianChord datum G.vertexConstraint (edgeStage s)}

omit [Fintype V] [DecidableEq E] in
/-- Every measurable neighborhood of an interior concentration point pays
for a genuine nonconstant sphere for the original frozen structure. The
normalizing scales, the plane, and its compactification are constructed. -/
theorem exists_sphere_of_interior_concentration_local_mass
    (u : ℕ → Strip datum input output) {z : ℂ} (hz : z.im ∈ Ioo (0 : ℝ) 1)
    (hm : Concentrates u z) {U : Set ℂ}
    (hU : MeasurableSet U) (hnear : U ∈ 𝓝 z) {C : ℝ}
    (hC : ∀ᶠ n in atTop, ∫ w in U, (u n).complexDensity w ≤ C) :
    ∃ s : HolomorphicSphere (datum.complexStructure.freezeSmooth z.im),
      (∃ x y, s.val x ≠ s.val y) ∧ s.area form ≤ C := by
  let u₀ (n : ℕ) := chordFlowStraightenedStrip hω (u n)
  obtain ⟨χ, hχ, hm⟩ := hm
  have hm₀ : ∀ r > 0, ∀ᶠ n in atTop,
      χ ≤ ∫ w in ball z r ∩ complexStrip, (u₀ n).complexDensity w := by
    simpa only [u₀, chordFlowStraightenedStrip_complexDensity] using hm
  obtain ⟨σ, x, hσ, hx, hxlim, hxblow⟩ :=
    exists_native_blowup_centers_of_concentrated_mass
      (sphereProductInclusion_isometry Dt).isEmbedding (sphereProductInclusion_isImmersion Dt)
      (fun _ _ ↦ rfl) u₀ hχ hm₀
  let v (n : ℕ) := u₀ (σ n)
  have hf (n : ℕ) : ContDiffOn ℝ ∞ (incl ∘ (v n).complexMap) complexStrip :=
    contMDiffOn_iff_contDiffOn.1
      ((sphereProductInclusion_isImmersion Dt).contMDiff.comp_contMDiffOn (v n).complexMap_smooth)
  obtain ⟨c, ε, R, _, hε, hc, hε₀, hR, _, hscale⟩ :=
    exists_normalized_strip_scales
      (fun n ↦ ((hf n).continuousOn_fderivWithin uniqueDiffOn_complexStrip (by simp)).norm)
      (fun _ _ _ ↦ norm_nonneg _) hx (Ioo_subset_Icc_self hz) hxlim hxblow
  have hInv : Tendsto (fun n ↦ (ε n)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.2 ⟨hε₀, Eventually.of_forall hε⟩)
  have hb : Tendsto (fun n ↦ (c n).im / ε n) atTop atTop := by
    simpa only [div_eq_mul_inv, Function.comp_apply] using
      ((continuous_im.tendsto z).comp hc).pos_mul_atTop hz.1 hInv
  have ht : Tendsto (fun n ↦ (1 - (c n).im) / ε n) atTop atTop := by
    simpa only [div_eq_mul_inv, Function.comp_apply] using
      (tendsto_const_nhds.sub ((continuous_im.tendsto z).comp hc)).pos_mul_atTop
        (sub_pos.2 hz.2) hInv
  have hC₀ : ∀ᶠ n in atTop, ∫ w in U, (v n).complexDensity w ≤ C := by
    simpa only [v, u₀, chordFlowStraightenedStrip_complexDensity] using
      hσ.tendsto_atTop.eventually hC
  obtain ⟨s₀, hnc, harea, _⟩ :=
    exists_sphere_of_native_infinite_boundary_distances_local_mass hω
      (sphereProductInclusion_isometry Dt).isEmbedding (sphereProductInclusion_isImmersion Dt)
      v (fun _ _ ↦ rfl) hc hb ht hε hε₀ hR hscale hU hnear hC₀
  exact ⟨chordFlowBubbleSphere datum hω z.im s₀,
    (chordFlowBubbleSphere_nonconstant_iff datum hω z.im s₀).2 hnc,
    (chordFlowBubbleSphere_area datum hω z.im s₀).trans_le harea⟩

omit [Fintype V] [DecidableEq E] in
/-- Every fixed neighborhood of an interior concentration eventually
contains more than any prescribed number strictly below the sphere cost. -/
theorem interior_concentration_eventually_local_mass
    (u : ℕ → Strip datum input output) {z : ℂ} (hz : z.im ∈ Ioo (0 : ℝ) 1)
    (hm : Concentrates u z) {r C : ℝ} (hr : 0 < r)
    (hC : C < 4 * Real.pi) :
    ∀ᶠ n in atTop, C < ∫ w in ball z r ∩ complexStrip, (u n).complexDensity w := by
  by_contra hb
  obtain ⟨σ, hσ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hb)
  have hbound : ∀ᶠ n in atTop, ∫ w in ball z r, ((u ∘ σ) n).complexDensity w ≤ C := by
    refine Eventually.of_forall fun n ↦ ?_
    rw [native_mass_inter_strip _ measurableSet_ball]
    exact le_of_not_gt (hbad n)
  obtain ⟨s, hnc, harea⟩ := exists_sphere_of_interior_concentration_local_mass
    (u ∘ σ) hz (hm.subsequence hσ.tendsto_atTop) measurableSet_ball
      (ball_mem_nhds _ hr) hbound
  exact hC.not_ge
    ((graphStageSphere_four_pi_le_area_of_tame (datum.freezeSmooth_tames z.im) s hnc).trans harea)

/-- The actual local concentration cost distinguishes the boundary from
the interior; the lower and upper boundary labels have the same cost. -/
def cost (z : ℂ) : ℝ :=
  if z.im ∈ Ioo (0 : ℝ) 1 then 4 * Real.pi else 2 * Real.pi

theorem cost_pos (z : ℂ) : 0 < cost z := by
  unfold cost
  split <;> positivity

theorem two_pi_le_cost (z : ℂ) :
    2 * Real.pi ≤ cost z := by
  unfold cost
  split
  · linarith [Real.pi_pos]
  · rfl

include φ in
/-- Every genuine finite source concentration has the sharp local lower
cost, for the original density and every fixed ball about that point. -/
theorem concentration_eventually_local_mass
    (u : ℕ → Strip datum input output) {A : ℝ} (hA : ∀ n, (u n).energy ≤ A)
    {z : ℂ} (hz : z ∈ complexStrip) (hm : Concentrates u z)
    {r C : ℝ} (hr : 0 < r) (hC : C < cost z) :
    ∀ᶠ n in atTop, C < ∫ w in ball z r ∩ complexStrip, (u n).complexDensity w := by
  by_cases hi : z.im ∈ Ioo (0 : ℝ) 1
  · exact interior_concentration_eventually_local_mass u hi hm hr
      (by simpa only [cost, ite_eq_left hi] using hC)
  have hC' : C < 2 * Real.pi := by
    simpa only [cost, ite_eq_right hi] using hC
  have hEnds : z.im = 0 ∨ z.im = 1 := by
    have hcc : z.im ∈ Icc (0 : ℝ) 1 := hz
    simp only [mem_Ioo, not_and_or, not_lt] at hi
    rcases hi with hi | hi
    · exact Or.inl (le_antisymm hi hcc.1)
    · exact Or.inr (le_antisymm hcc.2 hi)
  rcases hEnds with h | h
  · exact boundary_concentration_eventually_local_mass φ u hA false h hm hr hC'
  · exact boundary_concentration_eventually_local_mass φ u hA true h hm hr hC'

end JainFirst.Pairwise.NativeStageConcentration
