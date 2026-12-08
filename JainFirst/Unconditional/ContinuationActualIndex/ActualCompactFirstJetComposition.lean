module
public import JainFirst.Unconditional.ContinuationActualIndex.ActualCompactEndTailRate
public import JainFirst.Floer.StripDomain
public import Mathlib.Analysis.Calculus.TangentCone.Prod
import all JainFirst.Analysis.CompactRangeSuperposition

/-! Preserve the actual relative first jet under a smooth readout,
including the transverse derivative of a nonconstant frozen end. -/

@[expose] public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.Unconditional.ContinuationActualIndex

open Floer JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1650000

variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1

/-- Composition with the genuine smooth ambient readout preserves
the exponential discrepancy of both actual first jets. The frozen
profile may have a nonzero time derivative on its closed width. -/
theorem map_closedStrip_tail_relativeFirstJet_of_actualCompactEnd
    (g : X → Y) (hg : ContDiff ℝ ∞ g)
    {K : Set X} (hK : IsCompact K)
    (u : Point → X) (a : ℝ → X) (hu : DifferentiableOn ℝ u closedStrip)
    (hv : DifferentiableOn ℝ (a ∘ Prod.snd) closedStrip) (haK : MapsTo a Width K)
    {M : ℝ} (hM : 0 ≤ M)
    (hDv : ∀ z ∈ closedStrip, ‖fderivWithin ℝ (a ∘ Prod.snd) closedStrip z‖ ≤ M)
    {l : Filter ℝ} {ρ : ℝ → ℝ} (hρ : Tendsto ρ l (𝓝 0))
    {B : ℝ} (hB : 0 ≤ B)
    (hRate : ∀ᶠ s in l, ∀ t ∈ Width,
      ‖u (s,t) - a t‖ + ‖fderivWithin ℝ u closedStrip (s,t) -
        fderivWithin ℝ (a ∘ Prod.snd) closedStrip (s,t)‖ ≤ B*ρ s) :
    ∃ B' ≥ (0 : ℝ), ∀ᶠ s in l, ∀ t ∈ Width,
      ‖g (u (s,t)) - g (a t)‖ + ‖fderivWithin ℝ (g ∘ u) closedStrip (s,t) -
        fderivWithin ℝ (g ∘ a ∘ Prod.snd) closedStrip (s,t)‖ ≤ B'*ρ s := by
  let D := fderiv ℝ g
  let v : Point → X := a ∘ Prod.snd
  have hD : ContDiff ℝ ∞ D := (contDiff_infty_iff_fderiv.1 hg).2
  have hUnique : UniqueDiffOn ℝ closedStrip := by
    have he : closedStrip = (univ : Set ℝ) ×ˢ Width := Set.ext fun z ↦ by simp
    rw [he]
    exact UniqueDiffOn.prod (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set ℝ)) uniqueDiffOn_Icc_zero_one
  obtain ⟨r,hr,C,hC,_,hNear,_⟩ := exists_fderiv_bound_near_compact hK isOpen_univ
    (subset_univ _) hg.contDiffOn
  have hValRel : ∀ᶠ s in l, ∀ t ∈ Width, ‖u (s,t) - a t‖ ≤ B*ρ s :=
    hRate.mono fun _ hs t ht ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hs t ht)
  obtain ⟨A₀,hA₀,hVal⟩ := map_closedWidth_tail_rate_of_actualCompactEnd g hK isOpen_univ
    (subset_univ _) hg.contDiffOn u a haK hρ hB hValRel
  obtain ⟨A₁,hA₁,hDiff⟩ := map_closedWidth_tail_rate_of_actualCompactEnd D hK isOpen_univ
    (subset_univ _) hD.contDiffOn u a haK hρ hB hValRel
  have hE : Tendsto (fun s ↦ B * ρ s) l (𝓝 0) := by
    simpa only [mul_zero] using hρ.const_mul B
  refine ⟨A₀+(C*B+A₁*M),by positivity,?_⟩
  filter_upwards [hRate,hVal,hDiff,hE.eventually (Iio_mem_nhds hr)] with s hs hVs hDs hsmall t ht
  let z : Point := (s,t)
  let U := fderivWithin ℝ u closedStrip z
  let V := fderivWithin ℝ v closedStrip z
  have hz : z ∈ closedStrip := ht
  have huN : u z ∈ thickening r K := by
    apply mem_thickening_iff.2
    refine ⟨a t,haK ht,?_⟩
    rw [dist_eq_norm]
    exact ((le_add_of_nonneg_right (norm_nonneg _)).trans (hs t ht)).trans_lt hsmall
  have hf' : fderivWithin ℝ (g ∘ u) closedStrip z = (D (u z)).comp U :=
    (((hg.differentiable (by simp) (u z)).hasFDerivAt).comp_hasFDerivWithinAt z
      (hu z hz).hasFDerivWithinAt).fderivWithin (hUnique z hz)
  have ha' : fderivWithin ℝ (g ∘ v) closedStrip z = (D (v z)).comp V :=
    (((hg.differentiable (by simp) (v z)).hasFDerivAt).comp_hasFDerivWithinAt z
      (hv z hz).hasFDerivWithinAt).fderivWithin (hUnique z hz)
  have hsplit : (D (u z)).comp U - (D (v z)).comp V =
      (D (u z)).comp (U - V) + (D (u z) - D (v z)).comp V := by
    apply ContinuousLinearMap.ext
    intro w
    simp only [sub_apply,add_apply,
      ContinuousLinearMap.comp_apply,map_sub]
    abel
  have hUD : ‖U - V‖ ≤ B*ρ s := (le_add_of_nonneg_left (norm_nonneg _)).trans (hs t ht)
  have hg₀ : ‖(D (u z)).comp (U - V)‖ ≤ C*(B*ρ s) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_right (hNear _ huN) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hUD hC.le))
  have hg₁ : ‖(D (u z) - D (v z)).comp V‖ ≤ (A₁*ρ s)*M :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hDs t ht) (hDv z hz) (norm_nonneg _) ((norm_nonneg _).trans (hDs t ht)))
  change ‖g (u z)-g (v z)‖ + ‖fderivWithin ℝ (g ∘ u) closedStrip z -
        fderivWithin ℝ (g ∘ v) closedStrip z‖ ≤ _
  rw [hf',ha',hsplit]
  exact (add_le_add (hVs t ht) ((norm_add_le _ _).trans (add_le_add hg₀ hg₁))).trans_eq (by ring)

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.map_closedStrip_tail_relativeFirstJet_of_actualCompactEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms map_closedStrip_tail_relativeFirstJet_of_actualCompactEnd

end JainFirst.Unconditional.ContinuationActualIndex
