module

public import JainFirst.Unconditional.DiscCollarPreglueCloseness.PreglueCore

/-! The exact native preglue tends to the whole original chord uniformly
outside a large multiple of the physical scale, independently of the scale.
This includes the cutoff transition, both exterior strip ends, and the neck. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscCollarPreglueCloseness

open Floer Floer.V4 NativeDiscFacePreglue

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

theorem nativeCutoffCoordinate_near_mark (upper : Bool) (s : ℝ) {ε : ℝ}
    (hε : 0 < ε) {p : ℝ × ℝ} (hp : p ∈ closedStrip)
    (hz : 0 < ‖sideCoordinate upper s p‖) :
    dist (discCoordinate upper s ε p) 1 ≤ 2 * ε / ‖sideCoordinate upper s p‖ := by
  let z := sideCoordinate upper s p
  let t := ε * insertionCutoff z
  have ht₀ : 0 ≤ t := mul_nonneg hε.le (insertionCutoff_nonneg z)
  have htε : t ≤ ε := mul_le_of_le_one_right hε.le (insertionCutoff_le_one z)
  have hz₀ : 0 ≤ z.im := sideCoordinate_mem_halfPlane upper s hp
  have hnorm : ‖z‖ ≤ ‖z + Complex.I * (t : ℂ)‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, mul_zero, zero_add]
    nlinarith only [mul_nonneg hz₀ ht₀, sq_nonneg t]
  have hden : z + Complex.I * (t : ℂ) ≠ 0 :=
    norm_pos_iff.1 (hz.trans_le hnorm)
  have hdiff : (z - Complex.I * (t : ℂ)) / (z + Complex.I * (t : ℂ)) - 1 =
      (-(2 : ℂ) * (Complex.I * (t : ℂ))) / (z + Complex.I * (t : ℂ)) := by
    field_simp [hden]
    ring
  change dist ((z - Complex.I * (t : ℂ)) / (z + Complex.I * (t : ℂ))) 1 ≤ 2 * ε / ‖z‖
  rw [dist_eq_norm, hdiff, norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_I,
    one_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht₀]
  exact (div_le_div_of_nonneg_right (by linarith only [htε]) (hz.trans_le hnorm).le).trans
    (div_le_div_of_nonneg_left (by positivity) hz hnorm)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {D : StripData form} {L₀ L₁ : Set M} {x : HamiltonianChord D L₀ L₁} {upper : Bool}

theorem nativePreglueCloseToChord_outside_scaledCore
    (hω : form.IsSymplectic) (d : AttachedDisc x upper) (s : ℝ) :
    ∀ η > (0 : ℝ), ∃ R > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ p ∈ closedStrip,
      ε * R ≤ ‖sideCoordinate upper s p‖ →
      dist (physicalMap d s ε p) (x.val (chordParameter p.2)) < η := by
  intro η hη
  let f (z : ℝ × M) := chordFlow D (sideTime upper) z.1 z.2
  have hf : Continuous f := (chordFlow_contMDiff D hω.isNondegenerate).continuous.comp
    ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  have hc : IsCompact (Icc (0 : ℝ) 1 ×ˢ (univ : Set M)) := isCompact_Icc.prod isCompact_univ
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hf.continuousOn) η hη
  have hm : ‖(d.mark : ℂ)‖ = 1 := by
    simpa only [discBoundary, mem_sphere_zero_iff_norm] using d.mark.property
  have hmDisk : (d.mark : ℂ) ∈ closedDisc := by
    rw [closedDisc,mem_closedBall_zero_iff,hm]
  have hcont := d.disc.smooth.continuousOn (d.mark : ℂ) hmDisk
  obtain ⟨r,hr,hnear⟩ := Metric.continuousWithinAt_iff.mp hcont δ hδ
  let R := 4 / r
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨R,hR,?_⟩
  intro ε hε p hp hpR
  let v := (d.mark : ℂ) * discCoordinate upper s ε p
  have hv : v ∈ closedDisc := by
    rw [closedDisc,mem_closedBall_zero_iff]
    change ‖(d.mark : ℂ) * discCoordinate upper s ε p‖ ≤ 1
    rw [norm_mul,hm,one_mul]
    exact discCoordinate_norm_le_one upper s hε hp
  have hden : 0 < ‖sideCoordinate upper s p‖ := (mul_pos hε hR).trans_le hpR
  have hvNear : dist v (d.mark : ℂ) < r := by
    have h₀ := nativeCutoffCoordinate_near_mark upper s hε hp hden
    have h₁ : 2 * ε / ‖sideCoordinate upper s p‖ ≤ 2 * ε / (ε * R) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hε hR) hpR
    have h₂ : 2 * ε / (ε * R) = r / 2 := by dsimp [R]; field_simp; ring
    change dist ((d.mark : ℂ) * discCoordinate upper s ε p) (d.mark : ℂ) < r
    have hsub : (d.mark : ℂ) * discCoordinate upper s ε p - (d.mark : ℂ) =
        (d.mark : ℂ) * (discCoordinate upper s ε p - 1) := by ring
    rw [dist_eq_norm, hsub, norm_mul, hm,one_mul]
    have hn : ‖discCoordinate upper s ε p - 1‖ ≤ r / 2 := by
      rw [dist_eq_norm] at h₀
      exact (h₀.trans h₁).trans (le_of_eq h₂)
    exact hn.trans_lt (half_lt_self hr)
  have hPoint : dist (d.disc v) (d.disc (d.mark : ℂ)) < δ := hnear hv hvNear
  have hflow := hu (x := (p.2, d.disc v)) (y := (p.2, d.disc (d.mark : ℂ)))
    ⟨hp,mem_univ _⟩ ⟨hp,mem_univ _⟩ (by
      rw [Prod.dist_eq, dist_self]
      exact max_lt hδ hPoint)
  change dist (physicalMap d s ε p) (chordFlow D (sideTime upper) p.2
    (d.disc (d.mark : ℂ))) < η at hflow
  rw [d.at_node] at hflow
  simpa only [projIcc_of_mem zero_le_one hp, chordFlow_from_side D hω.isNondegenerate x upper
    (⟨p.2, hp⟩ : ChordInterval)] using hflow

end JainFirst.Unconditional.DiscCollarPreglueCloseness

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.nativeCutoffCoordinate_near_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.nativeCutoffCoordinate_near_mark

/-- info: 'JainFirst.Unconditional.DiscCollarPreglueCloseness.nativePreglueCloseToChord_outside_scaledCore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscCollarPreglueCloseness.nativePreglueCloseToChord_outside_scaledCore
