module

public import JainFirst.Floer.StripParameterTopology
import Mathlib.Tactic.Linarith

/-!
# Uniform longitudinal translation from strip tails

The two generic proofs below are reproduced verbatim from the generic
translation-continuity subsection of
`JainFirst/Unconditional/StageGluing/Frames/NeckContinuity/FixedJets.lean`.
Their statements and proofs are preserved here under a separate namespace.
This isolates the strip-topology argument from the ordinary-stage nonlinear
assembly that surrounds it in the original module.
-/

@[expose] public noncomputable section

open Filter Function Metric Set
open scoped Topology

namespace JainFirst.Unconditional.ContinuationEquationContinuity.StripJetTranslation

open JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-! ## Generic translation continuity on the closed strip -/

/-- A function continuous on the closed strip and Cauchy along both ends, uniformly in the width
variable, is uniformly continuous under longitudinal translation. -/
theorem exists_translation_dist_le_of_tails {X : Type} [PseudoMetricSpace X] {g : ℝ × ℝ → X}
    (hg : ContinuousOn g Floer.closedStrip)
    (hTop : ∀ η > (0 : ℝ), ∃ M : ℝ, ∀ x : ℝ, M ≤ x → ∀ x' : ℝ, M ≤ x' →
      ∀ t ∈ Icc (0 : ℝ) 1, dist (g (x, t)) (g (x', t)) ≤ η)
    (hBot : ∀ η > (0 : ℝ), ∃ M : ℝ, ∀ x : ℝ, x ≤ M → ∀ x' : ℝ, x' ≤ M →
      ∀ t ∈ Icc (0 : ℝ) 1, dist (g (x, t)) (g (x', t)) ≤ η)
    {η : ℝ} (hη : 0 < η) :
    ∃ ρ > (0 : ℝ), ∀ r : ℝ, |r| ≤ ρ → ∀ z ∈ Floer.closedStrip,
      dist (g (z + (r, 0))) (g z) ≤ η := by
  obtain ⟨Mp, hMp⟩ := hTop η hη
  obtain ⟨Mm, hMm⟩ := hBot η hη
  have hK : IsCompact (Icc (Mm - 2) (Mp + 2) ×ˢ Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hKS : Icc (Mm - 2) (Mp + 2) ×ˢ Icc (0 : ℝ) 1 ⊆ Floer.closedStrip := fun _ hz ↦ hz.2
  obtain ⟨δ, hδ, hδK⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous (hg.mono hKS)) η hη
  refine ⟨min (δ / 2) 1, lt_min (half_pos hδ) one_pos, ?_⟩
  rintro r hr ⟨x, t⟩ ht
  have hr1 := abs_le.1 (hr.trans (min_le_right _ _))
  have hrδ : |r| < δ := hr.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))
  have ht' : t ∈ Icc (0 : ℝ) 1 := ht
  have hz : ((x, t) + (r, 0) : ℝ × ℝ) = (x + r, t) := by simp
  rw [hz]
  by_cases hp : Mp + 1 ≤ x
  · exact hMp (x + r) (by linarith [hr1.1]) x (by linarith) t ht'
  by_cases hm : x ≤ Mm - 1
  · exact hMm (x + r) (by linarith [hr1.2]) x (by linarith) t ht'
  replace hp := not_le.1 hp
  replace hm := not_le.1 hm
  refine (hδK (x + r, t) ⟨⟨by linarith [hr1.1], by linarith [hr1.2]⟩, ht'⟩ (x, t)
    ⟨⟨by linarith, by linarith⟩, ht'⟩ ?_).le
  rw [Prod.dist_eq, Real.dist_eq, dist_self, add_sub_cancel_left, max_eq_left (abs_nonneg r)]
  exact hrδ

/-- The pull-back to the strip of a map on the compactified square is Cauchy along both ends,
uniformly in the width variable. -/
theorem stripMap_tails {X : Type} [PseudoMetricSpace X]
    (f : C(ChordInterval × ChordInterval, X)) :
    (∀ η > (0 : ℝ), ∃ M : ℝ, ∀ x : ℝ, M ≤ x → ∀ x' : ℝ, M ≤ x' →
      ∀ t ∈ Icc (0 : ℝ) 1, dist (stripMap f (x, t)) (stripMap f (x', t)) ≤ η) ∧
    (∀ η > (0 : ℝ), ∃ M : ℝ, ∀ x : ℝ, x ≤ M → ∀ x' : ℝ, x' ≤ M →
      ∀ t ∈ Icc (0 : ℝ) 1, dist (stripMap f (x, t)) (stripMap f (x', t)) ≤ η) := by
  have hpair : ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x x' t : ℝ,
      dist (stripParameter x) (stripParameter x') < δ →
        dist (stripMap f (x, t)) (stripMap f (x', t)) ≤ η := by
    intro η hη
    obtain ⟨δ, hδ, hf⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous f.continuous) η hη
    refine ⟨δ, hδ, fun x x' t h ↦ ?_⟩
    refine (hf (a := (stripParameter x, chordParameter t))
      (b := (stripParameter x', chordParameter t)) ?_).le
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact h
  constructor
  · intro η hη
    obtain ⟨δ, hδ, hp⟩ := hpair η hη
    obtain ⟨M, hM⟩ := eventually_atTop.1
      ((Metric.tendsto_nhds.1 stripParameter_tendsto_atTop) (δ / 2) (half_pos hδ))
    refine ⟨M, fun x hx x' hx' t _ ↦ hp x x' t ?_⟩
    calc dist (stripParameter x) (stripParameter x')
        ≤ dist (stripParameter x) chordFinish + dist (stripParameter x') chordFinish :=
          dist_triangle_right _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add (hM x hx) (hM x' hx')
      _ = δ := add_halves δ
  · intro η hη
    obtain ⟨δ, hδ, hp⟩ := hpair η hη
    obtain ⟨M, hM⟩ := eventually_atBot.1
      ((Metric.tendsto_nhds.1 stripParameter_tendsto_atBot) (δ / 2) (half_pos hδ))
    refine ⟨M, fun x hx x' hx' t _ ↦ hp x x' t ?_⟩
    calc dist (stripParameter x) (stripParameter x')
        ≤ dist (stripParameter x) chordStart + dist (stripParameter x') chordStart :=
          dist_triangle_right _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add (hM x hx) (hM x' hx')
      _ = δ := add_halves δ

end JainFirst.Unconditional.ContinuationEquationContinuity.StripJetTranslation
