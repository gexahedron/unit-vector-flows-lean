module

public import JainFirst.Unconditional.ContinuationFiniteEnergy.PreglueCore

/-! The exact negative and positive continuation breaking preglues have
square-integrable ambient longitudinal derivatives. The proof uses the
original two component maps and the recorded literal exterior equalities.
It applies equally to the compact and moving-boundary ambient targets. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationFiniteEnergy

open Floer ContinuationBreakingPreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Point" => (ℝ × ℝ)
local notation "ν" => ((volume : Measure Point).restrict Floer.openStrip)
local notation "ds" => ((1, 0) : Point)

variable {E H M V Amb : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  {form : SmoothTwoForm I M} {K : ContinuationData form}
  {P : StripData form} {L₀ L₁ : Set M}
  {lower upper : ChordInterval → Set M}

/-- At every retained admissible length, the literal negative preglue
inherits longitudinal L² from its same continuation and ordinary pieces.
The original coordinate, full ends and preglue map are unchanged. -/
theorem negative_preglue_longitudinal_memLp_two
    {input : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y)
    (i : M → Amb) (hi : ContMDiff I 𝓘(ℝ, Amb) ∞ i) {R : ℝ}
    (hPreglue : NegativeBreakingPreglueAtLength C w u R)
    (hW : MemLp (fun z ↦ fderiv ℝ (i ∘ stripMap w.map) z ds) 2 ν)
    (hU : MemLp (fun z ↦ fderiv ℝ (i ∘ stripMap u.map) z ds) 2 ν) :
    MemLp (fun z ↦ fderiv ℝ
      (i ∘ stripMap (negativeBreakingPreglue C w u R)) z ds) 2 ν := by
  apply longitudinal_memLp_two_of_two_tails
    (i ∘ stripMap (negativeBreakingPreglue C w u R))
    (fun z : Point ↦ i (stripMap u.map (z + (R, 0))))
    (i ∘ stripMap w.map)
    (hi.comp_contMDiffOn hPreglue.smooth).contDiffOn
    (longitudinal_memLp_two_translate (i ∘ stripMap u.map)
      (hi.comp_contMDiffOn u.smooth).contDiffOn hU R) hW
    (-(R / 2) - 1) (-(R / 2) + 1)
  · intro z hz hza
    exact congrArg i (hPreglue.beyond z hz hza)
  · intro z hz hzb
    exact congrArg i (hPreglue.central z hz hzb)

/-- The literal positive preglue uses the same continuation component on
the left and the original ordinary component shifted by `-R` on the right.
The finite splice contributes no integrability assumption. -/
theorem positive_preglue_longitudinal_memLp_two
    {output : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x)
    (i : M → Amb) (hi : ContMDiff I 𝓘(ℝ, Amb) ∞ i) {R : ℝ}
    (hPreglue : PositiveBreakingPreglueAtLength C w u R)
    (hW : MemLp (fun z ↦ fderiv ℝ (i ∘ stripMap w.map) z ds) 2 ν)
    (hU : MemLp (fun z ↦ fderiv ℝ (i ∘ stripMap u.map) z ds) 2 ν) :
    MemLp (fun z ↦ fderiv ℝ
      (i ∘ stripMap (positiveBreakingPreglue C w u R)) z ds) 2 ν := by
  apply longitudinal_memLp_two_of_two_tails
    (i ∘ stripMap (positiveBreakingPreglue C w u R))
    (i ∘ stripMap w.map)
    (fun z : Point ↦ i (stripMap u.map (z + (-R, 0))))
    (hi.comp_contMDiffOn hPreglue.smooth).contDiffOn hW
    (longitudinal_memLp_two_translate (i ∘ stripMap u.map)
      (hi.comp_contMDiffOn u.smooth).contDiffOn hU (-R))
    (R / 2 - 1) (R / 2 + 1)
  · intro z hz hza
    exact congrArg i (hPreglue.central z hz hza)
  · intro z hz hzb
    simpa only [sub_eq_add_neg, Prod.neg_mk, neg_zero] using
      congrArg i (hPreglue.beyond z hz hzb)

end JainFirst.Unconditional.ContinuationFiniteEnergy
