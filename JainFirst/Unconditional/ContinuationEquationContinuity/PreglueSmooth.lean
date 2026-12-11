module

public import JainFirst.Unconditional.ContinuationEquationContinuity.PreglueJointSmooth
public import JainFirst.Unconditional.ContinuationBreakingPreglue.Main
import all JainFirst.Floer.StripDomain

/-!
# Joint smoothness of the actual continuation preglues

The same physical formula is jointly smooth in the original neck length and
the physical strip point, up to both boundary lines. The buffered neck proof
covers both moving seams. No additional differentiability assumption on a
chosen family is introduced.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingPreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {P : StripData form}
  {L₀ L₁ : Set M} {lower upper : ChordInterval → Set M}

section Negative

variable {input : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
  (C : ChordFlowCoordinates P L₀ L₁ x.val V)
  (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y)
  {N : ℝ} (B : NegativeBreakingPreglueAt C w u N)

include B

/-- Joint smoothness on the entire original negative neck ray and closed
physical strip, for the literal negative preglue formula. -/
theorem contMDiffOn_negativeFormula_joint :
    ContMDiffOn 𝓘(ℝ, ℝ × Point) I ∞
      (fun p : ℝ × Point ↦ C.negativeFormula w.map u.map p.1 p.2)
      (Ici N ×ˢ Floer.closedStrip) := by
  let r : ℝ × Point → ℝ := fun p ↦ p.1 / 2
  let z : ℝ × Point → Point := fun p ↦ p.2 + (r p, 0)
  have hr : ContDiff ℝ ∞ r := contDiff_fst.div_const 2
  have hz : ContDiff ℝ ∞ z := contDiff_snd.add (hr.prodMk contDiff_const)
  have hu : ContMDiffOn 𝓘(ℝ, ℝ × Point) I ∞
      (fun p ↦ C.straight u.map (z p + (r p, 0))) (Ici N ×ˢ Floer.closedStrip) :=
    (C.straight_smooth u.map u.smooth).comp
      (hz.add (hr.prodMk contDiff_const)).contMDiff.contMDiffOn
      (fun p hp ↦ ⟨mem_univ _, by
        simpa only [Floer.closedStrip, Set.mem_ofPred_eq, z, Prod.snd_add, add_zero] using hp.2⟩)
  have hw : ContMDiffOn 𝓘(ℝ, ℝ × Point) I ∞
      (fun p ↦ C.straight w.map (z p - (r p, 0))) (Ici N ×ˢ Floer.closedStrip) :=
    (C.straight_smooth w.map w.smooth).comp
      (hz.sub (hr.prodMk contDiff_const)).contMDiff.contMDiffOn
      (fun p hp ↦ ⟨mem_univ _, by simpa only [Floer.closedStrip, Set.mem_ofPred_eq, z, Prod.snd_add, Prod.snd_sub,
        add_zero, sub_zero] using hp.2⟩)
  have hneck : ∀ p : ℝ × Point, p ∈ Ici N ×ˢ Floer.closedStrip → |(z p).1| ≤ 2 →
      C.straight u.map (z p + (r p, 0)) ∈ C.chart.source ∧
      C.straight w.map (z p - (r p, 0)) ∈ C.chart.source ∧
      TauCeti.Floer.preglue (fun _ ↦ 0) (C.chart ∘ C.straight u.map)
        (C.chart ∘ C.straight w.map) (r p) (z p) ∈ C.chart.target := by
    intro p hp hpz
    have h := (B.at_length p.1 hp.1).neck_chart p.2 hp.2
      (by simpa only [z, r, Prod.fst_add] using hpz)
    have hl : z p + (r p, 0) = p.2 + (p.1, 0) := by
      apply Prod.ext
      · dsimp [z,r]
        ring
      · simp [z,r]
    have hr' : z p - (r p, 0) = p.2 := add_sub_cancel_right _ _
    rw [hl,hr']
    exact h
  have hs := contMDiffOn_chartPreglue_varying C.chart (C.straight u.map)
    (C.straight w.map) r z hz.fst.contDiffOn hu hw hneck
  exact C.flow_smooth.comp_contMDiffOn
    ((contDiff_snd.comp contDiff_snd).contMDiff.contMDiffOn.prodMk hs)

/-- This joint smoothness is for the original retained negative preglue
itself, including both physical boundary traces and both moving seams. -/
theorem contMDiffOn_negativeBreakingPreglue_joint :
    ContMDiffOn 𝓘(ℝ, ℝ × Point) I ∞
      (fun p : ℝ × Point ↦ stripMap (negativeBreakingPreglue C w u p.1) p.2)
      (Ici N ×ˢ Floer.closedStrip) :=
  (contMDiffOn_negativeFormula_joint C w u B).congr
    (fun p hp ↦ (B.at_length p.1 hp.1).formula p.2 hp.2)

end Negative

section Positive

variable {output : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
  (C : ChordFlowCoordinates P L₀ L₁ x.val V)
  (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x)
  {N : ℝ} (B : PositiveBreakingPreglueAt C w u N)

include B

/-- Joint smoothness on the entire original positive neck ray and closed
physical strip, for the literal positive preglue formula. -/
theorem contMDiffOn_positiveFormula_joint :
    ContMDiffOn 𝓘(ℝ, ℝ × Point) I ∞
      (fun p : ℝ × Point ↦ C.positiveFormula w.map u.map p.1 p.2)
      (Ici N ×ˢ Floer.closedStrip) := by
  let r : ℝ × Point → ℝ := fun p ↦ p.1 / 2
  let z : ℝ × Point → Point := fun p ↦ p.2 - (r p, 0)
  have hr : ContDiff ℝ ∞ r := contDiff_fst.div_const 2
  have hz : ContDiff ℝ ∞ z := contDiff_snd.sub (hr.prodMk contDiff_const)
  have hw : ContMDiffOn 𝓘(ℝ, ℝ × Point) I ∞
      (fun p ↦ C.straight w.map (z p + (r p, 0))) (Ici N ×ˢ Floer.closedStrip) :=
    (C.straight_smooth w.map w.smooth).comp
      (hz.add (hr.prodMk contDiff_const)).contMDiff.contMDiffOn
      (fun p hp ↦ ⟨mem_univ _, by simpa only [Floer.closedStrip, Set.mem_ofPred_eq, z, Prod.snd_add, Prod.snd_sub,
        add_zero, sub_zero] using hp.2⟩)
  have hu : ContMDiffOn 𝓘(ℝ, ℝ × Point) I ∞
      (fun p ↦ C.straight u.map (z p - (r p, 0))) (Ici N ×ˢ Floer.closedStrip) :=
    (C.straight_smooth u.map u.smooth).comp
      (hz.sub (hr.prodMk contDiff_const)).contMDiff.contMDiffOn
      (fun p hp ↦ ⟨mem_univ _, by
        simpa only [Floer.closedStrip, Set.mem_ofPred_eq, z, Prod.snd_sub, sub_zero] using hp.2⟩)
  have hneck : ∀ p : ℝ × Point, p ∈ Ici N ×ˢ Floer.closedStrip → |(z p).1| ≤ 2 →
      C.straight w.map (z p + (r p, 0)) ∈ C.chart.source ∧
      C.straight u.map (z p - (r p, 0)) ∈ C.chart.source ∧
      TauCeti.Floer.preglue (fun _ ↦ 0) (C.chart ∘ C.straight w.map)
        (C.chart ∘ C.straight u.map) (r p) (z p) ∈ C.chart.target := by
    intro p hp hpz
    have h := (B.at_length p.1 hp.1).neck_chart p.2 hp.2
      (by simpa only [z, r, Prod.fst_sub] using hpz)
    have hl : z p + (r p, 0) = p.2 := sub_add_cancel _ _
    have hr' : z p - (r p, 0) = p.2 - (p.1, 0) := by
      apply Prod.ext
      · dsimp [z,r]
        ring
      · simp [z,r]
    rw [hl,hr']
    exact h
  have hs := contMDiffOn_chartPreglue_varying C.chart (C.straight w.map)
    (C.straight u.map) r z hz.fst.contDiffOn hw hu hneck
  exact C.flow_smooth.comp_contMDiffOn
    ((contDiff_snd.comp contDiff_snd).contMDiff.contMDiffOn.prodMk hs)

/-- The literal original positive preglue is jointly smooth in neck length
and the physical point, including both physical boundary traces. -/
theorem contMDiffOn_positiveBreakingPreglue_joint :
    ContMDiffOn 𝓘(ℝ, ℝ × Point) I ∞
      (fun p : ℝ × Point ↦ stripMap (positiveBreakingPreglue C w u p.1) p.2)
      (Ici N ×ˢ Floer.closedStrip) :=
  (contMDiffOn_positiveFormula_joint C w u B).congr
    (fun p hp ↦ (B.at_length p.1 hp.1).formula p.2 hp.2)

end Positive

end JainFirst.Unconditional.ContinuationEquationContinuity
