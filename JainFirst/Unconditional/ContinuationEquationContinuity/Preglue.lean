module

public import JainFirst.Unconditional.ContinuationEquationContinuity.PreglueCompactification
public import JainFirst.Unconditional.ContinuationEquationContinuity.PreglueJoint
public import JainFirst.Unconditional.ContinuationBreakingPreglue.Main

/-!
# Neck continuity of the original continuation preglues

Both statements concern the literal published families, on their original
closed neck rays.  The two complete chord faces are included in the topology;
no replacement map, subsequence, stronger regularity or positive index is used.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationEquationContinuity

open JainFirst.Floer JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingPreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {P : StripData form}
  {L₀ L₁ : Set M} {lower upper : ChordInterval → Set M}

/-- Straightening preserves joint continuity on the entire physical plane. -/
theorem continuous_straight {γ : C(ChordInterval, M)}
    (C : ChordFlowCoordinates P L₀ L₁ γ V) (m : C(Square, M)) :
    Continuous (C.straight m) :=
  C.back_smooth.continuous.comp
    (continuous_snd.prodMk (m.continuous.comp
      ((Floer.continuous_stripParameter.comp continuous_fst).prodMk
        (continuous_projIcc.comp continuous_snd))))

section Negative

variable {input : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
  (C : ChordFlowCoordinates P L₀ L₁ x.val V)
  (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y)
  {N : ℝ} (B : NegativeBreakingPreglueAt C w u N)

include B

/-- Joint continuity of the physical negative preglue formula, including both
boundary lines and both seams of the moving splice window. -/
theorem continuousOn_negativeFormula :
    ContinuousOn (fun p : Ici N × Point ↦ C.negativeFormula w.map u.map p.1 p.2)
      (univ ×ˢ Floer.closedStrip) := by
  let r : Ici N × Point → ℝ := fun p ↦ (p.1 : ℝ) / 2
  let z : Ici N × Point → Point := fun p ↦ p.2 + (r p, 0)
  have hr : Continuous r := (continuous_subtype_val.comp continuous_fst).div_const 2
  have hz : Continuous z := continuous_snd.add (hr.prodMk continuous_const)
  have hu : Continuous (fun p ↦ C.straight u.map (z p + (r p, 0))) :=
    (continuous_straight C u.map).comp (hz.add (hr.prodMk continuous_const))
  have hw : Continuous (fun p ↦ C.straight w.map (z p - (r p, 0))) :=
    (continuous_straight C w.map).comp (hz.sub (hr.prodMk continuous_const))
  have hsplice := continuousOn_chartPreglue_varying C.chart.toOpenPartialHomeomorph
    (C.straight u.map) (C.straight w.map) r z hz.fst.continuousOn hu.continuousOn hw.continuousOn
    (S := univ ×ˢ Floer.closedStrip)
  have hneck : ∀ p : Ici N × Point, p ∈ (univ : Set (Ici N)) ×ˢ Floer.closedStrip →
      |(z p).1| ≤ 2 →
      C.straight u.map (z p + (r p, 0)) ∈ C.chart.source ∧
      C.straight w.map (z p - (r p, 0)) ∈ C.chart.source ∧
      TauCeti.Floer.preglue (fun _ ↦ 0)
        (C.chart.toOpenPartialHomeomorph ∘ C.straight u.map)
        (C.chart.toOpenPartialHomeomorph ∘ C.straight w.map) (r p) (z p) ∈ C.chart.target := by
    intro p hp hpz
    have h := (B.at_length p.1 p.1.property).neck_chart p.2 hp.2
      (by simpa only [z, r, Prod.fst_add] using hpz)
    have hleft : z p + (r p, 0) = p.2 + ((p.1 : ℝ), 0) := by
      apply Prod.ext
      · dsimp [z, r]
        ring
      · simp [z, r]
    have hright : z p - (r p, 0) = p.2 := add_sub_cancel_right _ _
    rw [hleft, hright]
    exact h
  have hs := hsplice hneck
  exact C.flow_smooth.continuous.comp_continuousOn
    (continuous_snd.snd.continuousOn.prodMk hs)

/-- The literal original negative continuation preglue varies continuously in
the compactified-map topology on its entire retained neck ray. -/
theorem continuous_negativeBreakingPreglue :
    Continuous (fun R : Ici N ↦ negativeBreakingPreglue C w u R) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hshift : Continuous (fun R : Ici N ↦ compactStripShift (R : ℝ) u.map) :=
    continuous_compactStripShift.comp (continuous_subtype_val.prodMk continuous_const)
  have h := continuous_parametric_compactifyStrip
    (fun R : Ici N ↦ C.negativeFormula w.map u.map R)
    (fun R : Ici N ↦ compactStripShift (R : ℝ) u.map)
    (fun _ : Ici N ↦ w.map)
    (fun R : Ici N ↦ -((R : ℝ) / 2) - 1)
    (fun R : Ici N ↦ -((R : ℝ) / 2) + 1)
    (continuousOn_negativeFormula C w u B) hshift continuous_const
    ((continuous_subtype_val.div_const 2).neg.sub continuous_const)
    ((continuous_subtype_val.div_const 2).neg.add continuous_const)
    (fun R z _ hz ↦ by
      rw [C.negativeFormula_left w.map u.map hz, stripMap_compactStripShift]
      congr 1
      exact Prod.ext rfl (add_zero _))
    (fun _ z _ hz ↦ C.negativeFormula_right w.map u.map hz)
  apply h.congr
  intro p
  have hc := (B.at_length p.1 p.1.property).continuous_raw
  change negativeRaw C w u p.1 p.2 = negativeBreakingPreglue C w u p.1 p.2
  rw [negativeBreakingPreglue, dite_eq_left hc, ContinuousMap.coe_mk]

end Negative

section Positive

variable {output : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
  (C : ChordFlowCoordinates P L₀ L₁ x.val V)
  (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x)
  {N : ℝ} (B : PositiveBreakingPreglueAt C w u N)

include B

/-- Joint continuity of the physical positive preglue formula across the
whole closed strip, including its two moving seams. -/
theorem continuousOn_positiveFormula :
    ContinuousOn (fun p : Ici N × Point ↦ C.positiveFormula w.map u.map p.1 p.2)
      (univ ×ˢ Floer.closedStrip) := by
  let r : Ici N × Point → ℝ := fun p ↦ (p.1 : ℝ) / 2
  let z : Ici N × Point → Point := fun p ↦ p.2 - (r p, 0)
  have hr : Continuous r := (continuous_subtype_val.comp continuous_fst).div_const 2
  have hz : Continuous z := continuous_snd.sub (hr.prodMk continuous_const)
  have hw : Continuous (fun p ↦ C.straight w.map (z p + (r p, 0))) :=
    (continuous_straight C w.map).comp (hz.add (hr.prodMk continuous_const))
  have hu : Continuous (fun p ↦ C.straight u.map (z p - (r p, 0))) :=
    (continuous_straight C u.map).comp (hz.sub (hr.prodMk continuous_const))
  have hsplice := continuousOn_chartPreglue_varying C.chart.toOpenPartialHomeomorph
    (C.straight w.map) (C.straight u.map) r z hz.fst.continuousOn hw.continuousOn hu.continuousOn
    (S := univ ×ˢ Floer.closedStrip)
  have hneck : ∀ p : Ici N × Point, p ∈ (univ : Set (Ici N)) ×ˢ Floer.closedStrip →
      |(z p).1| ≤ 2 →
      C.straight w.map (z p + (r p, 0)) ∈ C.chart.source ∧
      C.straight u.map (z p - (r p, 0)) ∈ C.chart.source ∧
      TauCeti.Floer.preglue (fun _ ↦ 0)
        (C.chart.toOpenPartialHomeomorph ∘ C.straight w.map)
        (C.chart.toOpenPartialHomeomorph ∘ C.straight u.map) (r p) (z p) ∈ C.chart.target := by
    intro p hp hpz
    have h := (B.at_length p.1 p.1.property).neck_chart p.2 hp.2
      (by simpa only [z, r, Prod.fst_sub] using hpz)
    have hleft : z p + (r p, 0) = p.2 := sub_add_cancel _ _
    have hright : z p - (r p, 0) = p.2 - ((p.1 : ℝ), 0) := by
      apply Prod.ext
      · dsimp [z, r]
        ring
      · simp [z, r]
    rw [hleft, hright]
    exact h
  have hs := hsplice hneck
  exact C.flow_smooth.continuous.comp_continuousOn
    (continuous_snd.snd.continuousOn.prodMk hs)

/-- The literal original positive continuation preglue varies continuously in
the compactified-map topology on its entire retained neck ray. -/
theorem continuous_positiveBreakingPreglue :
    Continuous (fun R : Ici N ↦ positiveBreakingPreglue C w u R) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hshift : Continuous (fun R : Ici N ↦ compactStripShift (-(R : ℝ)) u.map) :=
    continuous_compactStripShift.comp (continuous_subtype_val.neg.prodMk continuous_const)
  have h := continuous_parametric_compactifyStrip
    (fun R : Ici N ↦ C.positiveFormula w.map u.map R)
    (fun _ : Ici N ↦ w.map)
    (fun R : Ici N ↦ compactStripShift (-(R : ℝ)) u.map)
    (fun R : Ici N ↦ (R : ℝ) / 2 - 1)
    (fun R : Ici N ↦ (R : ℝ) / 2 + 1)
    (continuousOn_positiveFormula C w u B) continuous_const hshift
    ((continuous_subtype_val.div_const 2).sub continuous_const)
    ((continuous_subtype_val.div_const 2).add continuous_const)
    (fun _ z _ hz ↦ C.positiveFormula_left w.map u.map hz)
    (fun R z _ hz ↦ by
      rw [C.positiveFormula_right w.map u.map hz, stripMap_compactStripShift]
      congr 1
      exact Prod.ext (by simp [sub_eq_add_neg]) (by simp))
  apply h.congr
  intro p
  have hc := (B.at_length p.1 p.1.property).continuous_raw
  change positiveRaw C w u p.1 p.2 = positiveBreakingPreglue C w u p.1 p.2
  rw [positiveBreakingPreglue, dite_eq_left hc, ContinuousMap.coe_mk]

end Positive

end JainFirst.Unconditional.ContinuationEquationContinuity
