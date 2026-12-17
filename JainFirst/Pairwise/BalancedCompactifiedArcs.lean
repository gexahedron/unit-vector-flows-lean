module

public import JainFirst.Floer.StripEndTopology
public import JainFirst.Pairwise.BalancedGradientArcs

@[expose] public section

/-! Actual native square compactifications of both explicit balanced arcs. -/

noncomputable section

open Filter Set
open scoped Topology

namespace JainFirst.Simplification15.BalancedNative

open Floer Simplification14

/-- The positive arc has a compactification in the exact native square. -/
theorem exists_positiveCompactifiedMap (ε : ℝ) (hε : 0 < ε) :
    ∃ v : C(ChordInterval × ChordInterval, ℝ × ℝ),
      (∀ s : ℝ, ∀ t : ChordInterval,
        v (stripParameter s, t) = (positiveGradientAngle ε s, 0)) ∧
      (∀ t, v (chordStart, t) = (0, 0)) ∧
      (∀ t, v (chordFinish, t) = (Real.pi, 0)) := by
  apply exists_compactifiedStripMap
    (u := positiveGradientStrip ε) (contDiff_positiveGradientStrip ε).continuous.continuousOn
  · exact ((positiveGradientAngle_atBot hε).prodMk_nhds
      (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atBot (𝓝 0))).tendstoUniformlyOn_const _
  · exact ((positiveGradientAngle_atTop hε).prodMk_nhds
      (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (𝓝 0))).tendstoUniformlyOn_const _

/-- The negative arc has a compactification in the exact native square. -/
theorem exists_negativeCompactifiedMap (ε : ℝ) (hε : 0 < ε) :
    ∃ v : C(ChordInterval × ChordInterval, ℝ × ℝ),
      (∀ s : ℝ, ∀ t : ChordInterval,
        v (stripParameter s, t) = (negativeGradientAngle ε s, 0)) ∧
      (∀ t, v (chordStart, t) = (0, 0)) ∧
      (∀ t, v (chordFinish, t) = (-Real.pi, 0)) := by
  apply exists_compactifiedStripMap
    (u := negativeGradientStrip ε) (contDiff_negativeGradientStrip ε).continuous.continuousOn
  · have h := (positiveGradientAngle_atBot hε).neg
    rw [neg_zero] at h
    exact (h.prodMk_nhds
      (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atBot (𝓝 0))).tendstoUniformlyOn_const _
  · exact ((positiveGradientAngle_atTop hε).neg.prodMk_nhds
      (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (𝓝 0))).tendstoUniformlyOn_const _

/-- Positive balanced arc as a genuine compact-square continuous map. -/
def positiveCompactifiedMap (ε : ℝ) (hε : 0 < ε) :
    C(ChordInterval × ChordInterval, ℝ × ℝ) :=
  (exists_positiveCompactifiedMap ε hε).choose

/-- Negative balanced arc as a genuine compact-square continuous map. -/
def negativeCompactifiedMap (ε : ℝ) (hε : 0 < ε) :
    C(ChordInterval × ChordInterval, ℝ × ℝ) :=
  (exists_negativeCompactifiedMap ε hε).choose

@[simp] theorem positiveCompactifiedMap_finite (ε : ℝ) (hε : 0 < ε)
    (s : ℝ) (t : ChordInterval) :
    positiveCompactifiedMap ε hε (stripParameter s, t) = (positiveGradientAngle ε s, 0) :=
  (exists_positiveCompactifiedMap ε hε).choose_spec.1 s t

@[simp] theorem negativeCompactifiedMap_finite (ε : ℝ) (hε : 0 < ε)
    (s : ℝ) (t : ChordInterval) :
    negativeCompactifiedMap ε hε (stripParameter s, t) = (negativeGradientAngle ε s, 0) :=
  (exists_negativeCompactifiedMap ε hε).choose_spec.1 s t

@[simp] theorem positiveCompactifiedMap_start (ε : ℝ) (hε : 0 < ε) (t : ChordInterval) :
    positiveCompactifiedMap ε hε (chordStart, t) = (0, 0) :=
  (exists_positiveCompactifiedMap ε hε).choose_spec.2.1 t

@[simp] theorem negativeCompactifiedMap_start (ε : ℝ) (hε : 0 < ε) (t : ChordInterval) :
    negativeCompactifiedMap ε hε (chordStart, t) = (0, 0) :=
  (exists_negativeCompactifiedMap ε hε).choose_spec.2.1 t

@[simp] theorem positiveCompactifiedMap_finish (ε : ℝ) (hε : 0 < ε) (t : ChordInterval) :
    positiveCompactifiedMap ε hε (chordFinish, t) = (Real.pi, 0) :=
  (exists_positiveCompactifiedMap ε hε).choose_spec.2.2 t

@[simp] theorem negativeCompactifiedMap_finish (ε : ℝ) (hε : 0 < ε) (t : ChordInterval) :
    negativeCompactifiedMap ε hε (chordFinish, t) = (-Real.pi, 0) :=
  (exists_negativeCompactifiedMap ε hε).choose_spec.2.2 t

@[simp] theorem stripMap_positiveCompactifiedMap (ε : ℝ) (hε : 0 < ε) :
    stripMap (positiveCompactifiedMap ε hε) = positiveGradientStrip ε := by
  funext z
  exact positiveCompactifiedMap_finite ε hε z.1 (chordParameter z.2)

@[simp] theorem stripMap_negativeCompactifiedMap (ε : ℝ) (hε : 0 < ε) :
    stripMap (negativeCompactifiedMap ε hε) = negativeGradientStrip ε := by
  funext z
  exact negativeCompactifiedMap_finite ε hε z.1 (chordParameter z.2)

@[simp] theorem positiveCompactifiedMap_snd (ε : ℝ) (hε : 0 < ε)
    (s t : ChordInterval) : (positiveCompactifiedMap ε hε (s, t)).2 = 0 := by
  obtain ⟨r, rfl⟩ := stripParameterHomeomorph.surjective s
  induction r using EReal.rec <;> simp only [stripParameterHomeomorph_bot,
    stripParameterHomeomorph_coe, stripParameterHomeomorph_top,
    positiveCompactifiedMap_start, positiveCompactifiedMap_finish, positiveCompactifiedMap_finite]

@[simp] theorem negativeCompactifiedMap_snd (ε : ℝ) (hε : 0 < ε)
    (s t : ChordInterval) : (negativeCompactifiedMap ε hε (s, t)).2 = 0 := by
  obtain ⟨r, rfl⟩ := stripParameterHomeomorph.surjective s
  induction r using EReal.rec <;> simp only [stripParameterHomeomorph_bot,
    stripParameterHomeomorph_coe, stripParameterHomeomorph_top,
    negativeCompactifiedMap_start, negativeCompactifiedMap_finish, negativeCompactifiedMap_finite]

end JainFirst.Simplification15.BalancedNative
