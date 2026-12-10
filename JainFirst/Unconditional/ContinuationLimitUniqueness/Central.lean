module

public import JainFirst.Unconditional.ContinuationLimitUniqueness.Convergence
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore

/-!
# The fixed central component and exclusion of interior/broken limits

Native continuation solutions carry no translation quotient. Local convergence
at centre zero therefore identifies their actual maps. At an interior limit,
convergence in the original compactified-map topology identifies any escaping
reading with a constant-in-length chord. Thus a nonstationary autonomous end
cannot coexist with an interior limit, without any interior energy premise.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLimitUniqueness

open Floer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M}

local notation "Square" => (ChordInterval × ChordInterval)

/-- The unshifted central reading has a unique actual compactified map. -/
theorem central_map_unique
    (w : ℕ → C(Square, M)) (u v : C(Square, M))
    (hu : CompactReading w (fun _ ↦ 0) u)
    (hv : CompactReading w (fun _ ↦ 0) v) : u = v := by
  apply compactStripMap_ext
  intro s t
  have hread : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
  have h := tendsto_nhds_unique
    (hu.tendsto_at (q := (s,(t : ℝ))) t.property)
    (hv.tendsto_at (q := (s,(t : ℝ))) t.property)
  simpa only [stripMap,hread] using h

/-- Equality of central physical maps identifies both full endpoint paths. -/
theorem central_full_ends_eq
    {i₀ o₀ i₁ o₁ : C(ChordInterval, M)}
    (u : ContinuationStrip D lower upper i₀ o₀)
    (v : ContinuationStrip D lower upper i₁ o₁) (hm : u.map = v.map) :
    i₀ = i₁ ∧ o₀ = o₁ := by
  constructor
  · apply ContinuousMap.ext
    intro t
    exact (u.atInput t).symm.trans
      ((congrArg (fun m : C(Square, M) ↦ m (chordFinish,t)) hm).trans (v.atInput t))
  · apply ContinuousMap.ext
    intro t
    exact (u.atOutput t).symm.trans
      ((congrArg (fun m : C(Square, M) ↦ m (chordStart,t)) hm).trans (v.atOutput t))

/-- Within one original full-end fibre, central map equality is literal
equality of native continuation strips. -/
theorem continuation_eq_of_map_eq
    {input output : C(ChordInterval, M)}
    (u v : ContinuationStrip D lower upper input output) (hm : u.map = v.map) : u = v := by
  cases u
  cases v
  cases hm
  rfl

variable {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}

/-- A compactified-map interior limit makes every negatively escaping
autonomous reading constant in its length coordinate. -/
theorem not_interior_and_negative_reading
    (w : ℕ → C(Square, M)) (v : C(Square, M)) (u : Strip A input output)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atBot)
    (hInterior : Tendsto w atTop (𝓝 v)) (hEnd : CompactReading w a u.map)
    (hu : u.Nonstationary) : False := by
  have hEq (s : ℝ) (t : ChordInterval) :
      u.map (stripParameter s,t) = v (chordStart,t) := by
    have hpar : Tendsto (fun n ↦ (stripParameter (s + a n),t)) atTop
        (𝓝 (chordStart,t)) :=
      (stripParameter_tendsto_atBot.comp (tendsto_atBot_add_const_left atTop s ha)).prodMk_nhds
        tendsto_const_nhds
    have hEval := continuous_eval.continuousAt.tendsto.comp (hInterior.prodMk_nhds hpar)
    have hReading := hEnd.tendsto_at (q := (s,(t : ℝ))) t.property
    have hread : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
    have hReading' : Tendsto (fun n ↦ w n (stripParameter (s + a n),t)) atTop
        (𝓝 (u.map (stripParameter s,t))) := by
      simpa only [stripMap, Prod.fst_add, Prod.snd_add, add_zero, hread] using hReading
    exact tendsto_nhds_unique hReading' hEval
  obtain ⟨s,s',t,ht⟩ := hu
  exact ht ((hEq s t).trans (hEq s' t).symm)

/-- The corresponding original positive end is excluded by exactly the
same native compactified-map topology. No energy limit is assumed. -/
theorem not_interior_and_positive_reading
    (w : ℕ → C(Square, M)) (v : C(Square, M)) (u : Strip A input output)
    (a : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (hInterior : Tendsto w atTop (𝓝 v)) (hEnd : CompactReading w a u.map)
    (hu : u.Nonstationary) : False := by
  have hEq (s : ℝ) (t : ChordInterval) :
      u.map (stripParameter s,t) = v (chordFinish,t) := by
    have hpar : Tendsto (fun n ↦ (stripParameter (s + a n),t)) atTop
        (𝓝 (chordFinish,t)) :=
      (stripParameter_tendsto_atTop.comp (tendsto_atTop_add_const_left atTop s ha)).prodMk_nhds
        tendsto_const_nhds
    have hEval := continuous_eval.continuousAt.tendsto.comp (hInterior.prodMk_nhds hpar)
    have hReading := hEnd.tendsto_at (q := (s,(t : ℝ))) t.property
    have hread : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
    have hReading' : Tendsto (fun n ↦ w n (stripParameter (s + a n),t)) atTop
        (𝓝 (u.map (stripParameter s,t))) := by
      simpa only [stripMap, Prod.fst_add, Prod.snd_add, add_zero, hread] using hReading
    exact tendsto_nhds_unique hReading' hEval
  obtain ⟨s,s',t,ht⟩ := hu
  exact ht ((hEq s t).trans (hEq s' t).symm)

end JainFirst.Unconditional.ContinuationLimitUniqueness
