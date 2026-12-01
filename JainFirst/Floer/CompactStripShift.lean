module

public import JainFirst.Floer.CompactLengthShiftCore
public import JainFirst.Floer.StripParameterTopology
import all JainFirst.Floer.Strip
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Longitudinal shifts in the compact-open topology

The compactified interval shift is evaluated on the same square as the
native solution maps. On finite longitudinal coordinates it acts by
literal addition.
-/

public noncomputable section

open Filter Function Metric Set TauCeti
open scoped Topology

namespace JainFirst.Floer

open JainFirst.Native.BlockG2 (lengthShift continuous_lengthShift)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

private theorem denseRange_stripParameter : DenseRange stripParameter := by
  have hc : IsPreconnected (closure (range stripParameter)) :=
    (isPreconnected_range continuous_stripParameter).closure
  have h₀ : chordStart ∈ closure (range stripParameter) :=
    mem_closure_of_tendsto stripParameter_tendsto_atBot
      (Eventually.of_forall fun s ↦ mem_range_self s)
  have h₁ : chordFinish ∈ closure (range stripParameter) :=
    mem_closure_of_tendsto stripParameter_tendsto_atTop
      (Eventually.of_forall fun s ↦ mem_range_self s)
  intro r
  exact hc.Icc_subset h₀ h₁ ⟨r.property.1, r.property.2⟩

variable {M : Type} [TopologicalSpace M]

/-- The actual compactified map after a longitudinal shift. -/
def compactStripShift (a : ℝ) (v : C(Square, M)) : C(Square, M) :=
  v.comp ⟨fun p ↦ (lengthShift a p.1, p.2),
    (continuous_lengthShift.comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd⟩

@[simp] theorem compactStripShift_apply (a : ℝ) (v : C(Square, M)) (p : Square) :
    compactStripShift a v p = v (lengthShift a p.1, p.2) := by
  unfold compactStripShift
  rfl

/-- In finite coordinates the compactified shift is ordinary addition. -/
@[simp] theorem compactStripShift_finite (a : ℝ) (v : C(Square, M)) (s : ℝ) (t : ChordInterval) :
    compactStripShift a v (stripParameter s, t) = v (stripParameter (s + a), t) := by
  simp only [compactStripShift_apply, JainFirst.Native.BlockG2.lengthShift_stripParameter]

@[simp] theorem stripMap_compactStripShift (a : ℝ) (v : C(Square, M)) (z : Point) :
    stripMap (compactStripShift a v) z = stripMap v (z.1 + a, z.2) :=
  compactStripShift_finite a v z.1 (chordParameter z.2)

/-- Shift and compactified map jointly determine the shifted map continuously. -/
theorem continuous_compactStripShift : Continuous (fun p : ℝ × C(Square, M) ↦ compactStripShift p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h := continuous_lengthShift.comp (continuous_fst.fst.prodMk continuous_snd.fst :
    Continuous (fun p : (ℝ × C(Square, M)) × Square ↦ (p.1.1, p.2.1)))
  change Continuous (fun p : (ℝ × C(Square, M)) × Square ↦ compactStripShift p.1.1 p.1.2 p.2)
  simp only [compactStripShift_apply]
  exact continuous_eval.comp (continuous_fst.snd.prodMk (h.prodMk continuous_snd.snd))

variable [T2Space M]

/-- Agreement at every finite position determines a compactified map. -/
theorem compactStripMap_ext {u v : C(Square, M)}
    (h : ∀ s : ℝ, ∀ t : ChordInterval, u (stripParameter s, t) = v (stripParameter s, t)) : u = v := by
  let e : ℝ × ChordInterval → Square := Prod.map stripParameter id
  have he : DenseRange e := denseRange_stripParameter.prodMap denseRange_id
  have hh : (u : Square → M) ∘ e = (v : Square → M) ∘ e := funext fun p ↦ h p.1 p.2
  exact ContinuousMap.ext (congrFun (he.equalizer u.continuous v.continuous hh))

@[simp] theorem compactStripShift_zero (v : C(Square, M)) : compactStripShift 0 v = v := by
  apply compactStripMap_ext
  intro s t
  simp only [compactStripShift_finite, add_zero]

theorem compactStripShift_add (a b : ℝ) (v : C(Square, M)) :
    compactStripShift (a + b) v = compactStripShift a (compactStripShift b v) := by
  apply compactStripMap_ext
  intro s t
  simp only [compactStripShift_finite, add_assoc]

end JainFirst.Floer

namespace JainFirst.Floer

local notation "Square" => (ChordInterval × ChordInterval)

variable {M : Type} [MetricSpace M]

/-- A fixed shift is nonexpansive for the native compact-open sup norm. -/
theorem dist_compactStripShift_le (a : ℝ) (u v : C(Square, M)) :
    dist (compactStripShift a u) (compactStripShift a v) ≤ dist u v := by
  refine (ContinuousMap.dist_le dist_nonneg).2 fun p ↦ ?_
  simp only [compactStripShift_apply]
  exact ContinuousMap.dist_apply_le_dist _

end JainFirst.Floer
