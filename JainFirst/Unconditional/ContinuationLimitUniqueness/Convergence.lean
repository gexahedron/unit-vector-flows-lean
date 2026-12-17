module

public import JainFirst.Floer.ContinuationCore
public import JainFirst.Floer.CompactStripShift
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import all JainFirst.Floer.StripCore

/-!
# Literal readings of continuation maps

The central component is read at source centre zero. Escaping autonomous
components are read at their supplied centres. The first-jet reading is a
consequence of the full closed-strip smooth convergence in the original
breaking contract; it does not ask for a new frame, weight or extraction.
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

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

/-- Compact convergence on the whole closed physical strip at the literal
supplied centres. The compactified source maps themselves are unchanged. -/
def CompactReading (w : ℕ → C(Square, M)) (a : ℕ → ℝ)
    (v : C(Square, M)) : Prop :=
  ∀ K : Set Point, IsCompact K → K ⊆ closedStrip →
    TendstoUniformlyOn (fun n z ↦ stripMap (w n) (z + (a n,0)))
      (stripMap v) atTop K

/-- Only first interior chart jets are needed for physical density
convergence. Values still converge on compact sets including both edges. -/
structure FirstJetReading (w : ℕ → C(Square, M)) (a : ℕ → ℝ)
    (v : C(Square, M)) : Prop where
  values : CompactReading w a v
  first : ∀ q ∈ openStrip,
    Tendsto
      (fun n ↦ fderiv ℝ (extChartAt I (stripMap v q) ∘
        stripMap (compactStripShift (a n) (w n))) q)
      atTop (𝓝 (fderiv ℝ (extChartAt I (stripMap v q) ∘ stripMap v) q))

/-- The original smooth strip-level convergence, with all within-chart
derivatives and the same centres. It makes no energy or uniqueness assumption. -/
structure SmoothReading (w : ℕ → C(Square, M)) (a : ℕ → ℝ)
    (v : C(Square, M)) : Prop where
  values : CompactReading w a v
  jets : ∀ p (K : Set Point), IsCompact K →
    K ⊆ closedStrip ∩ (stripMap v) ⁻¹' (extChartAt I p).source → ∀ k,
    TendstoUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k
        (extChartAt I p ∘ stripMap (compactStripShift (a n) (w n))) closedStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ stripMap v) closedStrip) atTop K

/-- The supplied physical reading determines every finite-source value. -/
theorem CompactReading.tendsto_at
    {w : ℕ → C(Square, M)} {a : ℕ → ℝ} {v : C(Square, M)}
    (h : CompactReading w a v) {q : Point} (hq : q ∈ closedStrip) :
    Tendsto (fun n ↦ stripMap (w n) (q + (a n,0))) atTop (𝓝 (stripMap v q)) :=
  (h {q} isCompact_singleton (singleton_subset_iff.mpr hq)).tendsto_at (mem_singleton _)

omit [IsManifold I ∞ M] in
/-- Full smooth convergence supplies the literal first chart jets at
each original interior point. No smaller source region is chosen. -/
theorem SmoothReading.firstJetReading
    {w : ℕ → C(Square, M)} {a : ℕ → ℝ} {v : C(Square, M)}
    (h : SmoothReading (I := I) w a v) : FirstJetReading (I := I) w a v := by
  refine ⟨h.values, fun q hq ↦ ?_⟩
  have hN : closedStrip ∈ 𝓝 q := mem_of_superset
    ((isOpen_Ioo.preimage continuous_snd).mem_nhds hq)
    (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hqC : q ∈ closedStrip := Ioo_subset_Icc_self hq
  have hj := (h.jets (stripMap v q) {q} isCompact_singleton
    (singleton_subset_iff.mpr ⟨hqC, mem_extChartAt_source _⟩) 1).tendsto_at
      (mem_singleton q)
  let C := continuousMultilinearCurryFin1 ℝ Point E
  have heq (f : Point → E) :
      C (iteratedFDerivWithin ℝ 1 f closedStrip q) = fderiv ℝ f q := by
    apply ContinuousLinearMap.ext
    intro b
    simp [C, iteratedFDerivWithin_one_apply (𝕜 := ℝ)
      (uniqueDiffWithinAt_of_mem_nhds (𝕜 := ℝ) hN), fderivWithin_of_mem_nhds hN]
  have hh := (C.continuous.tendsto _).comp hj
  simpa only [Function.comp_def, heq] using hh

end JainFirst.Unconditional.ContinuationLimitUniqueness
