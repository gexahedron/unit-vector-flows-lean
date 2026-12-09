module

public import JainFirst.Floer.V4.PolygonCharts.CollarLengthClip
public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Extending a positive half-strip without changing its tail

The longitudinal cap is constant to the left and exactly identity to the
right. Its image lies in the original half-strip, and its transverse
coordinate is unchanged. It is used to apply the actual autonomous tail
estimates to polygon ends without inventing a second asymptotic chord.
-/

@[expose] public noncomputable section

open Filter Function Set
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

/-- Smooth lower cap, constant at `a` before `a` and identity after `a + 1`. -/
def positiveStripTailCap (a s : ℝ) : ℝ :=
  -positiveCollarLengthClip (-a - 1) (-s)

theorem contDiff_positiveStripTailCap (a : ℝ) :
    ContDiff ℝ ∞ (positiveStripTailCap a) :=
  ((contDiff_positiveCollarLengthClip (-a - 1)).comp contDiff_id.neg).neg

theorem positiveStripTailCap_eq_const {a s : ℝ} (hs : s ≤ a) :
    positiveStripTailCap a s = a := by
  unfold positiveStripTailCap
  rw [positiveCollarLengthClip_eq_cap (by linarith : -a - 1 + 1 ≤ -s)]
  ring

theorem positiveStripTailCap_eq_self {a s : ℝ} (hs : a + 1 ≤ s) :
    positiveStripTailCap a s = s := by
  unfold positiveStripTailCap
  rw [positiveCollarLengthClip_eq_self (by linarith : -s ≤ -a - 1)]
  ring

theorem le_positiveStripTailCap (a s : ℝ) : a ≤ positiveStripTailCap a s := by
  by_cases hs : a + 1 ≤ s
  · rw [positiveStripTailCap_eq_self hs]
    linarith
  · have h := (positiveCollarLengthClip_bounds
      (by linarith : -a - 1 ≤ -s)).2
    unfold positiveStripTailCap
    linarith

/-- The time coordinate and hence both boundary labels are preserved. -/
def positiveStripTailCapMap (a : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (positiveStripTailCap a z.1, z.2)

theorem contDiff_positiveStripTailCapMap (a : ℝ) :
    ContDiff ℝ ∞ (positiveStripTailCapMap a) :=
  ((contDiff_positiveStripTailCap a).comp contDiff_fst).prodMk contDiff_snd

theorem positiveStripTailCapMap_mapsTo (a : ℝ) :
    MapsTo (positiveStripTailCapMap a) (univ ×ˢ Icc (0 : ℝ) 1)
      (Ici a ×ˢ Icc (0 : ℝ) 1) :=
  fun z hz ↦ ⟨le_positiveStripTailCap a z.1, hz.2⟩

theorem positiveStripTailCapMap_eventuallyEq_const {a : ℝ} {z : ℝ × ℝ}
    (hz : z.1 < a) :
    positiveStripTailCapMap a =ᶠ[𝓝 z] (fun w ↦ (a, w.2)) := by
  filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hz] with w hw
  exact Prod.ext (positiveStripTailCap_eq_const hw.le) rfl

theorem positiveStripTailCapMap_eventuallyEq_id {a : ℝ} {z : ℝ × ℝ}
    (hz : a + 1 < z.1) : positiveStripTailCapMap a =ᶠ[𝓝 z] id := by
  filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hz] with w hw
  exact Prod.ext (positiveStripTailCap_eq_self hw.le) rfl

theorem contMDiffOn_comp_positiveStripTailCapMap
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    {u : ℝ × ℝ → M} {a : ℝ}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ u (Ici a ×ˢ Icc (0 : ℝ) 1)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (u ∘ positiveStripTailCapMap a)
      (univ ×ˢ Icc (0 : ℝ) 1) :=
  hu.comp (contDiff_positiveStripTailCapMap a).contMDiff.contMDiffOn
    (positiveStripTailCapMap_mapsTo a)

end JainFirst.Floer
