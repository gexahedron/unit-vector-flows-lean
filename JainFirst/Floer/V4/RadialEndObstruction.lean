module

public import JainFirst.Floer.StableStripEnds
public import JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.StableStripEnds
import all JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.Polygon
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# An obstruction to a common radial cutoff

When two marks meet, the common radius forces even the inherited root output
of a one-edge family to shrink to its puncture. Admissible strip translations
cannot recover the required order-zero limit on the punctured surface.
-/

public noncomputable section

open Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open StableStrip JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- A radial output with vanishing radius cannot converge to the image of any
point of a limiting output chart, even after an admissible strip translation. -/
theorem not_inherited_output_of_vanishing_radial_radius {n m : ℕ}
    (D : FloerGeometry (form := form) L)
    (X : Fin (n + 2) → O) (Y : Fin (m + 2) → O)
    (ds : ℕ → PolygonDomain (n + 1)) (d : PolygonDomain (m + 1))
    (π : Fin (n + 2) → Fin (m + 2)) (hout : π 0 = 0)
    (hsingle : ∀ j, π j = π 0 → j = 0)
    (hchart : ∀ k, (D.polygonData (n + 1) X (ds k)).endChart 0 = stableEndChart (ds k) 0)
    (hradius : Tendsto (fun k ↦ stableEndRadius (ds k)) atTop (𝓝 0))
    (hpuncture : Tendsto (fun k ↦ (ds k).puncture 0) atTop (𝓝 (d.puncture 0))) :
    ¬ InheritedEndConsistency D X Y ds d (fun _ ↦ DiscAutomorphism.refl) π := by
  intro h
  let p : ℝ × ℝ := (0, 0)
  have hp : p ∈ endHalfStrip true := by simp [p, endHalfStrip]
  obtain ⟨shift, hshift⟩ := h 0 hsingle (by simp [hout])
  let shifted (k : ℕ) := (p.1 + shift k, p.2)
  let values (k : ℕ) := ((D.polygonData (n + 1) X (ds k)).endChart 0).toFun (shifted k)
  let limitChart := (D.polygonData (m + 1) Y d).endChart 0
  obtain ⟨hadm, hjets⟩ := hshift {p} isCompact_singleton (singleton_subset_iff.mpr hp)
  have hshifted : ∀ᶠ k in atTop, shifted k ∈ endHalfStrip true :=
    hadm.mono (fun _ hk ↦ hk p (mem_singleton p))
  have hvalues : Tendsto values atTop (𝓝 (limitChart.toFun p)) := by
    have hder := (hjets 0).tendsto_at (mem_singleton p)
    rw [hout] at hder
    have happly := (continuousMultilinearCurryFin0 ℝ (ℝ × ℝ) ℂ).isometry.continuous.tendsto
      (iteratedFDerivWithin ℝ 0 limitChart.toFun (endHalfStrip true) p)
    simpa only [iteratedFDerivWithin_zero_eq_comp, Function.comp_def,
      LinearIsometryEquiv.apply_symm_apply, DiscAutomorphism.refl, id_eq, values,
      shifted, limitChart, decide_true] using happly.comp hder
  have hupper : ∀ᶠ k in atTop,
      dist ((ds k).puncture 0) (values k) ≤ 2 * stableEndRadius (ds k) := by
    filter_upwards [hshifted] with k hk
    simpa only [values, hchart k] using stableEndChart_dist (ds k) 0 hk
  have hdist : Tendsto (fun k ↦ dist ((ds k).puncture 0) (values k)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) hupper
      (by simpa only [mul_zero] using hradius.const_mul 2)
  have hzero := tendsto_nhds_unique (hpuncture.dist hvalues) hdist
  exact (limitChart.mapsTo_surface hp).2 ⟨0, dist_eq_zero.mp hzero⟩

/-- The concrete common-cutoff chart assignment for quadrilaterals prevents
global Seidel consistency already on the root of the one-node family. -/
theorem not_seidelConsistency_of_radial_quadrilateral_output
    (o : O) (D : FloerGeometry (form := form) L)
    (hchart : ∀ (X : Fin 4 → O) (d : PolygonDomain 3),
      (D.polygonData 3 X d).endChart 0 = stableEndChart d 0) :
    ¬ SeidelConsistency D := by
  intro h
  let s (k : ℕ) : ℝ := (1 / ((k : ℝ) + 1)) / 2
  have hs : ∀ k, 0 < s k := by intro k; dsimp [s]; positivity
  have hslt : ∀ k, s k < 1 := by
    intro k
    have hbound : 1 / ((k : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) k])
    dsimp [s]
    linarith
  have hs0 : Tendsto s atTop (𝓝 0) := by
    simpa only [s, zero_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
  let Y : Fin 3 → O := fun _ ↦ o
  let X := oneNodeParentLabels Y Y
  let ds (k : ℕ) := gluedQuadrilateral (s k) (hs k) (hslt k)
  let d := normalizedTriangle
  have hlimit : ComponentLimit X Y ds d
      (fun _ ↦ DiscAutomorphism.refl) rootCluster := root_componentLimit Y Y s hs hslt hs0
  have hout : rootCluster 0 = 0 := rfl
  have hsingle : ∀ j, rootCluster j = rootCluster 0 → j = 0 := by
    intro j
    fin_cases j <;> decide
  have hp0 : Tendsto (fun k ↦ (ds k).puncture 0) atTop (𝓝 (d.puncture 0)) :=
    hlimit.2.2.1 0
  have hp1 : Tendsto (fun k ↦ (ds k).puncture 1) atTop (𝓝 (d.puncture 1)) :=
    hlimit.2.2.1 1
  have hp2 : Tendsto (fun k ↦ (ds k).puncture 2) atTop (𝓝 (d.puncture 1)) :=
    hlimit.2.2.1 2
  have hdist : Tendsto (fun k ↦ dist ((ds k).puncture 1) ((ds k).puncture 2)) atTop (𝓝 0) := by
    simpa only [dist_self] using hp1.dist hp2
  have hbound (k : ℕ) : stableEndRadius (ds k) ≤
      dist ((ds k).puncture 1) ((ds k).puncture 2) ^ 2 / 16 := by
    simpa only [chordSq, Complex.normSq_eq_norm_sq, dist_eq_norm] using
      stableEndRadius_le_chordSq (ds k) (by decide : (1 : Fin 4) ≠ 2)
  have hrad : Tendsto (fun k ↦ stableEndRadius (ds k)) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (stableEndRadius_pos (ds k)).le) hbound
      (by simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div] using (hdist.pow 2).div_const 16)
  exact not_inherited_output_of_vanishing_radial_radius D X Y ds d rootCluster hout hsingle
    (fun k ↦ hchart X (ds k)) hrad hp0
    (h.2 2 1 (by decide) (by decide) X Y ds d (fun _ ↦ DiscAutomorphism.refl) rootCluster hlimit).1

end JainFirst.Floer.V4
