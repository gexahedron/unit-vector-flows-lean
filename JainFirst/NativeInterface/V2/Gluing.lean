module

public import JainFirst.NativeInterface.V2.Boundary

/-!
# Collars with uniform comparisons in the actual frozen norms

V1 `EndGluingAcceptance` is retained as the recovery/uniqueness conclusion. Milestones
use `NativeEndGluingAcceptance`, which also realizes every collar point by its native
map and requires uniform first-jet comparisons between actual bundle frames. Uniformity
is over the entire punctured collar, not a solution-dependent compact interval. Taking
the same two frames is legitimate when all estimates are already in the frozen norm;
a literature norm must be supplied as the second actual frame/norm before that proof
can be reused. No estimate in a different neck norm is silently transported.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- Exact first-jet change for two bundle frames in the same cylindrical source frame. -/
def frameJetChange {n : ℕ} (d : Domain n) (S : SobolevData)
    (A : ℂ → E →L[ℝ] E) (w : ℂ) (v : E × E × E) : E × E × E :=
  (A w v.1, A w v.2.1 + fderivWithin ℝ A d.surface w (S.first w) v.1,
    A w v.2.2 + fderivWithin ℝ A d.surface w (S.second w) v.1)

/-- A native collar, with all recovery/uniqueness clauses and uniform norm realization. -/
def NativeEndGluingAcceptance (D : Geometry (form := form) L)
    (J : O → SmoothAlmostComplexStructure I M) {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (B : RelativeClass L)
    (branes : O → BraneData I M) (p : ℝ≥0∞) [Fact (1 ≤ p)] (δ gap : ℝ)
    (b : FullBuilding D J) : Prop :=
  NativeInterface.EndGluingAcceptance (oneDimConverges D J X x z B)
    (fun u ↦ D.moduliClass X x z u.val.val) (FullBuilding.class D J) b ∧
  ∃ (ε : ℝ) (U : Set (D.OneDimensionalPolygons X x z B)),
    0 < ε ∧ IsOpen U ∧
    ∃ (e : Ioo (0 : ℝ) ε ≃ₜ U)
      (native : Ioo (0 : ℝ) ε → D.Configurations X x z)
      (S : Ioo (0 : ℝ) ε → SobolevData)
      (F G : ∀ t, BundleFrame (I := I) (native t).val.2.solution.toFun)
      (planesF planesG : Ioo (0 : ℝ) ε → Fin (n + 1) → ℂ → Submodule ℝ E),
      (∀ t, moduliPoint D X x z (native t) = (e t).val.val.val) ∧
      (∀ t, SobolevRealization (D.polygonData n X (native t).val.1) (S t) δ gap p
        (branes ∘ Floer.FloerGeometry.sideLabels X) (native t).val.2.solution.toFun
        (F t) (planesF t) ∧
        SobolevRealization (D.polygonData n X (native t).val.1) (S t) δ gap p
          (branes ∘ Floer.FloerGeometry.sideLabels X) (native t).val.2.solution.toFun
          (G t) (planesG t)) ∧
      (∀ seq, FullConverges D J X x z seq b →
        ∀ᶠ m in atTop, moduliPoint D X x z (seq m) ∈
          (fun u : D.OneDimensionalPolygons X x z B ↦ u.val.val) '' U) ∧
      (∀ a : ℕ → Ioo (0 : ℝ) ε,
        Tendsto (fun m ↦ (a m).val) atTop (𝓝 0) ↔
          FullConverges D J X x z (native ∘ a) b) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ t w, w ∈ (native t).val.1.surface → ∀ v : E × E × E,
        let A := fun w ↦ (G t w).toContinuousLinearMap.comp
          (F t w).symm.toContinuousLinearMap
        ContDiffOn ℝ ∞ A (native t).val.1.surface ∧
        ‖frameJetChange (native t).val.1 (S t) A w v‖ ≤ C * ‖v‖ ∧
          ‖v‖ ≤ C * ‖frameJetChange (native t).val.1 (S t) A w v‖

end JainFirst.NativeInterface.V2
