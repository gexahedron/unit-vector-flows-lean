module

public import JainFirst.Floer.V4.PairExistence.SpatialStripTube
public import JainFirst.Pairwise.TrineSpatialGluingGaugeFamilyOperators

/-!
# The native C0 projection of the original local equation contract

This predicate records only the actual native-map continuity and region
clauses used by physical phase slices. It keeps the original fixed source
ball, tube family, and weighted source gauge. The equation's stronger C1
contract supplies these same clauses; that projection does not require
continuity of any additionally selected feature family.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.NativeInterface.V2
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {Q E H M : Type} [TopologicalSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {δ : ℝ} {planes : Q → Bool → ℝ → Submodule ℝ E}

/-- Exactly the native C0 and source-ball inclusion part of the original
local equation contract, on the very same gauge neighborhood and source.
This is a proposition about supplied data, not a new selected family. -/
def HasLocalGaugeNativeC0
    (T : ∀ q : Q, SpatialStripTube I (M := M) δ (planes q))
    {a : Q} (G : ContinuousWeightedSourceGaugeFamily planes a) (hδ : 0 ≤ δ) : Prop :=
  ∃ (ρ : ℝ) (_ : 0 < ρ) (N : Set G.neighborhood), IsOpen N ∧
    (⟨a, G.base_mem⟩ : G.neighborhood) ∈ N ∧
    (∀ q ∈ N, MapsTo ((G.gauge q).sourceEquiv δ hδ 4)
      (closedBall (0 : StripW1p δ (planes a) 4) ρ) (T q.val).region) ∧
    ContinuousOn
      (fun p : G.neighborhood × StripW1p δ (planes a) 4 ↦
        (T p.1.val).map ((G.gauge p.1).sourceEquiv δ hδ 4 p.2))
      (N ×ˢ closedBall (0 : StripW1p δ (planes a) 4) ρ)

end JainFirst.Unconditional.ContinuationPhysicalPhase

