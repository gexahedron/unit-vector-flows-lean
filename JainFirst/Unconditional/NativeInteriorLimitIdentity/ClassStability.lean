module

public import JainFirst.Floer.CompactControlledEmbeddedRetracts
public import JainFirst.Floer.SignedSquareHomotopy
public import JainFirst.NativeInterface.V2.NormalizedActualUnaryStripClass
public import JainFirst.Floer.StripQuotientClass
import all JainFirst.NativeInterface.V2.NormalizedActualUnaryStripClass
import all JainFirst.Floer.SignedSquareClass
import all JainFirst.Floer.StripClassCore

/-! Whole compactified-map convergence gives actual relative-class
stabilization for the fixed full endpoints, in both the native
two-label group and the original polygon label group. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeInteriorLimitIdentity

open Floer NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

variable {E H M O W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {a b : O}
  {input output : D.Generators a b}

/-- The same labelled homotopy preserves the entire original relative
class before and after the literal inclusion of the two strip labels. -/
theorem oneLevel_classes_eventually_eq_of_compactified_tendsto
    (R : SquareNeighborhoodRetracts M W (L a) (L b))
    (hc₀ : IsCompact (L a)) (hc₁ : IsCompact (L b))
    (u : ℕ → Strip (D.pairData a b) input output)
    (v : Strip (D.pairData a b) input output)
    (h : Tendsto (fun n ↦ (u n).map) atTop (𝓝 v.map)) :
    ∀ᶠ n in atTop, (u n).polygonClass = v.polygonClass ∧
      stripClassWithLabels D a b (u n) = stripClassWithLabels D a b v := by
  obtain ⟨ε,hε,hHom⟩ := R.exists_pos_fixed_end_homotopy hc₀ hc₁
  filter_upwards [Metric.tendsto_nhds.1 h ε hε] with n hn
  let w := u n
  obtain ⟨H,hL,hU,hFixed⟩ := hHom w.map v.map w.atLower w.atUpper v.atLower v.atUpper
    ((ContinuousMap.dist_lt_iff hε).1 hn)
  have hOut (τ t : ChordInterval) : H (τ,(0,t)) = output.val t :=
    (hFixed 0 (fun q ↦ (w.atOutput q).trans (v.atOutput q).symm) τ t).trans (w.atOutput t)
  have hIn (τ t : ChordInterval) : H (τ,(1,t)) = input.val t :=
    (hFixed 1 (fun q ↦ (w.atInput q).trans (v.atInput q).symm) τ t).trans (w.atInput t)
  constructor
  · rw [w.polygonClass_eq_signedSquareClass,v.polygonClass_eq_signedSquareClass]
    exact signedSquareClass_eq_of_fixed_end_homotopy (stripLabels (L a) (L b)) false true
      w.map v.map w.atLower w.atUpper v.atLower v.atUpper H output.val input.val hL hU hOut hIn
  · rw [← signedSquareClass_eq_stripClassWithLabels D a b w,
      ← signedSquareClass_eq_stripClassWithLabels D a b v]
    exact signedSquareClass_eq_of_fixed_end_homotopy L a b w.map v.map
      w.atLower w.atUpper v.atLower v.atUpper H output.val input.val hL hU hOut hIn

end JainFirst.Unconditional.NativeInteriorLimitIdentity

/-- info: 'JainFirst.Unconditional.NativeInteriorLimitIdentity.oneLevel_classes_eventually_eq_of_compactified_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorLimitIdentity.oneLevel_classes_eventually_eq_of_compactified_tendsto
