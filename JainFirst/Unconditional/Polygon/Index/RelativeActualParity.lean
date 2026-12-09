module

public import JainFirst.Unconditional.Polygon.Index.RelativeClass
import JainFirst.NativeInterface.V2.PolygonMarkedIndex
import all JainFirst.Floer.GeometricCounts
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.NativeInterface.V2.Milestones
import all JainFirst.NativeInterface.V2.UnitBoundary
import all JainFirst.Unconditional.Final.Native.NativeAnalysis

/-! Regard the parity on the actual native derivatives as parity on realized classes. -/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.Final.Native

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L)
  (maslov : PolygonClass (TopCat.of M) L →+ ℤ) (chordIndex : ∀ a b, D.Generators a b → ℤ)

/-- The relative formula has geometric parity on every actual positive
moduli class once compared with the literal operators in the covering charts. -/
theorem relativeClassIndex_moduli_parity
    (branes : O → BraneData I M) {δ : ℝ} {gap : ∀ a b, D.Generators a b → ℝ}
    (charts : PolygonChartFamily D) (hcharts : NativePolygonCharts D branes δ gap charts)
    (hpolygon : ∀ (n : ℕ) (hn : 2 ≤ n) (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))),
      ∀ c ∈ charts n hn X x z, ∀ b (hb : b ∈ c.region) (hz : c.sectionMap b = 0),
        ((fderiv ℝ c.sectionMap b).comp (ContinuousLinearMap.inl ℝ
          (PolygonW1p c.normData c.reference c.planes 4) (Fin (n - 2) → ℝ))).index =
          relativeClassIndex D maslov chordIndex n X x z
            (D.configurationClass X x z (c.represent ⟨b,hb,hz⟩)))
    (hunary : ∀ a b, UnaryStripRealization D a b)
    (hstrip : ∀ a b (input output : D.Generators a b) (u : Strip input output), u.Nonstationary →
      (relativeClassIndex D maslov chordIndex 1 ![a,b] (unaryInputs D a b input) output
        (stripClassWithLabels D a b u) : ZMod 2) =
          endDegreeParity D ![a,b] (unaryInputs D a b input) output)
    (n : ℕ) (hn : 0 < n) (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (q : D.Moduli X x z) :
    (relativeClassIndex D maslov chordIndex n X x z (D.moduliClass X x z q) : ZMod 2) =
      endDegreeParity D X x z := by
  refine Quotient.inductionOn q ?_
  intro u
  change (relativeClassIndex D maslov chordIndex n X x z (D.configurationClass X x z u) : ZMod 2) =
    endDegreeParity D X x z
  by_cases hn₁ : n = 1
  · subst n
    obtain ⟨a, b, hr⟩ : ∃ a b, X = ![a,b] := by
      refine ⟨X 0, X 1, funext fun i ↦ ?_⟩
      fin_cases i <;> rfl
    subst X
    obtain ⟨input, hi⟩ : ∃ input : D.Generators a b, x = unaryInputs D a b input := by
      refine ⟨x 0, funext fun i ↦ ?_⟩
      fin_cases i
      rfl
    subst x
    obtain ⟨_, he⟩ := hunary a b input z
    obtain ⟨v, _, _, hclass, _⟩ := he u
    rw [hclass]
    exact hstrip a b input z v.val v.property
  · have hn₂ : 2 ≤ n := by omega
    obtain ⟨c, hc, hq⟩ := (hcharts n hn₂ X x z).2 (moduliPoint D X x z u)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hquot, _, hidx⟩ := (hcharts n hn₂ X x z).1 c hc
    obtain ⟨v, hv⟩ := hquot.2.2 u hq
    have hclass : D.configurationClass X x z u = D.configurationClass X x z (c.represent v) :=
      (congrArg (D.moduliClass X x z) hv).symm
    have hi := hidx v.val v.property.1 v.property.2
    have hp := (polygonIndex_mod_two_iff_fixed hn₂ _ hi.1.1
      (fun i ↦ D.degree (X i.castSucc) (X i.succ) (x i)) (D.degree (X 0) (X (Fin.last n)) z)).1 hi.2
    rw [hclass, ← hpolygon n hn₂ X x z c hc v.val v.property.1 v.property.2]
    exact hp

end JainFirst.Unconditional.Final.Native
