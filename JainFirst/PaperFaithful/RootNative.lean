module

public import JainFirst.PaperFaithful.ClassesAssembly
public import JainFirst.NativeInterface.V2.Boundary
import all JainFirst.PaperFaithful.ClassesNative
import all JainFirst.NativeInterface.V2.Boundary

/-!
# Full-building compactifications in the counted root

This adapter concerns CE04--CE06. It uses fixed native full-building convergence
and preserves every bubble until boundary exhaustion has been accepted. It derives
positive rigid finiteness and the root's three literal gluing predicates.

This is the compactification part of construction, not the full `ConstructionExistence`.
Native Sobolev realization, all-index regularity, collars, marked/annular families and
source pearl/PSS realization remain separate. In particular V4's `AnalyticPremises`
is not silently identified with the stronger repaired native regularity acceptance.
-/

public noncomputable section

open CategoryTheory TauCeti
open JainFirst.Floer JainFirst.Floer.V3
open scoped ContDiff Manifold

namespace JainFirst.PaperFaithful

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2048

section General

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)
  (μ : ∀ a, DiscClass (L a) → ℤ)

/-- CE04/CE05/CE06, OPEN: full native extraction, cross-class finiteness and an
exhaustive compactification for precisely positive arities. The full-building map
has the fixed geometric convergence, class accounting and face-realization acceptance.
An arbitrary compact topology on a manufactured boundary union does not satisfy it. -/
def NativeCompactificationAcceptance : Prop :=
  (∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))),
    NativeInterface.V2.StableExtractionAcceptance D J X x z ∧
      NativeInterface.V2.FiniteRealizedClassesAcceptance D X x z) ∧
    ∃ full : ∀ n (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n)))
      (B : NativeInterface.RelativeClass L),
      V2.StableCompactification D J μ X x z B → NativeInterface.V2.FullBuilding D J,
      NativeInterface.V2.CompactificationAcceptance D J μ full

/-- CE04: finite class support and finite fibres over each class imply the actual
positive rigid finiteness used by V3/V4. No nullary finiteness is required. -/
theorem positiveRigidFiniteness_of_nativeCompactification
    (h : NativeCompactificationAcceptance D J μ) : PositiveRigidFiniteness D := by
  intro n X x z
  exact NativeInterface.V2.finite_rigid_of_finiteRealizedClasses D X x z
    (h.1 (n + 1) (Nat.succ_pos n) X x z).2

/-- CE05/CE06: the fixed full-building acceptance gives the existing retained-face
one-manifold predicate. Extra native data are forgotten only after the acceptance. -/
theorem bubbleInclusive_of_nativeCompactification
    (h : NativeCompactificationAcceptance D J μ) : V2.BubbleInclusiveGluing D J μ := by
  obtain ⟨full, hfull⟩ := h.2
  exact NativeInterface.V2.bubbleInclusive_of_compactification D J μ full hfull

end General

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (hc : G.Cubic)
  (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))

/-- CE04--CE06, OPEN: the three acceptances are on `D` and its literal source and
universal pullbacks, with exactly the already fixed Maslov functions and product J.
The graph domain is inhabited; no geometric existence is inferred from this definition. -/
@[expose] def GraphNativeCompactifications : Prop :=
  NativeCompactificationAcceptance D
      (fun _ ↦ V4.potentialProductStructure (Dart E)) (decoratedMaslov G hc) ∧
    NativeCompactificationAcceptance
      (V2.pullbackGeometry D (some : V2.Label → Option V2.Label))
      (fun _ ↦ V4.potentialProductStructure (Dart E)) (pullbackSourceMaslov G hc) ∧
    NativeCompactificationAcceptance
      (V2.pullbackGeometry D (fun _ : Unit ↦ (none : Option V2.Label)))
      (fun _ ↦ V4.potentialProductStructure (Dart E))
      (fun _ ↦ decoratedMaslov G hc none)

/-- CE05/CE06: the repaired compactification targets supply all three exact
gluing premises of the existing counted assembly, without assuming those premises. -/
theorem nativeGluingPremises_of_graphNativeCompactifications
    (h : GraphNativeCompactifications G hc D) : NativeGluingPremises G hc D :=
  ⟨bubbleInclusive_of_nativeCompactification D _ _ h.1,
    bubbleInclusive_of_nativeCompactification _ _ _ h.2.1,
    bubbleInclusive_of_nativeCompactification _ _ _ h.2.2⟩

omit [Fintype V] [Fintype E] in
/-- CE01/CE02/CE03/CE04/CE05/CE06, OPEN conditional ordinary construction.
The chart realization/regularity/index statements here are explicitly the V4 ones;
full native Sobolev/all-index realization is not claimed. The actual theta graph
prevents an empty input domain from satisfying this existence requirement. -/
def CompactifiedConstructionExistence : Prop :=
  ∀ i : ClassesInput,
    ∃ (D : FloerGeometry (form := sphereProductForm (Dart i.Edge))
        (V2.decoratedLabels i.graph))
      (_fG : ∀ X Y, Fintype (D.Generators X Y)),
      AnalyticPremises i.graph D ∧ GraphNativeCompactifications i.graph i.cubic D

omit [Fintype V] [Fintype E] in
/-- CE04/CE05/CE06: native full-building construction implies the old ordinary
analytic/gluing existence statement. All positive finiteness witnesses are derived. -/
theorem nativeConstructionExistence_of_compactified
    (h : CompactifiedConstructionExistence) : NativeConstructionExistence := by
  intro i
  obtain ⟨D, fG, hA, hN⟩ := h i
  exact ⟨D, fG,
    positiveRigidFiniteness_of_nativeCompactification D _ _ hN.1,
    positiveRigidFiniteness_of_nativeCompactification _ _ _ hN.2.1,
    positiveRigidFiniteness_of_nativeCompactification _ _ _ hN.2.2,
    hA, nativeGluingPremises_of_graphNativeCompactifications i.graph i.cubic D hN⟩

end JainFirst.PaperFaithful
