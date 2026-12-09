module

public import JainFirst.NativeInterface.Data
public import JainFirst.Floer.V2.Bubbling
public import JainFirst.Native.GluingConstantStrip
public import JainFirst.Native.GluingRecovery
import all JainFirst.Floer.PolygonGluing
import all JainFirst.Floer.V2.Bubbling

/-!
# Acceptance propositions for compactness, exhaustive boundary and gluing

The native positive-composition and stationary-disc strata are reused literally. A
Gromov convergence relation is an explicit input, to be constructed from smooth local
convergence, matching nodes, separated strip levels and bubble rescalings. Neither an
arbitrary topology on the disjoint union nor a collar onto its own image closes a card.
The topology acceptance statement must identify that topology with the fixed geometric
convergence relation. Stable extraction also records no energy loss and integral classes.

The generic stable-building parameters below are deliberately explicit. Construction of
the full building carrier (including spheres, higher discs and stabilizing constants),
its convergence relation and its reduction to the retained native faces are open tasks.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Function Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.NativeInterface

section StableExtraction

variable {S Building Class : Type} [AddCommGroup Class]

/-- Every energy-bounded fixed-class sequence has a stable subsequence, with no lost
energy and eventual equality to the sum of all component classes. `converges` must be
the fixed geometric relation, and the component lists must include every bubble. -/
def StableExtractionAcceptance (energy : S → ℝ) (classOf : S → Class)
    (componentEnergy : Building → List ℝ) (componentClass : Building → List Class)
    (converges : (ℕ → S) → Building → Prop) : Prop :=
  ∀ (u : ℕ → S) (bound : ℝ) (B : Class),
    (∀ k, energy (u k) ≤ bound) → (∀ k, classOf (u k) = B) →
    ∃ (sub : ℕ → ℕ) (b : Building), StrictMono sub ∧ converges (u ∘ sub) b ∧
      Tendsto (energy ∘ u ∘ sub) atTop (𝓝 (componentEnergy b).sum) ∧
      (componentClass b).sum = B

/-- Gromov topology is pinned by the actual sequential convergence relation. Additional
metrizability or a countable topology basis is required when recovering topology from it. -/
def GromovTopologyAcceptance [TopologicalSpace Building] (inclusion : S → Building)
    (converges : (ℕ → S) → Building → Prop) : Prop :=
  ∀ u b, Tendsto (inclusion ∘ u) atTop (𝓝 b) ↔ converges u b

/-- Reduction of the full stable-boundary list to the retained faces. This must be
proved on the full building carrier, before giving a topology to the smaller disjoint
union. It includes exclusions of higher discs, spheres and unstable residual domains. -/
def BoundaryExhaustionAcceptance {Face : Type}
    (converges : (ℕ → S) → Building → Prop) (isBoundary : Building → Prop)
    (represent : Face → Building) : Prop :=
  Function.Injective represent ∧
    (∀ f, isBoundary (represent f) ∧ ∃ u, converges u (represent f)) ∧
    ∀ u b, converges u b → isBoundary b → ∃ f, represent f = b

/-- Energy boundedness is required in the actual integer index window, rather than
only for a parity assignment. It is independent of the class of the solution. -/
def EnergyIndexBoundAcceptance (energy : S → ℝ) (index : S → ℤ)
    (lower upper : ℤ) : Prop :=
  ∃ C : ℝ, ∀ u, lower ≤ index u → index u ≤ upper → energy u ≤ C

end StableExtraction

section Collars

variable {S Building Class : Type} [TopologicalSpace S] [AddCommGroup Class]

/-- A genuine gluing collar with recovery of every nearby solution and uniqueness.
The neighbourhood trace is specified by convergence, independently of the gluing image.
The homeomorphism gives both injectivity and surjectivity; the class is exact on the collar. -/
def EndGluingAcceptance (converges : (ℕ → S) → Building → Prop)
    (classOf : S → Class) (totalClass : Building → Class) (b : Building) : Prop :=
  ∃ (ε : ℝ) (U : Set S), 0 < ε ∧ IsOpen U ∧
    (∀ u, converges u b → ∀ᶠ k in atTop, u k ∈ U) ∧
    ∃ e : (Ioo (0 : ℝ) ε) ≃ₜ U,
      (∀ t, classOf (e t).val = totalClass b) ∧
      ∀ a : ℕ → Ioo (0 : ℝ) ε,
        Tendsto (fun k ↦ (a k).val) atTop (𝓝 0) ↔
          converges (fun k ↦ (e (a k)).val) b

end Collars

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)
  (μ : ∀ a, Floer.DiscClass (L a) → ℤ)

/-- The full retained native codimension-one face list: positive compositions and, only
in arity one, a Maslov-two disc at either end of a stationary Hamiltonian chord strip. -/
abbrev CodimensionOneFaces {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) := Floer.V2.StableEnds D J μ X x z

/-- One-manifold compactification target, with exhaustive native boundary and its
fixed Gromov convergence. The existence of the convergence relation is not proved here. -/
def CompactificationAcceptance
    (converges : ∀ n (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n)))
      (B : ↥(PolygonClass (TopCat.of M) L)),
      (ℕ → D.OneDimensionalPolygons X x z B) →
        Floer.V2.StableCompactification D J μ X x z B → Prop) : Prop :=
  ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (B : ↥(PolygonClass (TopCat.of M) L)),
    let S := Floer.V2.StableCompactification D J μ X x z B
    ∃ top : TopologicalSpace S, letI := top
      ∃ charts : ChartedSpace (EuclideanHalfSpace 1) S, letI := charts
        CompactSpace S ∧ T2Space S ∧
        IsOpenEmbedding (Sum.inl : D.OneDimensionalPolygons X x z B → S) ∧
        DenseRange (Sum.inl : D.OneDimensionalPolygons X x z B → S) ∧
        (𝓡∂ 1).boundary S = range (Sum.inr :
          {e : CodimensionOneFaces D J μ X x z //
            Floer.V2.stableEndClass D J μ X x z e = B} → S) ∧
        GromovTopologyAcceptance (Sum.inl : D.OneDimensionalPolygons X x z B → S)
          (converges n X x z B)

/-- Exhaustive compactification with its geometric topology implies exactly the existing
bubble-inclusive one-manifold input. This does not prove the antecedent. -/
theorem bubbleInclusive_of_compactification
    (converges : ∀ n (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n)))
      (B : ↥(PolygonClass (TopCat.of M) L)),
      (ℕ → D.OneDimensionalPolygons X x z B) →
        Floer.V2.StableCompactification D J μ X x z B → Prop)
    (h : CompactificationAcceptance D J μ converges) : Floer.V2.BubbleInclusiveGluing D J μ := by
  intro n hn X x z B
  obtain ⟨top, charts, hc, ht, hi, hd, hb, _⟩ := h n hn X x z B
  exact ⟨top, charts, hc, ht, hi, hd, hb⟩

section ConstantStrip

variable (A : PairData (form := form)) {L₀ L₁ : Set M}
  (hA : ∀ t x, A.hamiltonian (t, x) = 0) (p : ↥(L₀ ∩ L₁))
  (J₀ : SmoothAlmostComplexStructure I M)
  (μ₀ : Floer.DiscClass L₀ → ℤ) (μ₁ : Floer.DiscClass L₁ → ℤ)

/-- Exact reuse of the native constant main strip and two labelled evaluation fibres.
This specialized carrier uses one common boundary structure; different brane structures
use `CodimensionOneFaces`, which already permits separate `J` on each label. -/
abbrev ConstantStripBubble := Native.Gluing.ConstantStripDiscFiber A hA p J₀ μ₀ μ₁

/-- Multiplicity-one smoothing of every actual constant-strip/disc configuration.
`S` is the native unparametrized strip moduli at this corner with its geometric topology. -/
def ConstantStripBubbleGluingAcceptance
    [TopologicalSpace (StripModuli (Native.Gluing.constantChord A hA p)
      (Native.Gluing.constantChord A hA p))]
    (converges :
      (ℕ → StripModuli (Native.Gluing.constantChord A hA p)
        (Native.Gluing.constantChord A hA p)) → ConstantStripBubble A hA p J₀ μ₀ μ₁ → Prop)
    {Class : Type} [AddCommGroup Class]
    (classOf : StripModuli (Native.Gluing.constantChord A hA p)
      (Native.Gluing.constantChord A hA p) → Class)
    (totalClass : ConstantStripBubble A hA p J₀ μ₀ μ₁ → Class) : Prop :=
  ∀ b, EndGluingAcceptance converges classOf totalClass b

end ConstantStrip

end JainFirst.NativeInterface
