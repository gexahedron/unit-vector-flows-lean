module

public import JainFirst.PaperFaithful.RootNative
public import JainFirst.NativeInterface.V2.Coherence
public import JainFirst.NativeInterface.V2.Gluing
import all JainFirst.PaperFaithful.RootNative
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.V2.Gluing

/-!
# Explicitly open native realization obligations

N02--N04/N11 are stronger than the old V4 analytic clauses. They are retained
here as precise additional construction hypotheses, rather than claimed to follow
from the old root. N05 additionally requires a realized, covering plumbing atlas.
This file defines Props only and performs no native analysis.

The final conditional theorem only needs the old V4 clauses for its wiring.
These stronger hypotheses record the ledger's native realization work explicitly;
their being retained does not turn them into proved analytic results.
-/

public noncomputable section

open TauCeti Set
open JainFirst.Floer
open scoped ENNReal ContDiff Manifold

namespace JainFirst.PaperFaithful

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L)
  (J : O → SmoothAlmostComplexStructure I M) (μ : ∀ a, DiscClass (L a) → ℤ)
  (hn : NativeCompactificationAcceptance D J μ)

/-- N02/N03/N04/N11, CE02/CE03/CE06, OPEN: native completed Sobolev charts,
all-index derivative/parity realization and unique actual collars in fixed norms.
The collars are required on EVERY retained face of the SAME accepted full-building
map. Pair acceptance includes stationary strips and end spectral/decay realization;
polygon acceptance covers all native perturbed main components, not just index zero.
Analytic proofs (including right inverses, nonlinear estimates and recovery) remain open. -/
def FinalNativeAnalysis : Prop :=
  ∃ (branes : O → NativeInterface.V2.BraneData I M) (hform : form.IsNondegenerate)
    (p : ℝ≥0∞) (hp : 1 ≤ p),
    letI : Fact (1 ≤ p) := ⟨hp⟩
    ∃ (δ : ℝ) (flow : O → O → ℝ → M → M)
      (gap : ∀ a b, D.Generators a b → ℝ),
      (∀ a, (branes a).support = L a ∧ (branes a).Valid hform) ∧
      (∀ a b, NativeInterface.V2.PairRegularityAcceptance (D.pairData a b) hform
        (branes a) (branes b) p δ (flow a b) (gap a b) ∧
        NativeInterface.V2.PairIndexParityAcceptance (D.pairData a b)
          (branes a) (branes b) p δ (D.degree a b)) ∧
      (∀ n (hnn : 2 ≤ n) (X : Fin (n + 1) → O)
        (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
        (z : D.Generators (X 0) (X (Fin.last n))),
        ∃ gaps : Fin (n + 1) → ℝ,
          NativeInterface.V2.NativeRegularityAcceptance D X x z p hnn branes δ gaps) ∧
      ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
        (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
        (z : D.Generators (X 0) (X (Fin.last n))) (B : NativeInterface.RelativeClass L)
        (f : {e : NativeInterface.CodimensionOneFaces D J μ X x z //
          V2.stableEndClass D J μ X x z e = B}),
        ∃ gap : ℝ, NativeInterface.V2.NativeEndGluingAcceptance D J X x z B
          branes p δ gap (Classical.choose hn.2 n X x z B (Sum.inr f))

/-- N05, AD01, OPEN: a realized covering plumbing atlas with actual overlaps,
tree/corner coverage, fixed component equations and smooth domain dependence.
An empty set of sewing patches cannot replace this source/native obligation. -/
def FinalNativeCoherence : Prop :=
  ∃ (atlas : ∀ q b n m, Set (NativeInterface.SewingPatch O q b n m))
    (transition : ∀ q b n m,
      NativeInterface.SewingPatch O q b n m → NativeInterface.SewingPatch O q b n m →
        NativeInterface.SewingParameters q b → NativeInterface.SewingParameters q b),
    NativeInterface.V2.Coherent D atlas transition J

end JainFirst.PaperFaithful
