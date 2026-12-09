module

public import JainFirst.Unconditional.Extraction.Interface
public import JainFirst.Unconditional.Final.DirectAnalytic
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Unconditional.Extraction.Interface
import all JainFirst.Unconditional.Final.DirectAnalytic
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.Floer.GeometricCounts

/-!
# Gate 3 / Gate 4 split of the consumed compactification acceptance

The consumed endpoint (`Final/DirectAnalytic.lean`, `Final/DirectConsumed.lean`) reads only
`Unconditional.ConsumedCompactificationAcceptance D J μ`: finite realized classes at positive
arities and the full-building compactification. `consumedCompactificationAcceptance_of_gates`
assembles it from finiteness and the two gate propositions of `Interface.lean`, without the
unrestricted extraction conjunct `PolygonExtraction`. Conditional adapter.
-/

public noncomputable section

open Function Set TauCeti JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction

open JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : NativeInterface.Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)
  (μ : ∀ a, DiscClass (L a) → ℤ)

/-- The consumed acceptance from finiteness (G3-K) and the two gate propositions. -/
theorem consumedCompactificationAcceptance_of_gates
    (hfin : ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
      (x : ∀ k : Fin n, D.Generators (X k.castSucc) (X k.succ))
      (z : D.Generators (X 0) (X (Fin.last n))), FiniteRealizedClassesAcceptance D X x z)
    (F : FaceBuildings D J μ) (h3 : F.Gate3Accepted) (h4 : F.Gate4Accepted) :
    Unconditional.ConsumedCompactificationAcceptance D J μ := by
  unfold FaceBuildings.Gate3Accepted at h3
  unfold FaceBuildings.Gate4Accepted at h4
  refine ⟨hfin, F.toFull, fullBuildingRealization D J, ?_⟩
  intro n hn X x z B
  obtain ⟨hinj, hface, hfaceClass, hint, hintClass, hexh⟩ := h3 n hn X x z B
  obtain ⟨hlimit, top, charts, hc, ht, hf, ho, hd, hb, hseq⟩ := h4 n hn X x z B
  refine ⟨hinj, ⟨hinj.comp Sum.inr_injective, fun f ↦ ⟨?_, ?_⟩, ?_⟩, ?_, fun f ↦ hface f.val,
    hint, top, charts, hc, ht, hf, ho, hd, hb, hseq⟩
  · exact out_edges_pos_of_faceRealization D J (hface f.val)
  · exact hlimit f
  · intro u b hu hb' hedges
    obtain ⟨f, hfb⟩ := hexh u b hu hb' hedges
    have hcl : Floer.V2.stableEndClass D J μ X x z f = B := by
      rw [← hfaceClass f, hfb]
      exact class_eq_of_admissible_fullConverges D J hu hb'
    exact ⟨⟨f, hcl⟩, hfb⟩
  · rintro (v | f)
    · exact hintClass v
    · exact hfaceClass f.val ▸ f.property

end JainFirst.Unconditional.Extraction
