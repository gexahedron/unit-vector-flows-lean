module

public import JainFirst.Unconditional.Gluing.CollarAcceptance
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.Unconditional.Extraction.Interface

/-!
# Gate 4 assembly with extraction for admissible sequences only

The consumed endpoint (`ConsumedCompactificationAcceptance`, `Extraction/ConsumedInterface.lean`)
does not contain the unrestricted `StableExtractionAcceptance`. Sequential compactness of the
compactified class fibre only uses extraction for **admissible** sequences (sequences in the
one-dimensional class fibre). This file restates the Gate 4 assembly accordingly (gate3b's
request):

* `AdmissibleExtraction F X x z B` — every admissible sequence has a natively convergent
  subsequence (to some full building);
* `seqCompact_of_admissibleExtraction` — the sequential compactness input of
  `FaceCollars.exists_compactification`, with no energy bound and no unrestricted extraction;
* `gate4Accepted_of_collars_admissible` — `FaceBuildings.Gate4Accepted` from admissible extraction
  on every positive-arity class fibre, `Gate3Accepted`, `FibreConvergence` and `CollarsAt`.

Conditional adapters (as `gate4Accepted_of_collars`).
-/

@[expose] public noncomputable section

open Filter Function Set Topology TauCeti JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Gluing

open JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {μ : ∀ a, DiscClass (L a) → ℤ}

variable (D J) in
/-- **Extraction for admissible sequences.** Every sequence in the one-dimensional class-`B`
stratum has a subsequence converging natively to some full building. -/
def AdmissibleExtraction {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (B : NativeInterface.RelativeClass L) : Prop :=
  ∀ u : ℕ → D.Configurations X x z, (∀ m, u m ∈ admissible D X x z B) →
    ∃ (sub : ℕ → ℕ) (b : FullBuilding D J), StrictMono sub ∧ FullConverges D J X x z (u ∘ sub) b

/-- **Sequential compactness from admissible extraction.** As `seqCompact_of_extraction`, with
extraction only for admissible sequences and no energy bound. -/
theorem seqCompact_of_admissibleExtraction (F : FaceBuildings D J μ) {n : ℕ}
    (X : Fin (n + 1) → O) (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (B : NativeInterface.RelativeClass L)
    (hext : AdmissibleExtraction D J X x z B)
    (hexh : ∀ u b, (∀ m, u m ∈ admissible D X x z B) → FullConverges D J X x z u b →
      0 < b.out.val.edges → ∃ f, F.face n X x z f = b)
    (hfaceClass : ∀ f, (F.face n X x z f).class D J = Floer.V2.stableEndClass D J μ X x z f)
    (hclosure : ∀ u b, (∀ m, u m ∈ admissible D X x z B) → FullConverges D J X x z u b →
      b.out.val.edges = 0 → ∃ v, F.interior n X x z B v = b)
    (seq : ℕ → D.OneDimensionalPolygons X x z B) :
    ∃ (sub : ℕ → ℕ) (c : Floer.V2.StableCompactification D J μ X x z B),
      StrictMono sub ∧ nativeConv F X x z B (seq ∘ sub) c := by
  choose u hu using fun m ↦ moduliPoint_surjective X x z (seq m).val.val
  have hadm : ∀ m, u m ∈ admissible D X x z B := fun m ↦ ⟨seq m, hu m⟩
  obtain ⟨sub, b, hsub, hconv⟩ := hext u hadm
  have hadm' : ∀ m, (u ∘ sub) m ∈ admissible D X x z B := fun m ↦ hadm (sub m)
  rcases Nat.eq_zero_or_pos b.out.val.edges with h0 | hpos
  · obtain ⟨v, hv⟩ := hclosure _ b hadm' hconv h0
    exact ⟨sub, Sum.inl v, hsub, u ∘ sub, fun m ↦ hu (sub m), by
      change FullConverges D J X x z (u ∘ sub) (F.interior n X x z B v)
      rw [hv]
      exact hconv⟩
  · obtain ⟨f, hf⟩ := hexh _ b hadm' hconv hpos
    have hcl : Floer.V2.stableEndClass D J μ X x z f = B := by
      rw [← hfaceClass f, hf]
      exact class_eq_of_admissible_fullConverges D J hadm' hconv
    exact ⟨sub, Sum.inr ⟨f, hcl⟩, hsub, u ∘ sub, fun m ↦ hu (sub m), by
      change FullConverges D J X x z (u ∘ sub) (F.face n X x z f)
      rw [hf]
      exact hconv⟩

/-- **G4-B with admissible extraction.** Collars on every positive-arity class fibre, the Gate 3
fibre inputs, `Gate3Accepted` and extraction for admissible sequences give
`FaceBuildings.Gate4Accepted`. Conditional: `CollarsAt`, `FibreConvergence` and
`AdmissibleExtraction` remain inputs. -/
theorem gate4Accepted_of_collars_admissible (F : FaceBuildings D J μ)
    (hE : ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))) (B : NativeInterface.RelativeClass L),
      AdmissibleExtraction D J X x z B)
    (h3 : F.Gate3Accepted)
    (hfib : ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))) (B : NativeInterface.RelativeClass L),
      FibreConvergence F X x z B)
    (hcol : ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))) (B : NativeInterface.RelativeClass L),
      CollarsAt F X x z B) :
    F.Gate4Accepted := by
  intro n hn X x z B
  obtain ⟨κ, hκ⟩ := hcol n hn X x z B
  obtain ⟨_hfin, _hlin, hint, huniq, -, hclosure⟩ := hfib n hn X x z B
  obtain ⟨-, -, hfaceClass, -, -, hexh⟩ := h3 n hn X x z B
  refine ⟨exists_admissible_limit_of_collars F X x z B κ hκ, ?_⟩
  exact κ.exists_compactification (nativeConv F X x z B)
    (fun v ↦ exists_isOpenEmbedding_real_of_locallyReal v) hint hκ huniq
    (seqCompact_of_admissibleExtraction F X x z B (hE n hn X x z B) hexh hfaceClass hclosure)

end JainFirst.Unconditional.Gluing
