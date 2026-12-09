module

public import JainFirst.Unconditional.Extraction.PositiveFaceBuildings
public import JainFirst.Unconditional.Extraction.Interface
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Unconditional.Extraction.Interface

/-!
# Gate 3: energy bound per class (G3-B) and sequential compactness (G3-C)

* `EnergyAreaBound D area` is the exact form of property P11 that Gate 3 consumes (owner of
  its proof for the selected geometry: gate2, package G2-A4): on every positive-arity family
  with fixed ends the physical energy is at most the area of the normalized class plus a
  constant, uniformly over all marked domains, degenerate ones included.
* `admissible_energy_le`: P11 gives one energy bound on the whole class-`B` stratum (G3-B).
* `exists_subseq_converges`: the sequential compactness that gate4's assembly consumes
  (gate4 `INTERFACE.md` §1, G3-C), derived from unrestricted extraction, P11, the exhaustion
  clause and interior closure. Lifts are the chosen representatives `orbitRep`; the original
  moduli sequence is kept, only a subsequence is taken.

Conditional results: extraction, P11, exhaustion and interior closure are hypotheses.
-/

public noncomputable section

open Filter Function Set TauCeti JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Extraction

open JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : NativeInterface.Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)

/-- P11 in the form consumed by Gate 3: energy ≤ area of the normalized class + a constant
depending only on the ends, uniformly over all domains of the arity. -/
def EnergyAreaBound (area : NativeInterface.RelativeClass L →+ ℝ) : Prop :=
  ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))),
    ∃ C : ℝ, ∀ u : D.Configurations X x z,
      u.val.2.solution.energy ≤ area (D.configurationClass X x z u) + C

variable {n : ℕ} {X : Fin (n + 1) → O}
  {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
  {z : D.Generators (X 0) (X (Fin.last n))}

/-- G3-B from P11: one energy bound on all configurations lying over the class-`B` stratum. -/
theorem admissible_energy_le {area : NativeInterface.RelativeClass L →+ ℝ}
    (h : EnergyAreaBound D area) (hn : 0 < n) (B : NativeInterface.RelativeClass L) :
    ∃ C : ℝ, ∀ u ∈ admissible D X x z B, u.val.2.solution.energy ≤ C := by
  obtain ⟨C, hC⟩ := h n hn X x z
  refine ⟨area B + C, fun u hu ↦ ?_⟩
  obtain ⟨v, hv⟩ := hu
  have hclass : D.configurationClass X x z u = B := by
    rw [← moduliClass_moduliPoint D X x z u, hv]
    exact v.val.property
  simpa [hclass] using hC u

/-- The chosen representative of a point of the one-dimensional stratum is admissible. -/
theorem orbitRep_mem_admissible {B : NativeInterface.RelativeClass L}
    (v : D.OneDimensionalPolygons X x z B) :
    orbitRep D v.val.val ∈ admissible D X x z B :=
  ⟨v, moduliPoint_orbitRep D v.val.val⟩

variable {J} (μ : ∀ a, DiscClass (L a) → ℤ)

/-- G3-C: every sequence in the one-dimensional class-`B` stratum has a subsequence whose
chosen lifts converge natively to the full building of some point of the compactification
set. Inputs: extraction, a class energy bound (G3-B), exhaustion of limits with edges by
faces of class `B`, and interior closure of edge-free limits. -/
theorem exists_subseq_converges {B : NativeInterface.RelativeClass L}
    (full : Floer.V2.StableCompactification D J μ X x z B → FullBuilding D J)
    (hE : StableExtractionAcceptance D J X x z)
    (hB : ∃ C : ℝ, ∀ u ∈ admissible D X x z B, u.val.2.solution.energy ≤ C)
    (hX : ∀ u b, (∀ m, u m ∈ admissible D X x z B) → FullConverges D J X x z u b →
      0 < b.out.val.edges → ∃ f, full (Sum.inr f) = b)
    (hIC : ∀ u b, (∀ m, u m ∈ admissible D X x z B) → FullConverges D J X x z u b →
      b.out.val.edges = 0 → ∃ v, full (Sum.inl v) = b)
    (seq : ℕ → D.OneDimensionalPolygons X x z B) :
    ∃ (sub : ℕ → ℕ) (c : Floer.V2.StableCompactification D J μ X x z B), StrictMono sub ∧
      ∃ u : ℕ → D.Configurations X x z,
        (∀ m, moduliPoint D X x z (u m) = (seq (sub m)).val.val) ∧
        FullConverges D J X x z u (full c) := by
  obtain ⟨C, hC⟩ := hB
  let w : ℕ → D.Configurations X x z := fun m ↦ orbitRep D (seq m).val.val
  have hw (m : ℕ) : w m ∈ admissible D X x z B := orbitRep_mem_admissible D (seq m)
  obtain ⟨sub, b, hsub, hconv⟩ := hE w C (fun m ↦ hC _ (hw m))
  have hws (m : ℕ) : (w ∘ sub) m ∈ admissible D X x z B := hw (sub m)
  have hlift (m : ℕ) : moduliPoint D X x z ((w ∘ sub) m) = (seq (sub m)).val.val :=
    moduliPoint_orbitRep D _
  rcases Nat.eq_zero_or_pos b.out.val.edges with h0 | hpos
  · obtain ⟨v, hv⟩ := hIC _ b hws hconv h0
    exact ⟨sub, Sum.inl v, hsub, w ∘ sub, hlift, hv ▸ hconv⟩
  · obtain ⟨f, hf⟩ := hX _ b hws hconv hpos
    exact ⟨sub, Sum.inr f, hsub, w ∘ sub, hlift, hf ▸ hconv⟩

end JainFirst.Unconditional.Extraction
