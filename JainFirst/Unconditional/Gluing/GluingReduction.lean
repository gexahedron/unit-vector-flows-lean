module

public import JainFirst.Unconditional.Gluing.NativeConvergenceTail
public import JainFirst.Unconditional.Gluing.CoverageTopology
import all JainFirst.NativeInterface.V2.Analysis

/-!
# Gate 4: `GluingAtFace` from a glued family, Newton neighbourhoods and closeness

This file closes the topological part of the Gate 4 obligation at one face on the literal
objects (`nativeConv`, `D.OneDimensionalPolygons`, `GluingAtFace`):

* `parametrizedConverges_comp`, `fullConverges_comp`, `nativeConv_comp`: the fixed native
  convergence passes to subsequences (unconditional);
* `gluingAtFace_of_neighbourhoods`: `GluingAtFace F f` from
  - Gate 3 (items 3 and 4 of `FibreConvergence`): the interior identity and uniqueness of native
    limits;
  - Gate 4 packages 1–3: a continuous injective glued family converging to the face;
  - the Lyapunov–Schmidt neighbourhoods `N ε R` (preconnected, containing `glue R` for large `R`,
    whose points converge to the face as `ε → 0`, `R → ∞`);
  - the closeness hypothesis (gate2-close): every natively convergent sequence is eventually in
    `N ε R` for every `ε > 0` and arbitrarily large `R`.

This is an intermediate result: the glued family, its convergence, the neighbourhoods and the
closeness input are hypotheses here.
-/

@[expose] public noncomputable section

open Filter Function Set Topology TauCeti JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Gluing

open JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

/-- Uniform convergence along a filter passes to a reparametrization of the index. -/
theorem TendstoUniformlyOn.comp_tendsto_index {ι κ α β : Type*} [UniformSpace β]
    {F : ι → α → β} {f : α → β} {p : Filter ι} {s : Set α}
    (h : TendstoUniformlyOn F f p s) {φ : κ → ι} {q : Filter κ} (hφ : Tendsto φ q p) :
    TendstoUniformlyOn (fun m ↦ F (φ m)) f q s :=
  fun u hu ↦ hφ.eventually (h u hu)

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {μ : ∀ a, DiscClass (L a) → ℤ}

variable {n : ℕ} {X : Fin (n + 1) → O}
  {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
  {z : D.Generators (X 0) (X (Fin.last n))}

/-- The fixed parametrized convergence passes to subsequences. -/
theorem parametrizedConverges_comp {u : ℕ → D.Configurations X x z}
    {c : ParametrizedBuilding D J} (hc : ParametrizedConverges D J X x z u c)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : ParametrizedConverges D J X x z (u ∘ φ) c := by
  have ht : Tendsto φ atTop atTop := hφ.tendsto_atTop
  obtain ⟨r, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hc
  refine ⟨fun v m ↦ r v (φ m), fun v ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ K hK hσ y hy k
    exact TendstoUniformlyOn.comp_tendsto_index (h1 v σ K hK hσ y hy k) ht
  · intro v K hK hKs
    exact ht.eventually (h2 v K hK hKs)
  · intro v K hK hKs hnodes y hy k
    exact TendstoUniformlyOn.comp_tendsto_index (h3 v K hK hKs hnodes y hy k) ht
  · intro e p q hlink K hK hKq
    obtain ⟨hA, hB⟩ := h4 e p q hlink K hK hKq
    exact ⟨fun U hU ↦ ht.eventually (hA U hU),
      fun K' hK' hK'p U' hU' ↦ ht.eventually (hB K' hK' hK'p U' hU')⟩
  · intro v K hK hKs
    exact ht.eventually (h5 v K hK hKs)
  · intro e i j hlink
    obtain ⟨p, q, hp, hq, hA, hB⟩ := h6 e i j hlink
    exact ⟨p, q, hp, hq, fun K hK hKq U hU ↦ ht.eventually (hA K hK hKq U hU),
      fun K hK hKp U hU ↦ ht.eventually (hB K hK hKp U hU)⟩
  · obtain ⟨external, hinj, hends, hall, hpunct, hroot⟩ := h7
    exact ⟨external, hinj, hends, hall, fun i q hq ↦ (hpunct i q hq).comp ht, hroot⟩
  · intro v a K hK hKs hside
    exact ht.eventually (h8 v a K hK hKs hside)
  · intro v x K hK hKs k
    obtain ⟨hA, hB⟩ := h9 v x K hK hKs k
    exact ⟨fun w hw ↦ TendstoUniformlyOn.comp_tendsto_index (hA w hw) ht,
      TendstoUniformlyOn.comp_tendsto_index hB ht⟩
  · exact h10.comp ht
  · exact ht.eventually h11

/-- Full native convergence passes to subsequences. -/
theorem fullConverges_comp {u : ℕ → D.Configurations X x z} {b : FullBuilding D J}
    (hb : FullConverges D J X x z u b) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    FullConverges D J X x z (u ∘ φ) b := by
  obtain ⟨c, hc, hconv⟩ := hb
  exact ⟨c, hc, parametrizedConverges_comp hconv hφ⟩

variable {B : NativeInterface.RelativeClass L}

/-- The literal one-dimensional native convergence passes to subsequences. -/
theorem nativeConv_comp (F : FaceBuildings D J μ) {seq : ℕ → D.OneDimensionalPolygons X x z B}
    {c : Floer.V2.StableCompactification D J μ X x z B}
    (hc : nativeConv F X x z B seq c) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    nativeConv F X x z B (seq ∘ φ) c := by
  obtain ⟨u, hu, hconv⟩ := hc
  exact ⟨u ∘ φ, fun m ↦ hu (φ m), fullConverges_comp hconv hφ⟩

/-- **`GluingAtFace` from a glued family, Newton neighbourhoods and closeness.** Gate 3 supplies
the interior identity `hI` and uniqueness of native limits `hU` (items 3 and 4 of
`FibreConvergence`). Gate 4 supplies a glued family continuous and injective on `Ioi R₀`
converging to the face (`hconv`), preconnected neighbourhoods `N ε R ∋ glue R` (for large `R`)
whose points converge to the face as `ε → 0`, `R → ∞` (`hNGC`). The closeness input `hclose`
(gate2-close) places every natively convergent sequence eventually in `N ε R`, `R` large. -/
theorem gluingAtFace_of_neighbourhoods (F : FaceBuildings D J μ)
    (f : FacesOfClass D J μ X x z B)
    (hI : ∀ seq v, nativeConv F X x z B seq (Sum.inl v) ↔ Tendsto seq atTop (𝓝 v))
    (hU : ∀ seq c c', nativeConv F X x z B seq c → nativeConv F X x z B seq c' → c = c')
    (R₀ : ℝ) (hR₀ : 0 < R₀) (glue : ℝ → D.OneDimensionalPolygons X x z B)
    (hcont : ContinuousOn glue (Ioi R₀)) (hinj : InjOn glue (Ioi R₀))
    (hconv : ∀ R : ℕ → ℝ, (∀ m, R₀ < R m) → Tendsto R atTop atTop →
      nativeConv F X x z B (fun m ↦ glue (R m)) (Sum.inr f))
    (N : ℝ → ℝ → Set (D.OneDimensionalPolygons X x z B)) (hN : ∀ ε R, IsPreconnected (N ε R))
    (hgN : ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, glue R ∈ N ε R)
    (hNGC : ∀ (ε R : ℕ → ℝ) (y : ℕ → D.OneDimensionalPolygons X x z B), (∀ k, 0 < ε k) →
      Tendsto ε atTop (𝓝 0) → Tendsto R atTop atTop → (∀ k, y k ∈ N (ε k) (R k)) →
      nativeConv F X x z B y (Sum.inr f))
    (hclose : ∀ seq, nativeConv F X x z B seq (Sum.inr f) → ∀ ε > (0 : ℝ), ∀ R₁ : ℝ,
      ∀ᶠ m in atTop, ∃ R, R₁ < R ∧ seq m ∈ N ε R) :
    GluingAtFace F f := by
  have hsep : ∀ (seq : ℕ → D.OneDimensionalPolygons X x z B) (y : D.OneDimensionalPolygons X x z B),
      Tendsto seq atTop (𝓝 y) → ¬ nativeConv F X x z B seq (Sum.inr f) := by
    intro seq y hy hc
    exact Sum.inl_ne_inr (hU seq _ _ ((hI seq y).2 hy) hc)
  have huniq : ∀ (seq : ℕ → D.OneDimensionalPolygons X x z B)
      (y y' : D.OneDimensionalPolygons X x z B),
      Tendsto seq atTop (𝓝 y) → Tendsto seq atTop (𝓝 y') → y = y' := by
    intro seq y y' hy hy'
    exact Sum.inl_injective (hU seq _ _ ((hI seq y).2 hy) ((hI seq y').2 hy'))
  refine gluingAtFace_of_convergence_and_coverage F f R₀ hR₀ glue hcont hinj hconv ?_
  exact cover_of_preconnected_neighbourhoods (fun seq ↦ nativeConv F X x z B seq (Sum.inr f))
    (fun seq φ hφ hc ↦ nativeConv_comp F hc hφ) hsep huniq
    (fun v ↦ exists_isOpenEmbedding_real_of_locallyReal v) hcont hinj hconv N hN hgN hNGC hclose

end JainFirst.Unconditional.Gluing
