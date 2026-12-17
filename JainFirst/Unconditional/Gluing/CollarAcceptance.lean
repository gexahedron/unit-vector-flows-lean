module

public import JainFirst.Unconditional.Extraction.Interface
public import JainFirst.Unconditional.Gluing.CollarGluing
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.Unconditional.Extraction.Interface

/-!
# Gate 4, package G4-B: `Gate4Accepted` from gluing collars

Gate 3 split `PaperFaithful.NativeCompactificationAcceptance` into
`Extraction.PolygonExtraction`, `FaceBuildings.Gate3Accepted` and
`FaceBuildings.Gate4Accepted` (`Unconditional/Extraction/Interface.lean`). This file reduces
`Gate4Accepted` to one analytic statement per class fibre, `CollarsAt`: a collar
`Ioo 0 ε ≃ₜ U f ⊆ OneDimensionalPolygons` at every face `f` such that native convergence to the
face building is exactly eventual entry into every collar tail (existence and surjectivity of
gluing). The topology, the half-line atlas, compactness, Hausdorffness and the boundary
identity are supplied by `FaceCollars.exists_compactification` (`CollarAssembly.lean`).

The remaining per-fibre inputs are collected in `FibreConvergence` and are Gate 3 / Gate 2
statements about the fixed native convergence: finitely many faces of the class, a Lindelöf
one-dimensional stratum, the interior identity, uniqueness of limits, a class energy bound and
interior closure of zero-edge limits. Sequential compactness is **derived** here from
`StableExtractionAcceptance` (already a conjunct of `PolygonExtraction`), the energy bound,
Gate 3's exhaustion clause and interior closure.

All theorems here are conditional adapters: `CollarsAt` and `FibreConvergence` are open.
-/

@[expose] public noncomputable section

open Filter Function Set Topology TauCeti JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.Gluing

open JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction

set_option backward.isDefEq.respectTransparency false

section General

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {μ : ∀ a, DiscClass (L a) → ℤ}

/-- The faces of class `B` on one fibre. -/
abbrev FacesOfClass {n : ℕ} (D : NativeInterface.Geometry (form := form) L)
    (J : O → SmoothAlmostComplexStructure I M) (μ : ∀ a, DiscClass (L a) → ℤ)
    (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (B : NativeInterface.RelativeClass L) :=
  {e : NativeInterface.CodimensionOneFaces D J μ X x z // Floer.V2.stableEndClass D J μ X x z e = B}

/-- The literal native convergence of a sequence of the one-dimensional stratum to a point of
the stable compactification: some lifts `FullConverges` to the assigned full building. This
is the right-hand side of the last clause of `CompactificationAcceptance`. -/
def nativeConv (F : FaceBuildings D J μ) {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (B : NativeInterface.RelativeClass L)
    (seq : ℕ → D.OneDimensionalPolygons X x z B)
    (c : Floer.V2.StableCompactification D J μ X x z B) : Prop :=
  ∃ u : ℕ → D.Configurations X x z,
    (∀ m, moduliPoint D X x z (u m) = (seq m).val.val) ∧
    FullConverges D J X x z u (F.toFull n X x z B c)

/-- **Gate 4 analytic obligation on one class fibre (open).** Collars at all faces of class
`B`, such that native convergence to the building of a face is exactly eventual entry into
every collar tail. `←`: glued solutions converge to the broken configuration; `→`: every
natively convergent sequence is eventually glued (surjectivity of gluing). -/
def CollarsAt (F : FaceBuildings D J μ) {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (B : NativeInterface.RelativeClass L) : Prop :=
  ∃ κ : FaceCollars (D.OneDimensionalPolygons X x z B) (FacesOfClass D J μ X x z B),
    ∀ seq f, nativeConv F X x z B seq (Sum.inr f) ↔
      ∀ δ, 0 < δ → ∀ᶠ m in atTop, seq m ∈ κ.tail f δ

/-- **Gate 4 analytic obligation in gluing-map form (open).** For every face `f` of class `B`
a gluing family `glue f R` of one-dimensional points, continuous and injective for gluing
lengths `R > R₀ f`, such that native convergence to the face building is exactly eventual
gluing with lengths tending to infinity. Openness of the gluing image and continuity of its
inverse are not required: they follow by one-dimensional invariance of domain. -/
def GluingAt (F : FaceBuildings D J μ) {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (B : NativeInterface.RelativeClass L) : Prop :=
  ∃ (R₀ : FacesOfClass D J μ X x z B → ℝ)
    (glue : FacesOfClass D J μ X x z B → ℝ → D.OneDimensionalPolygons X x z B),
    (∀ f, 0 < R₀ f) ∧ (∀ f, ContinuousOn (glue f) (Ioi (R₀ f))) ∧
    (∀ f, InjOn (glue f) (Ioi (R₀ f))) ∧
    ∀ seq f, nativeConv F X x z B seq (Sum.inr f) ↔
      ∀ R₁ : ℝ, ∀ᶠ m in atTop, ∃ R, R₀ f < R ∧ R₁ < R ∧ glue f R = seq m

/-- Continuous injective gluing families with the convergence identity are collars. -/
theorem collarsAt_of_gluingAt (F : FaceBuildings D J μ) {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (B : NativeInterface.RelativeClass L)
    (h : GluingAt F X x z B) : CollarsAt F X x z B := by
  obtain ⟨R₀, glue, hR₀, hcont, hinj, hconv⟩ := h
  have hloc : ∀ v : D.OneDimensionalPolygons X x z B, ∃ W, IsOpen W ∧ v ∈ W ∧
      ∃ φ : W → ℝ, IsOpenEmbedding φ := fun v ↦ exists_isOpenEmbedding_real_of_locallyReal v
  refine ⟨FaceCollars.ofGluing hloc R₀ hR₀ glue hcont hinj, fun seq f ↦ ?_⟩
  rw [hconv, FaceCollars.eventually_tail_ofGluing_iff]

/-- **Gate 3 / Gate 2 inputs on one class fibre (open).** In order: finitely many faces of
class `B` (G3-F); a Lindelöf one-dimensional stratum (O1, e.g. from second countability); the
interior identity, native convergence to an interior building is moduli convergence (G3-I);
uniqueness of native limits (G3-U); a uniform energy bound on admissible configurations of
class `B` (G3-B); interior closure, a zero-edge limit of an admissible sequence is an interior
building (G3-IC). -/
def FibreConvergence (F : FaceBuildings D J μ) {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (B : NativeInterface.RelativeClass L) : Prop :=
  Finite (FacesOfClass D J μ X x z B) ∧
  LindelofSpace (D.OneDimensionalPolygons X x z B) ∧
  (∀ seq v, nativeConv F X x z B seq (Sum.inl v) ↔ Tendsto seq atTop (𝓝 v)) ∧
  (∀ seq c c', nativeConv F X x z B seq c → nativeConv F X x z B seq c' → c = c') ∧
  (∃ bound : ℝ, ∀ u ∈ admissible D X x z B,
    (u : D.Configurations X x z).val.2.solution.energy ≤ bound) ∧
  ∀ u b, (∀ m, u m ∈ admissible D X x z B) → FullConverges D J X x z u b →
    b.out.val.edges = 0 → ∃ v, F.interior n X x z B v = b

theorem moduliPoint_surjective {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) : Surjective (moduliPoint D X x z) := by
  intro q
  obtain ⟨u, rfl⟩ := Quotient.exists_rep q
  exact ⟨u, rfl⟩

/-- Sequential compactness of the stratum up to native convergence, derived from bounded-energy
extraction, the energy bound, exhaustion (from `Gate3Accepted`) and interior closure. -/
theorem seqCompact_of_extraction (F : FaceBuildings D J μ) {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (B : NativeInterface.RelativeClass L)
    (hext : StableExtractionAcceptance D J X x z)
    (hbound : ∃ bound : ℝ, ∀ u ∈ admissible D X x z B,
      (u : D.Configurations X x z).val.2.solution.energy ≤ bound)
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
  obtain ⟨bound, hb⟩ := hbound
  obtain ⟨sub, b, hsub, hconv⟩ := hext u bound fun m ↦ hb _ (hadm m)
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

/-- Every face is a limit of the stratum once collars exist: glue with parameters tending to
zero. -/
theorem exists_admissible_limit_of_collars (F : FaceBuildings D J μ) {n : ℕ}
    (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (B : NativeInterface.RelativeClass L)
    (κ : FaceCollars (D.OneDimensionalPolygons X x z B) (FacesOfClass D J μ X x z B))
    (hκ : ∀ seq f, nativeConv F X x z B seq (Sum.inr f) ↔
      ∀ δ, 0 < δ → ∀ᶠ m in atTop, seq m ∈ κ.tail f δ)
    (f : FacesOfClass D J μ X x z B) :
    ∃ u, (∀ m, u m ∈ admissible D X x z B) ∧ FullConverges D J X x z u (F.face n X x z f.val) := by
  have hr := κ.radius_pos f
  let t : ℕ → Ioo (0 : ℝ) (κ.radius f) := fun m ↦
    ⟨κ.radius f / (m + 2), by positivity, by
      rw [div_lt_iff₀ (by positivity)]
      have : (1 : ℝ) < m + 2 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      nlinarith⟩
  let seq : ℕ → D.OneDimensionalPolygons X x z B := fun m ↦ (κ.chart f (t m) : _)
  have htail : ∀ δ, 0 < δ → ∀ᶠ m in atTop, seq m ∈ κ.tail f δ := by
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (κ.radius f / δ)
    refine eventually_atTop.2 ⟨N, fun m hm ↦ κ.chart_mem_tail (t m) ?_⟩
    change κ.radius f / (m + 2) < δ
    rw [div_lt_iff₀ (by positivity)]
    have hmN : (N : ℝ) ≤ m := by exact_mod_cast hm
    rw [div_lt_iff₀ hδ] at hN
    nlinarith
  obtain ⟨u, hu, hconv⟩ := (hκ seq f).2 htail
  exact ⟨u, fun m ↦ ⟨seq m, hu m⟩, hconv⟩

/-- **G4-B.** Collars on every positive-arity class fibre, together with the Gate 3 fibre
inputs and the extraction and exhaustion clauses, give `FaceBuildings.Gate4Accepted`.
Conditional: `CollarsAt` (Gate 4) and `FibreConvergence` (Gate 3/2) remain open. -/
theorem gate4Accepted_of_collars (F : FaceBuildings D J μ) (hE : PolygonExtraction D J)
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
  obtain ⟨hfin, hlin, hint, huniq, hbound, hclosure⟩ := hfib n hn X x z B
  obtain ⟨-, -, hfaceClass, -, -, hexh⟩ := h3 n hn X x z B
  refine ⟨exists_admissible_limit_of_collars F X x z B κ hκ, ?_⟩
  exact κ.exists_compactification (nativeConv F X x z B)
    (fun v ↦ exists_isOpenEmbedding_real_of_locallyReal v) hint hκ huniq
    (seqCompact_of_extraction F X x z B ((hE n hn X x z).1) hbound hexh hfaceClass hclosure)

/-- The consumed acceptance from extraction, Gate 3's face buildings, the Gate 3 fibre inputs
and Gate 4's collars. Conditional adapter. -/
theorem nativeCompactificationAcceptance_of_collars (F : FaceBuildings D J μ)
    (hE : PolygonExtraction D J) (h3 : F.Gate3Accepted)
    (hfib : ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))) (B : NativeInterface.RelativeClass L),
      FibreConvergence F X x z B)
    (hcol : ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))) (B : NativeInterface.RelativeClass L),
      CollarsAt F X x z B) :
    PaperFaithful.NativeCompactificationAcceptance D J μ :=
  nativeCompactificationAcceptance_of_gates hE F h3 (gate4Accepted_of_collars F hE h3 hfib hcol)

variable (D J μ) in
/-- All hypotheses of the collar route on one geometry: extraction (Gate 3), face buildings
with `Gate3Accepted` (Gate 3), the fibre inputs (Gate 3/2) and gluing families on every
positive-arity class fibre (Gate 4). -/
def CollarRoute : Prop :=
  PolygonExtraction D J ∧ ∃ F : FaceBuildings D J μ, F.Gate3Accepted ∧
    (∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))) (B : NativeInterface.RelativeClass L),
      FibreConvergence F X x z B) ∧
    ∀ n, 0 < n → ∀ (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))) (B : NativeInterface.RelativeClass L),
      GluingAt F X x z B

/-- The collar route gives the consumed acceptance. Conditional adapter. -/
theorem nativeCompactificationAcceptance_of_collarRoute (h : CollarRoute D J μ) :
    PaperFaithful.NativeCompactificationAcceptance D J μ := by
  obtain ⟨hE, F, h3, hfib, hglue⟩ := h
  exact nativeCompactificationAcceptance_of_collars F hE h3 hfib
    fun n hn X x z B ↦ collarsAt_of_gluingAt F X x z B (hglue n hn X x z B)

end General

section Graph

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (hc : G.Cubic)
  (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))

/-- **G4-B on the literal endpoint.** The collar route on the selected geometry `D`, its
literal source pullback and its literal universal pullback, with the literal product
structure and Maslov functions, gives `PaperFaithful.GraphNativeCompactifications`.
Conditional adapter: the three `CollarRoute` hypotheses are open. -/
theorem graphNativeCompactifications_of_collarRoutes
    (hD : CollarRoute D (fun _ ↦ V4.potentialProductStructure (Dart E))
      (PaperFaithful.decoratedMaslov G hc))
    (hS : CollarRoute (V2.pullbackGeometry D (some : V2.Label → Option V2.Label))
      (fun _ ↦ V4.potentialProductStructure (Dart E)) (PaperFaithful.pullbackSourceMaslov G hc))
    (hT : CollarRoute (V2.pullbackGeometry D (fun _ : Unit ↦ (none : Option V2.Label)))
      (fun _ ↦ V4.potentialProductStructure (Dart E))
      (fun _ ↦ PaperFaithful.decoratedMaslov G hc none)) :
    PaperFaithful.GraphNativeCompactifications G hc D :=
  ⟨nativeCompactificationAcceptance_of_collarRoute hD,
    nativeCompactificationAcceptance_of_collarRoute hS,
    nativeCompactificationAcceptance_of_collarRoute hT⟩

end Graph

end JainFirst.Unconditional.Gluing
