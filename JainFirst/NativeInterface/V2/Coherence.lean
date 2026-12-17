module

public import JainFirst.NativeInterface.V2.Strips
public import JainFirst.NativeInterface.Coherence
public import JainFirst.NativeInterface.Analysis

/-!
# V2 realized plumbing and regular pairs before polygon choices

V1 map: `SewingParameters`, `SewingPatch`, `SewingPositive`, `SewingNodal`,
`sewingPullback`, `SewingCompatible` are unchanged, re-exported. `Coherent`,
`CoherentDataAcceptance`, `Coherent.matchesEnds` are superseded by the realized versions
below. `CoherentRegularityAcceptance` is superseded here. V1's empty sewing atlas cannot
satisfy coverage of any nonempty stable-domain stratum. Partial corners, not only the
all-zero corner, and equality on overlaps are explicit obligations.

The domain trees below have arbitrary finite size. They concern the stable disc domain
atlas; strip levels and sphere/disc bubbles belong to the full map building carrier.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

/-- Coordinate data of a rooted stable-disc domain tree, with all nodal flags. -/
structure DomainTree (O : Type) where
  /-- Number of edges; vertices are numbered from the root. -/
  edges : ℕ
  /-- Number of inputs at every vertex. -/
  arity : Fin (edges + 1) → ℕ
  /-- Actual component conformal domains. -/
  domain : ∀ v, Domain (arity v)
  /-- Boundary labels of every component. -/
  labels : ∀ v, Fin (arity v + 1) → O
  /-- Parent of each non-root vertex. -/
  parent : Fin edges → Fin (edges + 1)
  /-- Parent input joined to the child output. -/
  slot : ∀ e, Fin (arity (parent e))

/-- Stability, rootedness, distinct nodal flags and matching ordered brane pairs. -/
def DomainTree.Valid {O : Type} (T : DomainTree O) : Prop :=
  (∀ v, 2 ≤ T.arity v) ∧ (∀ e, T.parent e < e.succ) ∧
    (∀ e f, T.parent e = T.parent f → (T.slot e).val = (T.slot f).val → e = f) ∧
    ∀ e, T.labels (T.parent e) (T.slot e).castSucc = T.labels e.succ 0 ∧
      T.labels (T.parent e) (T.slot e).succ = T.labels e.succ (Fin.last (T.arity e.succ))

/-- A patch is associated to a particular component of an actual stable-domain tree. -/
def RepresentsComponent {O : Type} {q b n m : ℕ} (C : SewingPatch O q b n m)
    (T : DomainTree O) : Prop :=
  ∃ v : Fin (T.edges + 1), ∃ h : T.arity v = m,
    ∃ p, SewingNodal p ∧ C.componentDomain p = h ▸ T.domain v ∧
    (∀ i, C.componentLabels i = T.labels v (Fin.cast (congrArg (· + 1) h.symm) i))

/-- A patch represents the specified vertex, not just some vertex of the same arity. -/
def RepresentsVertex {O : Type} {q b n m : ℕ} (C : SewingPatch O q b n m)
    (T : DomainTree O) (v : Fin (T.edges + 1)) : Prop :=
  ∃ h : T.arity v = m, ∃ p, SewingNodal p ∧
    C.componentDomain p = h ▸ T.domain v ∧
    ∀ i, C.componentLabels i = T.labels v (Fin.cast (congrArg (· + 1) h.symm) i)

/-- Coverage of every stable tree component by genuine plumbing patches.
`q` equals the number of edges. Component embeddings are smooth and injective on their
actual surfaces. Every partial corner uses the component data at that corner. -/
def PlumbingRealization {O : Type}
    (atlas : ∀ q b n m, Set (SewingPatch O q b n m)) : Prop :=
  (∀ T : DomainTree O, T.Valid → ∀ v : Fin (T.edges + 1),
    ∃ (b n : ℕ) (C : SewingPatch O T.edges b n (T.arity v)),
      C ∈ atlas T.edges b n (T.arity v) ∧
      n = (∑ w, T.arity w) - T.edges ∧ RepresentsVertex C T v) ∧
    (∀ q b n m C, C ∈ atlas q b n m → ∀ p,
      SewingPositive p → ContDiffOn ℝ ∞ (C.embed p) {z | (p, z) ∈ C.region} ∧
        InjOn (C.embed p) {z | (p, z) ∈ C.region} ∧
        {z | (p, z) ∈ C.region} ⊆ (C.componentDomain p).surface ∧
        MapsTo (C.embed p) {z | (p, z) ∈ C.region} (C.parentDomain p).surface) ∧
    (∀ q b n m C, C ∈ atlas q b n m → C.thin ⊆ C.region) ∧
    ∀ q b n m C, C ∈ atlas q b n m →
      (∀ p, SewingNodal p → ∀ z ∈ (C.componentDomain p).surface, (p, z) ∈ C.region) ∧
      IsOpen {w : {w : SewingParameters q b × ℂ |
        w.2 ∈ (C.componentDomain w.1).surface} | w.val ∈ C.region} ∧
      ContDiffOn ℝ ∞ (fun w : SewingParameters q b × ℂ ↦ C.embed w.1 w.2) C.region ∧
      (∀ i, ContDiff ℝ ∞ (fun p ↦ (C.componentDomain p).angle i)) ∧
      ∀ p, SewingPositive p → ∃ φ : Floer.DiscAutomorphism,
        EqOn (C.embed p) φ.toFun {z | (p, z) ∈ C.region}

/-- Actual coordinate overlaps are equal as maps into the common parent surface.
The transition includes gluing and component parameters, including partial corners. -/
def PlumbingOverlapRealization {O : Type}
    (atlas : ∀ q b n m, Set (SewingPatch O q b n m))
    (transition : ∀ q b n m, SewingPatch O q b n m → SewingPatch O q b n m →
      SewingParameters q b → SewingParameters q b) : Prop :=
  ∀ q b n m C C', C ∈ atlas q b n m → C' ∈ atlas q b n m →
    ∀ p p', SewingPositive p → SewingPositive p' →
      C.parentDomain p = C'.parentDomain p' →
      transition q b n m C C' p = p' ∧
      ∃ φ : Floer.DiscAutomorphism, ∀ z,
        (p, z) ∈ C.region → (p', φ.toFun z) ∈ C'.region →
          C.embed p z = C'.embed p' (φ.toFun z)

/-- Interior plumbing coordinates are genuine normalized-domain charts. Their closures
contain the declared partial corners, and every stable conformal component limit is
covered on a tail of its sequence, with the same boundary labels.

The supplied rescalings need not be the chart's chosen embeddings. Their relative
coordinate changes converge smoothly to the identity on compact subsets of the
limiting component. Requiring eventual equality would fail even for a fixed triangle
and a sequence of nonidentity rotations tending to the identity. Two-punctured strip
levels are excluded here; they belong to the full map building, not a stable disc tree. -/
def PlumbingCoordinateRealization {O : Type}
    (atlas : ∀ q b n m, Set (SewingPatch O q b n m)) : Prop :=
  (∀ q b n m C, C ∈ atlas q b n m → q + b = n - 2 ∧
    ∃ e : OpenPartialHomeomorph (SewingParameters q b) (NormalizedDomain n),
      e.source = {p | SewingPositive p} ∧ (∀ p ∈ e.source, SewingPositive p ∧
        C.parentDomain p = (e p).val) ∧
      ∀ p z, (p, z) ∈ C.region → (∀ i, 0 ≤ p.1 i) → p ∈ closure e.source) ∧
    ∀ n m, 1 ≤ n → 1 ≤ m →
      ∀ (X : Fin (n + 2) → O) (Y : Fin (m + 2) → O)
      (ds : ℕ → Domain (n + 1)) (d : Domain (m + 1))
      (φ : ℕ → Floer.DiscAutomorphism) (π : Fin (n + 2) → Fin (m + 2)),
      Floer.V4.ComponentLimit X Y ds d φ π →
      (∀ k, ds k ∈ NormalizedDomain (n + 1)) →
      ∃ (q b : ℕ) (C : SewingPatch O q b (n + 1) (m + 1))
        (params : ℕ → SewingParameters q b) (ψ : ℕ → Floer.DiscAutomorphism),
        C ∈ atlas q b (n + 1) (m + 1) ∧
        C.parentLabels = X ∧ C.componentLabels = Y ∧
        (∀ᶠ k in atTop, SewingPositive (params k) ∧ C.parentDomain (params k) = ds k) ∧
        Tendsto (fun k ↦ C.componentDomain (params k)) atTop (𝓝 d) ∧
        ∀ K : Set ℂ, IsCompact K → K ⊆ d.surface →
          (∀ᶠ k in atTop, ∀ z ∈ K,
            (params k, z) ∈ C.region ∧ C.embed (params k) z = (ψ k).toFun z) ∧
          ∀ r : ℕ, TendstoUniformlyOn
            (fun k ↦ iteratedFDerivWithin ℝ r
              ((φ k).invFun ∘ (ψ k).toFun) d.surface)
            (iteratedFDerivWithin ℝ r (id : ℂ → ℂ) d.surface) atTop K

/-- Actual full conformal tree convergence. Native component limits prevent unused
punctures; both node-coordinate changes collapse at the specified parent slot and child
output. The same parent sequence and all tree components occur in one predicate. -/
def TreeConformalLimit {O : Type} {n : ℕ} (X : Fin (n + 1) → O)
    (ds : ℕ → Domain n) (T : DomainTree O)
    (φ : Fin (T.edges + 1) → ℕ → Floer.DiscAutomorphism) : Prop :=
  T.Valid ∧ n = (∑ v, T.arity v) - T.edges ∧
    (∀ v, ∃ (r s : ℕ) (hn : n = r + 1) (hm : T.arity v = s + 1),
      ∃ π : Fin (r + 2) → Fin (s + 2),
        Floer.V4.ComponentLimit
          (fun i ↦ X (Fin.cast (congrArg (· + 1) hn.symm) i))
          (fun i ↦ T.labels v (Fin.cast (congrArg (· + 1) hm.symm) i))
          (fun k ↦ hn ▸ ds k) (hm ▸ T.domain v) (φ v) π) ∧
    ∀ e, (∀ K : Set ℂ, IsCompact K → K ⊆ (T.domain e.succ).surface →
      TendstoUniformlyOn
        (fun k z ↦ (φ (T.parent e) k).invFun ((φ e.succ k).toFun z))
        (fun _ ↦ (T.domain (T.parent e)).puncture (T.slot e).succ) atTop K) ∧
      (∀ K : Set ℂ, IsCompact K → K ⊆ (T.domain (T.parent e)).surface →
        TendstoUniformlyOn
          (fun k z ↦ (φ e.succ k).invFun ((φ (T.parent e) k).toFun z))
          (fun _ ↦ (T.domain e.succ).puncture 0) atTop K)

/-- Full-tree coverage is one common plumbing family, with recovery of every actual
domain sequence converging to that tree. Every partial corner has the full actual tree
limit with exactly its zero gluing parameters as nodes. Empty thick regions and separate
unrelated parent families cannot satisfy this condition. -/
def TreePlumbingRealization {O : Type}
    (atlas : ∀ q b n m, Set (SewingPatch O q b n m)) : Prop :=
  ∀ T : DomainTree O, T.Valid →
    ∃ (b n : ℕ) (C : ∀ v, SewingPatch O T.edges b n (T.arity v))
      (p₀ : SewingParameters T.edges b)
      (φ : Fin (T.edges + 1) → SewingParameters T.edges b → Floer.DiscAutomorphism),
      SewingNodal p₀ ∧ n = (∑ v, T.arity v) - T.edges ∧
      (∀ v, C v ∈ atlas T.edges b n (T.arity v) ∧
        (C v).componentDomain p₀ = T.domain v ∧ (C v).componentLabels = T.labels v) ∧
      (∀ v w p, (C v).parentDomain p = (C w).parentDomain p ∧
        (C v).parentLabels = (C w).parentLabels) ∧
      (∀ v p, SewingPositive p → EqOn ((C v).embed p) (φ v p).toFun
        {z | (p, z) ∈ (C v).region}) ∧
      (∀ seq, (∀ k, SewingPositive (seq k)) → Tendsto seq atTop (𝓝 p₀) →
        TreeConformalLimit (C 0).parentLabels (fun k ↦ (C 0).parentDomain (seq k))
          T (fun v k ↦ φ v (seq k))) ∧
      (∀ ds, (∀ k, ds k ∈ NormalizedDomain n) →
        (∃ r, TreeConformalLimit (C 0).parentLabels ds T r) →
        ∃ seq, (∀ᶠ k in atTop, SewingPositive (seq k) ∧
          (C 0).parentDomain (seq k) = ds k) ∧ Tendsto seq atTop (𝓝 p₀)) ∧
      ∀ p : SewingParameters T.edges b, (∀ e, 0 ≤ p.1 e) → ∃ T' : DomainTree O,
        T'.Valid ∧ T'.edges = Nat.card {e : Fin T.edges | p.1 e = 0} ∧
        ∀ seq, (∀ k, SewingPositive (seq k)) → Tendsto seq atTop (𝓝 p) →
          ∃ r, TreeConformalLimit (C 0).parentLabels
            (fun k ↦ (C 0).parentDomain (seq k)) T' r

/-- Cross-chart and partial-corner compatibility is imposed on the actual parent-domain
coordinate changes. It includes different numbers of gluing parameters. Finite corner
points are compared whenever the same positive-domain sequence approaches both. -/
def CornerOverlapRealization {O : Type}
    (atlas : ∀ q b n m, Set (SewingPatch O q b n m))
    (transition : ∀ q b n m, SewingPatch O q b n m → SewingPatch O q b n m →
      SewingParameters q b → SewingParameters q b) : Prop :=
  (∀ q b n m (C C' : SewingPatch O q b n m),
    C ∈ atlas q b n m → C' ∈ atlas q b n m → C.parentLabels = C'.parentLabels →
    ∀ p₀ p₁ : SewingParameters q b, (∀ e, 0 ≤ p₀.1 e) → (∀ e, 0 ≤ p₁.1 e) →
      (∃ seq seq' : ℕ → SewingParameters q b,
        (∀ k, SewingPositive (seq k) ∧ SewingPositive (seq' k) ∧
        C.parentDomain (seq k) = C'.parentDomain (seq' k)) ∧
        Tendsto seq atTop (𝓝 p₀) ∧ Tendsto seq' atTop (𝓝 p₁)) →
      transition q b n m C C' p₀ = p₁ ∧
      ∃ (U : Set (SewingParameters q b)) (V : Set (SewingParameters q b)),
        p₀ ∈ U ∧ p₁ ∈ V ∧
        U ⊆ {p | ∀ e, 0 ≤ p.1 e} ∧ V ⊆ {p | ∀ e, 0 ≤ p.1 e} ∧
        IsOpen {p : {p : SewingParameters q b | ∀ e, 0 ≤ p.1 e} | p.val ∈ U} ∧
        IsOpen {p : {p : SewingParameters q b | ∀ e, 0 ≤ p.1 e} | p.val ∈ V} ∧
        ContDiffOn ℝ ∞ (transition q b n m C C') U ∧
        ContDiffOn ℝ ∞ (transition q b n m C' C) V ∧
        ∃ e : U ≃ₜ V, (∀ p, (e p).val = transition q b n m C C' p.val) ∧
          (∀ p, (e.symm p).val = transition q b n m C' C p.val)) ∧
  ∀ q b q' b' n m m' (C : SewingPatch O q b n m) (C' : SewingPatch O q' b' n m'),
    C ∈ atlas q b n m → C' ∈ atlas q' b' n m' → C.parentLabels = C'.parentLabels →
    ∃ (θ : SewingParameters q b → SewingParameters q' b')
      (ψ : SewingParameters q' b' → SewingParameters q b),
      (∀ p p', SewingPositive p → SewingPositive p' →
        C.parentDomain p = C'.parentDomain p' → θ p = p' ∧ ψ p' = p) ∧
      ∀ (p₀ : SewingParameters q b) (p₁ : SewingParameters q' b'),
        (∀ e, 0 ≤ p₀.1 e) → (∀ e, 0 ≤ p₁.1 e) →
        (∃ (seq : ℕ → SewingParameters q b) (seq' : ℕ → SewingParameters q' b'),
          (∀ k, SewingPositive (seq k) ∧ SewingPositive (seq' k) ∧
          C.parentDomain (seq k) = C'.parentDomain (seq' k)) ∧
          Tendsto seq atTop (𝓝 p₀) ∧ Tendsto seq' atTop (𝓝 p₁)) →
        ∃ (U : Set (SewingParameters q b)) (V : Set (SewingParameters q' b')),
          p₀ ∈ U ∧ p₁ ∈ V ∧
          U ⊆ {p | ∀ e, 0 ≤ p.1 e} ∧ V ⊆ {p | ∀ e, 0 ≤ p.1 e} ∧
          IsOpen {p : {p : SewingParameters q b | ∀ e, 0 ≤ p.1 e} | p.val ∈ U} ∧
          IsOpen {p : {p : SewingParameters q' b' | ∀ e, 0 ≤ p.1 e} | p.val ∈ V} ∧
          ContDiffOn ℝ ∞ θ U ∧ ContDiffOn ℝ ∞ ψ V ∧ θ p₀ = p₁ ∧
          ∃ e : U ≃ₜ V, (∀ p, (e p).val = θ p.val) ∧
            (∀ p, (e.symm p).val = ψ p.val)

/-- Empty plumbing collections fail as soon as there is one stable domain tree. -/
theorem not_plumbingRealization_empty {O : Type} (T : DomainTree O) (hT : T.Valid) :
    ¬ PlumbingRealization (O := O) (fun _ _ _ _ ↦ ∅) := by
  intro h
  obtain ⟨b, n, C, hC, _, _⟩ := h.1 T hT 0
  exact hC

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- Coherence includes the realized atlas, every overlap, and all V1 coefficient conditions. -/
def Coherent (D : Geometry (form := form) L)
    (atlas : ∀ q b n m, Set (SewingPatch O q b n m))
    (transition : ∀ q b n m, SewingPatch O q b n m → SewingPatch O q b n m →
      SewingParameters q b → SewingParameters q b)
    (J : O → SmoothAlmostComplexStructure I M) : Prop :=
  PlumbingRealization atlas ∧ PlumbingCoordinateRealization atlas ∧
    PlumbingOverlapRealization atlas transition ∧ NativeInterface.Coherent D atlas J ∧
    TreePlumbingRealization atlas ∧ CornerOverlapRealization atlas transition

/-- Regular pair data are selected first, then held fixed in every polygon choice. -/
def CoherentDataAcceptance
    (hform : form.IsNondegenerate) (branes : O → BraneData I M)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (δ : ℝ)
    (flow : O → O → ℝ → M → M)
    (gap : ∀ pair : O → O → PairData (form := form),
      ∀ a b, Chord (pair a b) (L a) (L b) → ℝ)
    (atlas : ∀ q b n m, Set (SewingPatch O q b n m))
    (transition : ∀ q b n m, SewingPatch O q b n m → SewingPatch O q b n m →
      SewingParameters q b → SewingParameters q b)
    (J : O → SmoothAlmostComplexStructure I M) : Prop :=
  AdmissibleExponent p ∧ 0 < δ ∧
  ∃ pair, (∀ a b, PairRegularityAcceptance (pair a b) hform (branes a) (branes b)
    p δ (flow a b) (gap pair a b)) ∧ ∃ D : Geometry (form := form) L,
      D.pairData = pair ∧ Coherent D atlas transition J

/-- A single realized perturbation family, frozen regular pairs, and a residual set
of choices regular at every index of every perturbed main component. Bubble regularity
is deliberately outside this quantifier. Smoothness is imposed on the actual family
coefficients, not on an unrelated collection of sections. -/
def CoherentRegularityAcceptance {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (data : P → Geometry (form := form) L) (chosen : P)
    (hform : form.IsNondegenerate) (branes : O → BraneData I M)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (δ : ℝ)
    (flow : O → O → ℝ → M → M)
    (pair : O → O → PairData (form := form))
    (gap : ∀ a b, Chord (pair a b) (L a) (L b) → ℝ)
    (actualGap : ∀ q a b, (data q).Generators a b → ℝ)
    (atlas : ∀ q b n m, Set (SewingPatch O q b n m))
    (transition : ∀ q b n m, SewingPatch O q b n m → SewingPatch O q b n m →
      SewingParameters q b → SewingParameters q b)
    (J : O → SmoothAlmostComplexStructure I M) : Prop :=
  AdmissibleExponent p ∧ 0 < δ ∧
  (∀ a b, PairRegularityAcceptance (pair a b) hform (branes a) (branes b)
    p δ (flow a b) (gap a b)) ∧
    (∀ q, (data q).pairData = pair ∧ Coherent (data q) atlas transition J) ∧
    (∀ q a b (x : (data q).Generators a b),
      ∃ y : Chord (pair a b) (L a) (L b),
        y.val = x.val ∧ actualGap q a b x = gap a b y) ∧
    (∀ n X (d : Domain n),
      ContMDiffOn ((𝓘(ℝ, P)).prod ((𝓘(ℝ, ℂ)).prod ((𝓘(ℝ, ℂ)).prod I))) 𝓘(ℝ) ∞
        (fun q ↦ NativeInterface.oneForm ((data q.1).polygonData n X d)
          q.2.1 q.2.2.1 q.2.2.2) (univ ×ˢ d.surface ×ˢ univ ×ˢ univ)) ∧
    (∀ n X (d : Domain n) (a : M), ContDiffOn ℝ ∞
      (fun q : P × ℂ × E ↦ inTangentCoordinates I I id id
        (((data q.1).polygonData n X d).complexStructure q.2.1).toEndomorphism
          a ((extChartAt I a).symm q.2.2))
      (univ ×ˢ d.surface ×ˢ (extChartAt I a).target)) ∧
    let regular := {q | ∀ n (hn : 2 ≤ n) (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, (data q).Generators (X i.castSucc) (X i.succ))
      (z : (data q).Generators (X 0) (X (Fin.last n))),
        PolygonRegularityAcceptance (data q) X x z p hn branes δ
          (Fin.cases (actualGap q _ _ z) (fun i ↦ actualGap q _ _ (x i)))}
    regular ∈ residual P ∧ chosen ∈ regular

/-- End matching remains a necessary conjunct of realized coherence. -/
theorem Coherent.matchesEnds {D : Geometry (form := form) L}
    {atlas : ∀ q b n m, Set (SewingPatch O q b n m)}
    {transition} {J : O → SmoothAlmostComplexStructure I M}
    (h : Coherent D atlas transition J) : MatchesEnds D := h.2.2.2.1.1

end JainFirst.NativeInterface.V2
