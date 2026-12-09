module

public import JainFirst.Floer.DiscAnalysis
public import JainFirst.TrineSphereHomology
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Automorphism
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Sphere

/-!
# Stable one-marked discs and Gromov convergence

The limit is a rooted tree of holomorphic discs and spheres. Nodal evaluations
agree, and constant components satisfy the usual stability inequality.
Convergence uses sphere reparametrizations, with disc automorphisms on disc
components, convergence off the nodes, and conservation of energy and class.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Function Metric Set TauCeti
open scoped BigOperators ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {L : Set M} {J : SmoothAlmostComplexStructure I M}

/-- A component of a stable disc, parametrized by the unit disc or the Riemann sphere. -/
inductive StableDiscComponent (L : Set M) (J : SmoothAlmostComplexStructure I M)
  | disc (u : HolomorphicDisc I L J)
  | sphere (u : HolomorphicSphere J)

/-- The domain of a component, viewed inside the Riemann sphere. -/
def StableDiscComponent.source (c : StableDiscComponent L J) : Set (OnePoint ℂ) :=
  match c with
  | .disc _ => (fun z : ℂ ↦ (z : OnePoint ℂ)) '' closedDisc
  | .sphere _ => univ

/-- The boundary of the component, empty for a sphere. -/
def StableDiscComponent.boundary (c : StableDiscComponent L J) : Set (OnePoint ℂ) :=
  match c with
  | .disc _ => (fun z : ℂ ↦ (z : OnePoint ℂ)) '' discBoundary
  | .sphere _ => ∅

/-- Evaluation on the component's source. Values off the source are unused. -/
def StableDiscComponent.toFun (c : StableDiscComponent L J) : OnePoint ℂ → M :=
  match c with
  | .disc u => fun z ↦ z.elim (u.val 0) u.val
  | .sphere u => u.val

/-- Boundary evaluation of a disc component lies on the Lagrangian. -/
theorem StableDiscComponent.eval_mem (c : StableDiscComponent L J) {z : OnePoint ℂ}
    (hz : z ∈ c.boundary) : c.toFun z ∈ L := by
  cases c with
  | disc u =>
    obtain ⟨w, hw, rfl⟩ := hz
    exact u.val.boundary hw
  | sphere u => exact hz.elim

/-- The symplectic area of the component in its complex orientation. -/
def StableDiscComponent.area (form : SmoothTwoForm I M) (c : StableDiscComponent L J) : ℝ :=
  match c with
  | .disc u => u.val.area form
  | .sphere u => u.area form

/-- The relative class of a component. A sphere contributes the image of its
absolute class under the relative projection. -/
def StableDiscComponent.relClass (c : StableDiscComponent L J) : DiscClass L :=
  match c with
  | .disc u => u.val.relClass
  | .sphere u =>
    let f : C(UnitSphere, M) :=
      ⟨fun x ↦ u.val (OnePoint.homeomorphSphere.symm x),
        u.property.1.continuous.comp OnePoint.homeomorphSphere.symm.continuous⟩
    (TopPair.ofSubset (X := TopCat.of M) L).singularHomologyπ (ModuleCat.of ℤ ℤ) 2
      (ContinuousMap.singularHomologyMap ℤ 2 f orientedSphereClass)

/-- A rooted tree whose non-root vertices are numbered after their parent. Each edge
has two flags, at the corresponding marked points on its two incident components. -/
structure MarkedDiscTree (L : Set M) (J : SmoothAlmostComplexStructure I M) where
  /-- The number of nodes in the tree. -/
  nodes : ℕ
  /-- The component corresponding to each vertex. -/
  component : Fin (nodes + 1) → StableDiscComponent L J
  /-- The parent of vertex `i.succ`. -/
  parent : Fin nodes → Fin (nodes + 1)
  /-- Numbering puts the parent first, and forces all vertices to connect to the root. -/
  parent_lt : ∀ i, parent i < i.succ
  /-- Each nodal flag lies on its indicated component. -/
  flag : (e : Fin nodes ⊕ Fin nodes) →
    (component (e.elim parent Fin.succ)).source
  /-- Different flags on the same component have different nodes. -/
  distinct : ∀ e f : Fin nodes ⊕ Fin nodes, e.elim parent Fin.succ = f.elim parent Fin.succ →
    (flag e : OnePoint ℂ) = flag f → e = f
  /-- A node is boundary on both components or interior on both. -/
  boundary_iff : ∀ i,
    (flag (.inl i) : OnePoint ℂ) ∈ (component (parent i)).boundary ↔
      (flag (.inr i) : OnePoint ℂ) ∈ (component i.succ).boundary
  /-- A disc child is attached by its boundary. Thus a sphere can only have sphere children. -/
  disc_attaches_at_boundary : ∀ i, (component i.succ).boundary.Nonempty →
    (flag (.inr i) : OnePoint ℂ) ∈ (component i.succ).boundary
  /-- The upward node on a sphere is taken at infinity. -/
  sphere_attaches_at_infty : ∀ i, (component i.succ).boundary = ∅ →
    (flag (.inr i) : OnePoint ℂ) = OnePoint.infty
  /-- The two evaluations at a node coincide. -/
  node_eq : ∀ i, (component (parent i)).toFun (flag (.inl i)) =
    (component i.succ).toFun (flag (.inr i))
  /-- The root is a disc. -/
  root_disc : (component 0).boundary.Nonempty
  /-- The component carrying the one boundary mark. -/
  markedVertex : Fin (nodes + 1)
  /-- The mark is on the boundary of its component. -/
  mark : (component markedVertex).boundary
  /-- The boundary mark is distinct from the nodal flags on its component. -/
  mark_distinct : ∀ e : Fin nodes ⊕ Fin nodes, e.elim parent Fin.succ = markedVertex →
    (flag e : OnePoint ℂ) ≠ mark

variable (T : MarkedDiscTree L J)

/-- Constant disc components need three weighted special points, counting
interior points twice. Constant sphere components need three special points. -/
def MarkedDiscTree.Stable : Prop := by
  classical
  exact ∀ i, (∃ x, ∀ z ∈ (T.component i).source, (T.component i).toFun z = x) →
    (3 : ℕ) ≤ (if i = T.markedVertex then 1 else 0) +
      ∑ e : Fin T.nodes ⊕ Fin T.nodes,
        if e.elim T.parent Fin.succ = i then
          if (T.component i).boundary.Nonempty ∧
            (T.flag e : OnePoint ℂ) ∉ (T.component i).boundary then 2 else 1
        else 0

/-- A stable rooted holomorphic disc with one boundary mark. -/
abbrev StableMarkedDisc (L : Set M) (J : SmoothAlmostComplexStructure I M) :=
  {T : MarkedDiscTree L J // T.Stable}

/-- The evaluation of the stable map at its boundary mark. -/
def MarkedDiscTree.eval : L :=
  ⟨(T.component T.markedVertex).toFun T.mark,
    (T.component T.markedVertex).eval_mem T.mark.property⟩

/-- The total energy of the stable map is the sum over its components. -/
def MarkedDiscTree.energy (form : SmoothTwoForm I M) : ℝ :=
  ∑ i, (T.component i).area form

/-- The total relative class of the stable disc. -/
def MarkedDiscTree.relClass : DiscClass L := ∑ i, (T.component i).relClass

/-- The affine part of the component, away from nodal flags. Every sphere has
its omitted affine point at the upward node. -/
def MarkedDiscTree.smoothLocus (i : Fin (T.nodes + 1)) : Set ℂ :=
  {z | (z : OnePoint ℂ) ∈ (T.component i).source ∧
    ∀ e : Fin T.nodes ⊕ Fin T.nodes, e.elim T.parent Fin.succ = i →
      (z : OnePoint ℂ) ≠ T.flag e}

/-- A complex automorphism of the Riemann sphere. -/
abbrev SphereAutomorphism := OnePoint ℂ ≃ₘ^∞⟮𝓘(ℂ), 𝓘(ℂ)⟯ OnePoint ℂ

/-- Gromov convergence to a stable disc with one mark. In each component the
reparametrized maps converge smoothly on compact sets off the nodes. Across a
node the coordinate changes collapse to the attachment points in the opposite
chart. The mark, total energy and integral relative class are preserved. -/
def DiscGromovConverges (form : SmoothTwoForm I M) (u : ℕ → Disc I L)
    (mark : ℕ → discBoundary) (v : StableMarkedDisc L J) : Prop :=
  let T := v.val
  let disc := (fun z : ℂ ↦ (z : OnePoint ℂ)) '' closedDisc
  let collapsesAt (r : ℕ → OnePoint ℂ → OnePoint ℂ) (p q : OnePoint ℂ) :=
    ∀ S : Set (OnePoint ℂ), IsCompact S → S ⊆ {p}ᶜ →
      ∀ U ∈ 𝓝 q, ∀ᶠ m in atTop, MapsTo (r m) S U
  ∃ r : Fin (T.nodes + 1) → ℕ → SphereAutomorphism,
    (∀ i, (T.component i).boundary.Nonempty → ∀ m,
      (r i m) '' disc = disc) ∧
    (∀ i (S : Set ℂ), IsCompact S → S ⊆ T.smoothLocus i →
      ∀ᶠ m in atTop, ∀ z ∈ S, (r i m) (z : OnePoint ℂ) ∈ disc) ∧
    (∀ i, let f : ℕ → ℂ → M := fun m z ↦ u m (((r i m) (z : OnePoint ℂ)).elim 0 id)
      let g := fun z : ℂ ↦ (T.component i).toFun (z : OnePoint ℂ)
      TendstoLocallyUniformlyOn f g atTop (T.smoothLocus i) ∧
      ∀ x (S : Set ℂ), IsCompact S →
        S ⊆ T.smoothLocus i ∩ g ⁻¹' (extChartAt I x).source → ∀ k,
        TendstoUniformlyOn
          (fun m ↦ iteratedFDerivWithin ℝ k (extChartAt I x ∘ f m) (T.smoothLocus i))
          (iteratedFDerivWithin ℝ k (extChartAt I x ∘ g) (T.smoothLocus i)) atTop S) ∧
    (∀ i, collapsesAt
      (fun m ↦ (r (T.parent i) m).symm ∘ (r i.succ m))
      (T.flag (.inr i)) (T.flag (.inl i)) ∧
      collapsesAt
        (fun m ↦ (r i.succ m).symm ∘ (r (T.parent i) m))
        (T.flag (.inl i)) (T.flag (.inr i))) ∧
    Tendsto (fun m ↦ (r T.markedVertex m).symm ((mark m : ℂ) : OnePoint ℂ))
      atTop (𝓝 T.mark.val) ∧
    Tendsto (fun m ↦ (u m).area form) atTop (𝓝 (T.energy form)) ∧
    (∀ᶠ m in atTop, (u m).relClass = T.relClass)

variable [CompactSpace M] [FiniteDimensional ℝ E] [I.Boundaryless]
  {F H' N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [CompactSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {form : SmoothTwoForm I M} (symplectic : form.IsSymplectic) {j : N → M}

/-- One-marked Lagrangian Gromov compactness, used in §4.1.
Biran–Cornea, *Quantum structures for Lagrangian submanifolds*, §3.3.
A positive lower area bound excludes unstable constant one-marked domains. -/
def MarkedDiscGromovCompactness (_hL : symplectic.isNondegenerate.IsLagrangianEmbedding I' j) :
    Prop :=
  ∀ (Jseq : ℕ → SmoothAlmostComplexStructure I M) (J₀ : SmoothAlmostComplexStructure I M),
    (∀ m, form.Compatible (Jseq m)) → form.Compatible J₀ → StructuresConverge Jseq J₀ →
    ∀ (u : (m : ℕ) → HolomorphicDisc I (range j) (Jseq m)) (mark : ℕ → discBoundary),
      (∃ a b : ℝ, 0 < a ∧ ∀ m, (u m).val.area form ∈ Icc a b) →
      ∃ (σ : ℕ → ℕ) (v : StableMarkedDisc (range j) J₀), StrictMono σ ∧
        DiscGromovConverges form (fun m ↦ (u (σ m)).val) (mark ∘ σ) v

end JainFirst.Floer
