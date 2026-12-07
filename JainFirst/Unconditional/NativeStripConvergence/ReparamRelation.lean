module

public import JainFirst.NativeInterface.V2.Boundary
import all JainFirst.NativeInterface.V2.Boundary

/-!
# Lane `native_strip_convergence`, Agent R: observable reparametrizations of full buildings

`NativeInterface.V2.FullBuilding` is the quotient of parametrized full buildings by the
equivalence closure of `BuildingReparametrizes` (a rooted relabelling of the components and a
sphere automorphism on each component matching sources, maps, sides, ends, end points,
one-forms, structures, links, energy and class).

This file records the part of a reparametrization seen by the observables of native
convergence (`source`, `map`, `side`, `ends`, `endPoint`, `parent`, `link`, energy and class):
`ReparamData b c` consists of a vertex bijection fixing the root, the induced edge bijection,
and a sphere automorphism on each component. It is produced from every generating
`BuildingReparametrizes`, it is reflexive, symmetric and transitive, and therefore it relates
any two representatives of one class of `FullBuilding` (`nonempty_reparamData_of_eqvGen`).
The one-form and structure clauses are not recorded (they are not needed to transport the
gauges; their inversion would need the chain rule at points sent to infinity).
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology JainFirst.Floer
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeStripConvergence

open JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- A link transported by the reparametrizations of its parent and child components. -/
def linkMap (σp σs : OnePoint ℂ → OnePoint ℂ) : BuildingLink → BuildingLink
  | .node p q => .node (σp p) (σs q)
  | .breaking k l => .breaking k l

theorem linkMap_comp (σp σs τp τs : OnePoint ℂ → OnePoint ℂ) (l : BuildingLink) :
    linkMap σp σs (linkMap τp τs l) = linkMap (σp ∘ τp) (σs ∘ τs) l := by
  cases l <;> rfl

theorem linkMap_id (l : BuildingLink) : linkMap id id l = l := by
  cases l <;> rfl

theorem linkMap_node {σp σs : OnePoint ℂ → OnePoint ℂ} {l : BuildingLink} {p q : OnePoint ℂ}
    (h : linkMap σp σs l = .node p q) : ∃ p₀ q₀, l = .node p₀ q₀ ∧ σp p₀ = p ∧ σs q₀ = q := by
  cases l with
  | node p₀ q₀ =>
      cases h
      exact ⟨p₀, q₀, rfl, rfl, rfl⟩
  | breaking k l => cases h

theorem linkMap_breaking {σp σs : OnePoint ℂ → OnePoint ℂ} {l : BuildingLink} {k k' : ℕ}
    (h : linkMap σp σs l = .breaking k k') : l = .breaking k k' := by
  cases l with
  | node p₀ q₀ => cases h
  | breaking j j' =>
      cases h
      rfl

/-- A sphere automorphism is injective. -/
theorem sphereAutomorphism_injective (σ : SphereAutomorphism) : Injective σ := fun a b hab ↦ by
  rw [← σ.symm_apply_apply a, hab, σ.symm_apply_apply]

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : NativeInterface.Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)

/-- A component has an end point at `k` exactly when it has at least `k + 1` ends. -/
theorem endPoint_eq_none_iff (c : BuildingComponent D J) (k : ℕ) :
    c.endPoint D J k = none ↔ (c.ends D J).length ≤ k := by
  cases c with
  | main n X x z d u =>
      simp only [BuildingComponent.endPoint, BuildingComponent.ends, List.length_ofFn]
      split_ifs with h
      · simp only [false_iff, not_le]
        exact h
      · simp only [true_iff]
        omega
  | disc a u => simp [BuildingComponent.endPoint, BuildingComponent.ends]
  | sphere a Q u => simp [BuildingComponent.endPoint, BuildingComponent.ends]

/-- The point at infinity lies on no labelled boundary side. -/
theorem infty_not_mem_side (c : BuildingComponent D J) (a : O) :
    (OnePoint.infty : OnePoint ℂ) ∉ c.side D J a := by
  intro h
  cases c with
  | main n X x z d u =>
      obtain ⟨w, -, hw⟩ := h
      exact OnePoint.coe_ne_infty w hw
  | disc b u =>
      simp only [BuildingComponent.side] at h
      split_ifs at h
      · obtain ⟨w, -, hw⟩ := h
        exact OnePoint.coe_ne_infty w hw
      · exact h
  | sphere b Q u => exact h

/-- The observable part of a reparametrization of parametrized full buildings: a vertex
bijection fixing the root, the induced edge bijection (compatible with children and parents),
and a sphere automorphism on each component transporting source, map, labelled sides, ends,
end points and links, with equal energy and class. -/
structure ReparamData (b c : ParametrizedBuilding D J) where
  /-- The relabelling of the components. -/
  vertex : Fin (b.val.edges + 1) ≃ Fin (c.val.edges + 1)
  /-- The induced relabelling of the edges. -/
  edge : Fin b.val.edges ≃ Fin c.val.edges
  /-- The component reparametrizations. -/
  reparam : Fin (b.val.edges + 1) → SphereAutomorphism
  vertex_zero : vertex 0 = 0
  vertex_succ : ∀ i, vertex i.succ = (edge i).succ
  vertex_parent : ∀ i, vertex (b.val.parent i) = c.val.parent (edge i)
  source : ∀ v, (reparam v) '' (b.val.component v).source D J =
    (c.val.component (vertex v)).source D J
  map : ∀ v w, w ∈ (b.val.component v).source D J →
    (b.val.component v).map D J w = (c.val.component (vertex v)).map D J (reparam v w)
  side : ∀ v a, (reparam v) '' (b.val.component v).side D J a =
    (c.val.component (vertex v)).side D J a
  ends : ∀ v, (b.val.component v).ends D J = (c.val.component (vertex v)).ends D J
  endPoint : ∀ v k, ((b.val.component v).endPoint D J k).map (reparam v) =
    (c.val.component (vertex v)).endPoint D J k
  link : ∀ i, c.val.link (edge i) =
    linkMap (reparam (b.val.parent i)) (reparam i.succ) (b.val.link i)
  energy : b.energy D J = c.energy D J
  class_eq : b.class D J = c.class D J

variable {D J}

/-- Every generating reparametrization of full buildings gives observable data. -/
theorem nonempty_reparamData_of_buildingReparametrizes {b c : ParametrizedBuilding D J}
    (h : BuildingReparametrizes D J b c) : Nonempty (ReparamData D J b c) := by
  obtain ⟨e, r, h0, hsrc, hmap, hside, hends, hend, -, hlink, hE, hC⟩ := h
  have hne (i : Fin b.val.edges) : e i.succ ≠ 0 := fun h' ↦
    Fin.succ_ne_zero i (e.injective (h'.trans h0.symm))
  have hne' (j : Fin c.val.edges) : e.symm j.succ ≠ 0 := fun h' ↦
    Fin.succ_ne_zero j (by rw [← e.apply_symm_apply j.succ, h', h0])
  let f : Fin b.val.edges ≃ Fin c.val.edges :=
    { toFun := fun i ↦ (e i.succ).pred (hne i)
      invFun := fun j ↦ (e.symm j.succ).pred (hne' j)
      left_inv := fun i ↦ by simp
      right_inv := fun j ↦ by simp }
  have hf (i : Fin b.val.edges) : e i.succ = (f i).succ :=
    (Fin.succ_pred (e i.succ) (hne i)).symm
  refine ⟨{
    vertex := e
    edge := f
    reparam := r
    vertex_zero := h0
    vertex_succ := hf
    vertex_parent := ?_
    source := hsrc
    map := hmap
    side := hside
    ends := hends
    endPoint := ?_
    link := ?_
    energy := hE
    class_eq := hC }⟩
  · intro i
    obtain ⟨j, hp, hs, -⟩ := hlink i
    obtain rfl : j = f i := Fin.succ_injective _ (hs.symm.trans (hf i))
    exact hp
  · intro v k
    cases hb : (b.val.component v).endPoint D J k with
    | some p =>
        obtain ⟨q, hq, hrq⟩ := hend v k p hb
        rw [hq, Option.map_some, hrq]
    | none =>
        rw [Option.map_none, eq_comm, endPoint_eq_none_iff, ← hends v,
          ← endPoint_eq_none_iff]
        exact hb
  · intro i
    obtain ⟨j, -, hs, hm⟩ := hlink i
    obtain rfl : j = f i := Fin.succ_injective _ (hs.symm.trans (hf i))
    revert hm
    cases b.val.link i with
    | node p q =>
        cases c.val.link (f i) with
        | node p' q' =>
            rintro ⟨rfl, rfl⟩
            rfl
        | breaking k' l' => exact False.elim
    | breaking k l =>
        cases c.val.link (f i) with
        | node p' q' => exact False.elim
        | breaking k' l' =>
            rintro ⟨rfl, rfl⟩
            rfl

variable (D J) in
/-- The identity reparametrization. -/
def ReparamData.refl (b : ParametrizedBuilding D J) : ReparamData D J b b where
  vertex := Equiv.refl _
  edge := Equiv.refl _
  reparam _ := Diffeomorph.refl 𝓘(ℂ) (OnePoint ℂ) ∞
  vertex_zero := rfl
  vertex_succ _ := rfl
  vertex_parent _ := rfl
  source _ := by simp
  map _ _ _ := rfl
  side _ _ := by simp
  ends _ := rfl
  endPoint _ _ := by simp
  link _ := by
    simp only [Diffeomorph.coe_refl, Equiv.refl_apply]
    exact (linkMap_id _).symm
  energy := rfl
  class_eq := rfl

/-- The inverse reparametrization. -/
def ReparamData.symm {b c : ParametrizedBuilding D J} (h : ReparamData D J b c) :
    ReparamData D J c b where
  vertex := h.vertex.symm
  edge := h.edge.symm
  reparam w := (h.reparam (h.vertex.symm w)).symm
  vertex_zero := by rw [Equiv.symm_apply_eq, h.vertex_zero]
  vertex_succ j := by rw [Equiv.symm_apply_eq, h.vertex_succ, Equiv.apply_symm_apply]
  vertex_parent j := by rw [Equiv.symm_apply_eq, h.vertex_parent, Equiv.apply_symm_apply]
  source w := by
    have hs := h.source (h.vertex.symm w)
    rw [Equiv.apply_symm_apply] at hs
    rw [← hs, Diffeomorph.symm_image_image]
  map w x hx := by
    have hs := h.source (h.vertex.symm w)
    rw [Equiv.apply_symm_apply] at hs
    rw [← hs] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hm := h.map (h.vertex.symm w) y hy
    rw [Equiv.apply_symm_apply] at hm
    rw [Diffeomorph.symm_apply_apply, hm]
  side w a := by
    have hs := h.side (h.vertex.symm w) a
    rw [Equiv.apply_symm_apply] at hs
    rw [← hs, Diffeomorph.symm_image_image]
  ends w := by
    have hs := h.ends (h.vertex.symm w)
    rw [Equiv.apply_symm_apply] at hs
    exact hs.symm
  endPoint w k := by
    have hs := h.endPoint (h.vertex.symm w) k
    rw [Equiv.apply_symm_apply] at hs
    rw [← hs, Option.map_map]
    have hid : (⇑(h.reparam (h.vertex.symm w)).symm ∘ ⇑(h.reparam (h.vertex.symm w))) = id :=
      funext fun x ↦ Diffeomorph.symm_apply_apply _ x
    rw [hid, Option.map_id]
    rfl
  link j := by
    have hl := h.link (h.edge.symm j)
    rw [Equiv.apply_symm_apply] at hl
    have hp : h.vertex.symm (c.val.parent j) = b.val.parent (h.edge.symm j) := by
      rw [Equiv.symm_apply_eq, h.vertex_parent, Equiv.apply_symm_apply]
    have hs : h.vertex.symm j.succ = (h.edge.symm j).succ := by
      rw [Equiv.symm_apply_eq, h.vertex_succ, Equiv.apply_symm_apply]
    rw [hp, hs, hl, linkMap_comp]
    have h1 : (⇑(h.reparam (b.val.parent (h.edge.symm j))).symm ∘
        ⇑(h.reparam (b.val.parent (h.edge.symm j)))) = id :=
      funext fun x ↦ Diffeomorph.symm_apply_apply _ x
    have h2 : (⇑(h.reparam (h.edge.symm j).succ).symm ∘ ⇑(h.reparam (h.edge.symm j).succ)) =
        id := funext fun x ↦ Diffeomorph.symm_apply_apply _ x
    rw [h1, h2, linkMap_id]
  energy := h.energy.symm
  class_eq := h.class_eq.symm

/-- The composite reparametrization. -/
def ReparamData.trans {b c d : ParametrizedBuilding D J} (h : ReparamData D J b c)
    (h' : ReparamData D J c d) : ReparamData D J b d where
  vertex := h.vertex.trans h'.vertex
  edge := h.edge.trans h'.edge
  reparam v := (h.reparam v).trans (h'.reparam (h.vertex v))
  vertex_zero := by rw [Equiv.trans_apply, h.vertex_zero, h'.vertex_zero]
  vertex_succ i := by rw [Equiv.trans_apply, h.vertex_succ, h'.vertex_succ, Equiv.trans_apply]
  vertex_parent i := by
    rw [Equiv.trans_apply, h.vertex_parent, h'.vertex_parent, Equiv.trans_apply]
  source v := by
    rw [Diffeomorph.coe_trans, Set.image_comp, h.source, h'.source, Equiv.trans_apply]
  map v w hw := by
    have hw' : h.reparam v w ∈ (c.val.component (h.vertex v)).source D J := by
      rw [← h.source]
      exact mem_image_of_mem _ hw
    rw [h.map v w hw, h'.map _ _ hw']
    rfl
  side v a := by
    rw [Diffeomorph.coe_trans, Set.image_comp, h.side, h'.side, Equiv.trans_apply]
  ends v := (h.ends v).trans (h'.ends _)
  endPoint v k := by
    rw [Diffeomorph.coe_trans, ← Option.map_map, h.endPoint, h'.endPoint, Equiv.trans_apply]
  link i := by
    rw [Equiv.trans_apply, h'.link, ← h.vertex_parent, ← h.vertex_succ, h.link, linkMap_comp,
      Diffeomorph.coe_trans, Diffeomorph.coe_trans]
  energy := h.energy.trans h'.energy
  class_eq := h.class_eq.trans h'.class_eq

/-- Any two representatives of one class of full buildings are related by observable
reparametrization data. -/
theorem nonempty_reparamData_of_eqvGen {b c : ParametrizedBuilding D J}
    (h : Relation.EqvGen (BuildingReparametrizes D J) b c) : Nonempty (ReparamData D J b c) := by
  induction h with
  | rel b c h => exact nonempty_reparamData_of_buildingReparametrizes h
  | refl b => exact ⟨ReparamData.refl D J b⟩
  | symm b c _ h => exact h.map ReparamData.symm
  | trans b c d _ _ hbc hcd => exact ⟨hbc.some.trans hcd.some⟩

/-- Two parametrized buildings with the same class in `FullBuilding` are related by observable
reparametrization data. -/
theorem nonempty_reparamData_of_mk_eq {b c : ParametrizedBuilding D J}
    (h : (Quotient.mk (buildingSetoid D J) c : FullBuilding D J) = Quotient.mk _ b) :
    Nonempty (ReparamData D J b c) :=
  nonempty_reparamData_of_eqvGen (Quotient.exact h.symm)

end JainFirst.Unconditional.NativeStripConvergence
