module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.BoundarySamples
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Floer.Disc

/-! A collapse between two actual bordered disc sources has its two
limiting flags on the boundary. This excludes interior disc–disc ghost
links even though the bare tree carrier admits them. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open Floer JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}

private theorem exists_sphere_boundary_other_than (q : OnePoint ℂ) :
    ∃ w : OnePoint ℂ, w ∈ discSphereBoundary ∧ w ≠ q := by
  by_cases hq : ((1 : ℂ) : OnePoint ℂ) = q
  · refine ⟨((-1 : ℂ) : OnePoint ℂ),⟨-1,by simp [discBoundary],rfl⟩,?_⟩
    intro h
    have hh := OnePoint.coe_injective (h.trans hq.symm)
    norm_num at hh
  · exact ⟨((1 : ℂ) : OnePoint ℂ),⟨1,by simp [discBoundary],rfl⟩,hq⟩

/-- Apply the actual two boundary-preserving gauges to the source singleton
away from the opposite flag. Its true collapse limit lies in the same
closed boundary. -/
private theorem collapse_flag_mem_discSphereBoundary
    (r₀ r₁ : ℕ → SphereAutomorphism)
    (h₀ : ∀ᶠ m in atTop, ∀ p : OnePoint ℂ,
      r₀ m p ∈ discSphereBoundary ↔ p ∈ discSphereBoundary)
    (h₁ : ∀ᶠ m in atTop, ∀ p : OnePoint ℂ,
      r₁ m p ∈ discSphereBoundary ↔ p ∈ discSphereBoundary)
    {p q : OnePoint ℂ}
    (h : ∀ K : Set (OnePoint ℂ), IsCompact K → K ⊆ {q}ᶜ →
      ∀ U ∈ 𝓝 p, ∀ᶠ m in atTop, MapsTo ((r₀ m).symm ∘ r₁ m) K U) :
    p ∈ discSphereBoundary := by
  obtain ⟨w,hw,hq⟩ := exists_sphere_boundary_other_than q
  have hK : ({w} : Set (OnePoint ℂ)) ⊆ {q}ᶜ := by
    intro x hx
    obtain rfl : x = w := mem_singleton_iff.1 hx
    exact hq
  have ht : Tendsto (fun m ↦ (r₀ m).symm (r₁ m w)) atTop (𝓝 p) := by
    rw [Filter.tendsto_def]
    intro U hU
    filter_upwards [h {w} isCompact_singleton hK U hU] with m hm
    exact hm (mem_singleton w)
  apply isClosed_discSphereBoundary.mem_of_tendsto ht
  filter_upwards [h₀,h₁] with m hm₀ hm₁
  apply (hm₀ ((r₀ m).symm (r₁ m w))).1
  rw [Diffeomorph.apply_symm_apply]
  exact (hm₁ w).2 hw

private theorem native_boundary_of_source_on_discSphereBoundary
    {c : BuildingComponent D J} (W : NativeBoundarySampleFamily c) {p : OnePoint ℂ}
    (hp : p ∈ c.source D J) (hb : p ∈ discSphereBoundary) :
    p ∈ c.boundary D J := by
  cases c with
  | main n X x z d u =>
    obtain ⟨w,hw,rfl⟩ := hp
    obtain ⟨w',hw',h⟩ := hb
    have hh : w' = w := OnePoint.coe_injective h
    exact ⟨w,⟨hw,hh ▸ hw'⟩,rfl⟩
  | disc a u => exact hb
  | sphere a Q s => exact False.elim (W.point_side 0)

/-- Both flags of a native node between given bordered components lie on
their exact original labelled boundaries. Each sampling family is obtained
from the actual unary main or disc component, not from an imposed gauge. -/
theorem native_bordered_node_flags_are_boundary
    {X : Fin 2 → O}
    {x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last 1))}
    {u : ℕ → D.Configurations X x z} {B : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J X x z u B)
    (e : Fin B.val.edges) {p q : OnePoint ℂ} (he : B.val.link e = .node p q)
    (W₀ : NativeBoundarySampleFamily (B.val.component (B.val.parent e)))
    (W₁ : NativeBoundarySampleFamily (B.val.component e.succ)) :
    p ∈ (B.val.component (B.val.parent e)).boundary D J ∧
      q ∈ (B.val.component e.succ).boundary D J := by
  obtain ⟨r,_,_,_,hCollapse,_,_,_,hSide,_,_,_⟩ := h
  have hr₀ := eventual_native_boundary_preservation (B.val.parent e) W₀ (hSide (B.val.parent e))
  have hr₁ := eventual_native_boundary_preservation e.succ W₁ (hSide e.succ)
  have hp : p ∈ discSphereBoundary := collapse_flag_mem_discSphereBoundary
    (r (B.val.parent e)) (r e.succ) hr₀ hr₁
    (fun K hK hq ↦ (hCollapse e p q he K hK hq).1)
  have hq : q ∈ discSphereBoundary := collapse_flag_mem_discSphereBoundary
    (r e.succ) (r (B.val.parent e)) hr₁ hr₀
    (fun K hK hp ↦ (hCollapse e p q he ∅ isCompact_empty (empty_subset _)).2 K hK hp)
  have hLink := B.property.2.1 e
  rw [he] at hLink
  exact ⟨native_boundary_of_source_on_discSphereBoundary W₀ hLink.1 hp,
    native_boundary_of_source_on_discSphereBoundary W₁ hLink.2.1 hq⟩

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.native_bordered_node_flags_are_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.native_bordered_node_flags_are_boundary
