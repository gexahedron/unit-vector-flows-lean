module

public import JainFirst.NativeInterface.V2.TreeMarkedParentTransport
public import JainFirst.NativeInterface.V2.AffineBodyParent
import all JainFirst.Floer.Disc
import all JainFirst.Floer.V4.Coherence
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.V2.TreeMarkedParentTransport
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-! Marked changes of representative on the limiting components preserve
the full conformal tree limit, including both uniform node limits. -/

open Filter Function Metric Set
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer DomainTree

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private theorem componentLimit_change_marked_component {O : Type} {n m : ℕ}
    {X : Fin (n+2) → O} {Y : Fin (m+2) → O} {ds : ℕ → Domain (n+1)}
    {d e : Domain (m+1)} {φ : ℕ → DiscAutomorphism} {π : Fin (n+2) → Fin (m+2)}
    (h : V4.ComponentLimit X Y ds d φ π) (f : DiscAutomorphism)
    (hP : ∀ i, f.toFun (d.puncture i) = e.puncture i)
    (hS : ∀ i, MapsTo f.invFun (e.side i) (d.side i)) :
    V4.ComponentLimit X Y ds e (fun k ↦ f.symm.trans (φ k)) π := by
  refine ⟨h.1,h.2.1,?_,?_⟩
  · intro i
    have hc : d.puncture (π i) ∈ closedDisc :=
      sphere_subset_closedBall (d.puncture_mem_discBoundary _)
    have hcl (k : ℕ) : (φ k).invFun ((ds k).puncture i) ∈ closedDisc :=
      (φ k).mapsTo_closed_inv (sphere_subset_closedBall ((ds k).puncture_mem_discBoundary i))
    have H := (f.continuous _ hc).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (h.2.2.1 i) (.of_forall hcl))
    change Tendsto (fun k ↦ f.toFun ((φ k).invFun ((ds k).puncture i))) atTop
      (𝓝 (f.toFun (d.puncture (π i)))) at H
    rw [hP] at H
    exact H
  · intro i z hz
    exact h.2.2.2 i (f.invFun z) (hS i hz)

private theorem change_component_cast {m p : ℕ} (h : m = p) {d e : Domain m}
    (f : DiscAutomorphism)
    (hp : ∀ i, f.toFun (d.puncture i) = e.puncture i)
    (hs : ∀ i, MapsTo f.invFun (e.side i) (d.side i)) :
    (∀ i, f.toFun ((h ▸ d : Domain p).puncture i) = (h ▸ e : Domain p).puncture i) ∧
    (∀ i, MapsTo f.invFun ((h ▸ e : Domain p).side i) ((h ▸ d : Domain p).side i)) := by
  cases h
  exact ⟨hp,hs⟩

private theorem change_relative_componentLimit
    {n m : ℕ} (d : Domain n) (e : Domain m)
    (f g : ℕ → DiscAutomorphism) (a b : DiscAutomorphism)
    {x : ℂ} (hx : x ∈ closedDisc)
    (hBack : MapsTo b.invFun e.surface d.surface)
    (h : ∀ K : Set ℂ, IsCompact K → K ⊆ d.surface →
      TendstoUniformlyOn (fun k z ↦ (f k).invFun ((g k).toFun z)) (fun _ ↦ x) atTop K)
    {K : Set ℂ} (hK : IsCompact K) (hKe : K ⊆ e.surface) :
    TendstoUniformlyOn
      (fun k z ↦ (a.symm.trans (f k)).invFun ((b.symm.trans (g k)).toFun z))
      (fun _ ↦ a.toFun x) atTop K := by
  have hKi : IsCompact (b.invFun '' K) :=
    hK.image_of_continuousOn (b.continuous_inv.mono fun _ hz ↦ (hKe hz).1)
  have hKd : b.invFun '' K ⊆ d.surface := by
    rintro _ ⟨z,hz,rfl⟩
    exact hBack (hKe hz)
  have hPre : K ⊆ b.invFun ⁻¹' (b.invFun '' K) := fun _ hz ↦ mem_image_of_mem b.invFun hz
  have hU := ((h _ hKi hKd).comp b.invFun).mono hPre
  have hMap : ∀ᶠ k in atTop, ∀ z ∈ K,
      (f k).invFun ((g k).toFun (b.invFun z)) ∈ closedDisc :=
    .of_forall fun k z hz ↦ (f k).mapsTo_closed_inv ((g k).mapsTo_closed (hBack (hKe hz)).1)
  exact UniformContinuousOn.comp_tendstoUniformlyOn_eventually hMap (fun _ _ ↦ hx)
    ((isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous a.continuous) hU

/-- Replace each limit component by its marked conformal representative. -/
theorem TreeConformalLimit.change_marked_components {O : Type} {n : ℕ}
    {X : Fin (n+1) → O} {ds : ℕ → Domain n} {T : DomainTree O}
    {φ : Fin (T.edges+1) → ℕ → DiscAutomorphism}
    (h : TreeConformalLimit X ds T φ) (d : ∀ v, Domain (T.arity v))
    (f : Fin (T.edges+1) → DiscAutomorphism)
    (hp : ∀ v i, (f v).toFun ((T.domain v).puncture i) = (d v).puncture i)
    (hi : ∀ v i, (f v).invFun ((d v).puncture i) = (T.domain v).puncture i)
    (hs : ∀ v i, MapsTo (f v).invFun ((d v).side i) ((T.domain v).side i)) :
    TreeConformalLimit X ds (T.withComponentDomains d) (fun v k ↦ (f v).symm.trans (φ v k)) := by
  obtain ⟨hT,hAr,hC,hE⟩ := h
  have hBack (v : Fin (T.edges+1)) : MapsTo (f v).invFun (d v).surface (T.domain v).surface :=
    (d v).mapsTo_surface_of_punctures (f v).symm (hi v)
  refine ⟨withComponentDomains_valid hT d,hAr,?_,?_⟩
  · intro v
    obtain ⟨r,s,hn,hm,π,hv⟩ := hC v
    obtain ⟨hp',hs'⟩ := change_component_cast hm (f v) (hp v) (hs v)
    exact ⟨r,s,hn,hm,π,componentLimit_change_marked_component hv (f v) hp' hs'⟩
  · intro e
    constructor
    · intro K hK hS
      have H := change_relative_componentLimit (T.domain e.succ) (d e.succ)
        (φ (T.parent e)) (φ e.succ) (f (T.parent e)) (f e.succ)
        (sphere_subset_closedBall ((T.domain (T.parent e)).puncture_mem_discBoundary (T.slot e).succ))
        (hBack e.succ) (hE e).1 hK hS
      rw [hp] at H
      exact H
    · intro K hK hS
      have H := change_relative_componentLimit (T.domain (T.parent e)) (d (T.parent e))
        (φ e.succ) (φ (T.parent e)) (f e.succ) (f (T.parent e))
        (sphere_subset_closedBall ((T.domain e.succ).puncture_mem_discBoundary 0))
        (hBack (T.parent e)) (hE e).2 hK hS
      rw [hp] at H
      exact H

/-- Use normalized representatives at every vertex of the same labelled
tree, and the actual ordered normalization on each component gauge. -/
theorem TreeConformalLimit.normalize_components {O : Type} {n : ℕ}
    {X : Fin (n+1) → O} {ds : ℕ → Domain n} {T : DomainTree O}
    {φ : Fin (T.edges+1) → ℕ → DiscAutomorphism}
    (h : TreeConformalLimit X ds T φ) :
    let d v := (stableNormalizedDomain (h.1.1 v) (T.domain v)).val
    TreeConformalLimit X ds (T.withComponentDomains d)
      (fun v k ↦ (stableNormalizer (h.1.1 v) (T.domain v)).symm.trans (φ v k)) := by
  dsimp only
  apply h.change_marked_components _ _
    (fun v ↦ stableNormalizer_puncture (h.1.1 v) (T.domain v))
    (fun v ↦ stableNormalizer_inv_puncture (h.1.1 v) (T.domain v))
  intro v i z hz
  rw [← stableNormalizer_image_side (h.1.1 v) (T.domain v) i] at hz
  obtain ⟨u,hu,rfl⟩ := hz
  rw [(stableNormalizer (h.1.1 v) (T.domain v)).inverse.1 ((T.domain v).side_subset_surface i hu).1]
  exact hu

end JainFirst.NativeInterface.V2
