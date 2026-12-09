module

public import JainFirst.NativeInterface.V2.OneNodeRecovery
public import JainFirst.NativeInterface.V2.AffineTreePaths
import all JainFirst.NativeInterface.V2.OneNodeRecovery
import all JainFirst.NativeInterface.V2.TwoEdgeCornerRecovery
import all JainFirst.NativeInterface.V2.ComponentClusterOrder
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.Disc
import all JainFirst.StableExtraction3Automorphisms

/-!
An arbitrary marked tree witness has typed cluster maps with oriented
finite clusters. Relative collapse identifies the parent's attachment
slot for every parent mark in a nonoutput cluster of the child.
-/

open Complex Filter Function Metric Set
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

/-- A relative automorphism collapses moving boundary points away from
its inverse exceptional point. -/
theorem discAutomorphism_tendsto_away_from_boundary (f : ℕ → DiscAutomorphism) {a b : ℂ}
    (ha : ‖a‖ = 1)
    (hInv : Tendsto (fun k ↦ (f k).invFun 0) atTop (𝓝 a))
    (hTo : Tendsto (fun k ↦ (f k).toFun 0) atTop (𝓝 b))
    (z : ℕ → ℂ) (hz : ∀ k, z k ∈ closedDisc) {c : ℂ} (hc : c ≠ a)
    (hlim : Tendsto z atTop (𝓝 c)) : Tendsto (fun k ↦ (f k).toFun (z k)) atTop (𝓝 b) := by
  let R := StableExtraction.rotationDisc a ha
  let g (k : ℕ) := R.trans (f k)
  have hne : a ≠ 0 := norm_pos_iff.1 (ha ▸ one_pos)
  have hI : Tendsto (fun k ↦ (g k).invFun 0) atTop (𝓝 1) := by
    change Tendsto (fun k ↦ a⁻¹ * (f k).invFun 0) atTop (𝓝 1)
    simpa only [inv_mul_cancel₀ hne] using hInv.const_mul a⁻¹
  have hG : Tendsto (fun k ↦ (g k).toFun 0) atTop (𝓝 b) := by
    change Tendsto (fun k ↦ (f k).toFun (a * 0)) atTop (𝓝 b)
    simpa only [mul_zero] using hTo
  have hc' : R.invFun c ≠ 1 := by
    change a⁻¹ * c ≠ 1
    intro h
    have H := congrArg (a * ·) h
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul, mul_one] at H
    exact hc H
  have hZ : Tendsto (fun k ↦ R.invFun (z k)) atTop (𝓝 (R.invFun c)) := hlim.const_mul a⁻¹
  have H := discAutomorphism_tendsto_away_from_one g hI hG
    (fun k ↦ R.invFun (z k)) (fun k ↦ R.mapsTo_closed_inv (hz k)) hc' hZ
  exact H.congr fun k ↦ congrArg (f k).toFun (R.inverse.2 (hz k))

private theorem componentLimit_index_lt_of_cluster_lt {O : Type} {n m : ℕ}
    {X : Fin (n+2) → O} {Y : Fin (m+2) → O}
    {ds : ℕ → Domain (n+1)} {d : Domain (m+1)} {φ : ℕ → DiscAutomorphism}
    {π : Fin (n+2) → Fin (m+2)} (hφ : Floer.V4.ComponentLimit X Y ds d φ π)
    {i j : Fin (n+2)} (hi : π i ≠ 0) (hij : π i < π j) : i < j := by
  by_contra! h
  have hne : j ≠ i := fun he ↦ hij.ne (he ▸ rfl)
  have hji := lt_of_le_of_ne h hne
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [hφ.2.1] at hij
    exact (not_lt_of_ge (Fin.zero_le _)) hij
  have h0j : (0 : Fin (n+2)) < j := Fin.pos_iff_ne_zero.mpr hj0
  have hπ0j : π 0 ≠ π j := by
    rw [hφ.2.1]
    exact ((Fin.zero_le (π i)).trans_lt hij).ne
  have hπ0i : π 0 ≠ π i := by rwa [hφ.2.1, ne_comm]
  rcases componentLimit_cluster_cyclic X Y ds d φ π hφ h0j hji hπ0j hij.ne.symm hπ0i with h | h | h
  · exact hij.not_gt h.2
  · exact (not_lt_of_ge (Fin.zero_le _)) (hφ.2.1 ▸ h.2)
  · exact (not_lt_of_ge (Fin.zero_le _)) (hφ.2.1 ▸ h.1)

private theorem componentMarkClusters_of_cast {O : Type} {n m r s : ℕ}
    (X : Fin (n+1) → O) (Y : Fin (m+1) → O) (ds : ℕ → Domain n) (d : Domain m)
    (φ : ℕ → DiscAutomorphism) (hn : n = r+1) (hm : m = s+1)
    (π : Fin (r+2) → Fin (s+2))
    (h : Floer.V4.ComponentLimit
      (fun i ↦ X (Fin.cast (congrArg (· + 1) hn.symm) i))
      (fun i ↦ Y (Fin.cast (congrArg (· + 1) hm.symm) i))
      (fun k ↦ hn ▸ ds k) (hm ▸ d) φ π) :
    ∃ ρ : Fin (n+1) → Fin (m+1), Surjective ρ ∧ ρ 0 = 0 ∧
      (∀ i, Tendsto (fun k ↦ (φ k).invFun ((ds k).puncture i)) atTop (𝓝 (d.puncture (ρ i)))) ∧
      (∀ i j, ρ i ≠ 0 → ρ i < ρ j → i < j) := by
  subst n
  subst m
  exact ⟨π, h.1, h.2.1, h.2.2.1, fun _ _ ↦ componentLimit_index_lt_of_cluster_lt h⟩

/-- The full typed marking data of a conformal tree witness. -/
structure TreeLimitMarkClusters {O : Type} {n : ℕ} (ds : ℕ → Domain n) (T : DomainTree O)
    (φ : Fin (T.edges + 1) → ℕ → DiscAutomorphism) where
  cluster (v : Fin (T.edges + 1)) : Fin (n+1) → Fin (T.arity v+1)
  surj (v : Fin (T.edges + 1)) : Surjective (cluster v)
  output (v : Fin (T.edges + 1)) : cluster v 0 = 0
  limit (v : Fin (T.edges + 1)) (i : Fin (n+1)) :
    Tendsto (fun k ↦ (φ v k).invFun ((ds k).puncture i)) atTop (𝓝 ((T.domain v).puncture (cluster v i)))
  finite_order (v : Fin (T.edges + 1)) (i j : Fin (n+1)) :
    cluster v i ≠ 0 → cluster v i < cluster v j → i < j
  child_parent (e : Fin T.edges) (i : Fin (n+1)) :
    cluster e.succ i ≠ 0 → cluster (T.parent e) i = (T.slot e).succ

/-- Extract actual ordered cluster maps and their edge incidence from an
arbitrary marked tree limit. -/
def TreeConformalLimit.markClusters {O : Type} {n : ℕ} {X : Fin (n+1) → O}
    {ds : ℕ → Domain n} {T : DomainTree O} {φ : Fin (T.edges + 1) → ℕ → DiscAutomorphism}
    (h : TreeConformalLimit X ds T φ) : TreeLimitMarkClusters ds T φ := by
  have hC (v : Fin (T.edges+1)) :
      ∃ π : Fin (n+1) → Fin (T.arity v+1), Surjective π ∧ π 0 = 0 ∧
        (∀ i, Tendsto (fun k ↦ (φ v k).invFun ((ds k).puncture i)) atTop (𝓝 ((T.domain v).puncture (π i)))) ∧
        (∀ i j, π i ≠ 0 → π i < π j → i < j) := by
    obtain ⟨r,s,hn,hm,π,hπ⟩ := h.2.2.1 v
    exact componentMarkClusters_of_cast X (T.labels v) ds (T.domain v) (φ v) hn hm π hπ
  choose π hSurj hOutput hLimit hOrder using hC
  refine ⟨π,hSurj,hOutput,hLimit,hOrder,?_⟩
  intro e i hi
  let f (k : ℕ) := (φ e.succ k).trans (φ (T.parent e) k).symm
  let a := (T.domain e.succ).puncture 0
  let b := (T.domain (T.parent e)).puncture (T.slot e).succ
  have hA : ‖a‖ = 1 := mem_sphere_zero_iff_norm.1 ((T.domain e.succ).puncture_mem_discBoundary 0)
  have hC := h.2.2.2 e
  have hA0 : Tendsto (fun k ↦ (f k).invFun 0) atTop (𝓝 a) :=
    (hC.2 {0} isCompact_singleton (singleton_subset_iff.mpr (TwoEdgeCorner.origin_mem_surface _))).tendsto_at (mem_singleton _)
  have hB0 : Tendsto (fun k ↦ (f k).toFun 0) atTop (𝓝 b) :=
    (hC.1 {0} isCompact_singleton (singleton_subset_iff.mpr (TwoEdgeCorner.origin_mem_surface _))).tendsto_at (mem_singleton _)
  let z (k : ℕ) := (φ e.succ k).invFun ((ds k).puncture i)
  have hp (k : ℕ) : (ds k).puncture i ∈ closedDisc :=
    sphere_subset_closedBall ((ds k).puncture_mem_discBoundary i)
  have hz (k : ℕ) : z k ∈ closedDisc := (φ e.succ k).mapsTo_closed_inv (hp k)
  have hne : (T.domain e.succ).puncture (π e.succ i) ≠ a :=
    Floer.V4.polygonDomain_puncture_injective (T.domain e.succ) |>.ne hi
  have H := discAutomorphism_tendsto_away_from_boundary f hA hA0 hB0 z hz hne (hLimit e.succ i)
  have H' := H.congr fun k ↦ congrArg (φ (T.parent e) k).invFun ((φ e.succ k).inverse.2 (hp k))
  exact Floer.V4.polygonDomain_puncture_injective (T.domain (T.parent e))
    (tendsto_nhds_unique (hLimit (T.parent e) i) H')

end JainFirst.NativeInterface.V2

