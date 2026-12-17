module

public import JainFirst.NativeInterface.V2.AffineTreeCuts
import all JainFirst.NativeInterface.V2.AffineTreeCuts
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.EdgeContraction

/-! Exclusive inherited neighborhoods compose under the actual cut-family maps. -/

open Filter Function Metric Set
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer EdgeSetContraction

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {T : DomainTree O} {hT : T.Valid}

namespace AffineCutFamily

variable {step keep : Set (Fin T.edges)}

/-- Points owned by just this cut image within its actual contracted fibre. -/
def exclusiveImage {A : AffineContraction T hT keep} (C : AffineCutFamily A) (v : Fin (T.edges + 1)) : Set ℂ :=
  {z | z ∈ C.image v ∧ ∀ u, u ≠ v → A.contraction.vertex u = A.contraction.vertex v → z ∉ C.image u}

theorem exclusiveImage_subset_image {A : AffineContraction T hT keep} (C : AffineCutFamily A)
    (v : Fin (T.edges + 1)) : C.exclusiveImage v ⊆ C.image v := fun _ h ↦ h.1

theorem exclusiveImage_avoids {A : AffineContraction T hT keep} (C : AffineCutFamily A)
    {v u : Fin (T.edges + 1)} (hne : u ≠ v) (hfibre : A.contraction.vertex u = A.contraction.vertex v)
    {z : ℂ} (hz : z ∈ C.exclusiveImage v) : z ∉ C.image u := hz.2 u hne hfibre

theorem inv_mem_region_of_mem_image {A : AffineContraction T hT keep} (C : AffineCutFamily A)
    {v : Fin (T.edges + 1)} {z : ℂ} (hz : z ∈ C.image v) : (A.gauge v).invFun z ∈ C.region v := by
  obtain ⟨x, hx, rfl⟩ := hz
  rw [(A.gauge v).inverse.1 (C.region_subset_surface v hx).1]
  exact hx

variable {A : AffineContraction T hT step}
variable {B : AffineContraction A.contraction.tree A.contraction.valid (A.contraction.pullbackKeep keep)}

private theorem mem_trans_exclusiveImage (hsub : keep ⊆ step) (C : AffineCutFamily A) (D : AffineCutFamily B)
    (v : Fin (T.edges + 1)) {z : ℂ} (hz : z ∈ D.exclusiveImage (A.contraction.vertex v))
    (hx : (B.gauge (A.contraction.vertex v)).invFun z ∈ C.exclusiveImage v) :
    z ∈ (C.trans hsub D).exclusiveImage v := by
  let w := A.contraction.vertex v
  let g := B.gauge w
  have hz' := D.exclusiveImage_subset_image w hz
  have hU := D.inv_mem_region_of_mem_image hz'
  have hx' := C.exclusiveImage_subset_image v hx
  have hzc : z ∈ closedDisc := (D.image_subset_surface w hz').1
  refine ⟨?_, ?_⟩
  · rw [trans_image hsub C D v]
    exact ⟨_, ⟨hx', hU⟩, g.inverse.2 hzc⟩
  · intro u hne hs hu
    rw [trans_image hsub C D u] at hu
    obtain ⟨y, ⟨hyC, hyD⟩, hy⟩ := hu
    by_cases hw : A.contraction.vertex u = w
    · rw [hw] at hy
      have hyD' : y ∈ D.region w := hw ▸ hyD
      have hxy : g.invFun z = y := by
        change g.toFun y = z at hy
        rw [← hy, g.inverse.1 (D.region_subset_surface w hyD').1]
      exact C.exclusiveImage_avoids hne hw hx (hxy.symm ▸ hyC)
    · have hs' : B.contraction.vertex (A.contraction.vertex u) = B.contraction.vertex w := hs
      exact D.exclusiveImage_avoids hw hs' hz ⟨y, hyD, hy⟩

/-- Exclusivity at an intermediate puncture survives the next cut and its actual gauge. -/
theorem trans_exclusiveImage_mem_nhdsWithin (hsub : keep ⊆ step) (C : AffineCutFamily A)
    (D : AffineCutFamily B) (v : Fin (T.edges + 1)) {z : ℂ} (hz : z ∈ closedDisc)
    (hC : C.exclusiveImage v ∈ 𝓝[(A.contraction.tree.domain (A.contraction.vertex v)).surface] z)
    (hD : D.exclusiveImage (A.contraction.vertex v) ∈
      𝓝[(B.contraction.tree.domain (B.contraction.vertex (A.contraction.vertex v))).surface]
        ((B.gauge (A.contraction.vertex v)).toFun z)) :
    (C.trans hsub D).exclusiveImage v ∈
      𝓝[(B.contraction.tree.domain (B.contraction.vertex (A.contraction.vertex v))).surface]
        ((B.gauge (A.contraction.vertex v)).toFun z) := by
  let w := A.contraction.vertex v
  let g := B.gauge w
  let S := (A.contraction.tree.domain w).surface
  let R := (B.contraction.tree.domain (B.contraction.vertex w)).surface
  have hR : R ⊆ closedDisc := fun _ hy ↦ hy.1
  have hD' : ∀ᶠ y in 𝓝[R] (g.toFun z), y ∈ D.exclusiveImage w := hD
  have hf : Tendsto g.invFun (𝓝[R] (g.toFun z)) (𝓝 z) := by
    have h : Tendsto g.invFun (𝓝[R] (g.toFun z)) (𝓝 (g.invFun (g.toFun z))) :=
      ((g.continuous_inv _ (g.mapsTo_closed hz)).mono hR).tendsto
    rwa [g.inverse.1 hz] at h
  have hclose : ∀ᶠ y in 𝓝[R] (g.toFun z), g.invFun y ∈ S := hD'.mono fun _ hy ↦
    D.region_subset_surface w (D.inv_mem_region_of_mem_image (D.exclusiveImage_subset_image w hy))
  have hf' := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g.invFun hf hclose
  filter_upwards [hD', hf'.eventually hC] with y hy hx
  exact mem_trans_exclusiveImage hsub C D v hy hx

/-- The marked value of every surviving input has an exclusive punctured neighborhood. -/
def ExclusiveInputGerms {A : AffineContraction T hT keep} (C : AffineCutFamily A) : Prop :=
  ∀ x : T.KeptInput keep,
    let v := x.val.1
    C.exclusiveImage v ∈ 𝓝[(A.contraction.tree.domain (A.contraction.vertex v)).surface]
      ((A.gauge v).toFun (T.inputPoint x.val))

/-- The marked output has an exclusive punctured neighborhood in every actual fibre. -/
def ExclusiveOutputGerms {A : AffineContraction T hT keep} (C : AffineCutFamily A) : Prop :=
  ∀ w : Fin (A.contraction.tree.edges + 1),
    C.exclusiveImage (A.contraction.origin w) ∈ 𝓝[(A.contraction.tree.domain w).surface]
      ((A.contraction.tree.domain w).puncture 0)

theorem trans_exclusiveInputGerms (hsub : keep ⊆ step) (C : AffineCutFamily A) (D : AffineCutFamily B)
    (hC : C.ExclusiveInputGerms) (hD : D.ExclusiveInputGerms) : (C.trans hsub D).ExclusiveInputGerms := by
  intro x
  let U := A.contraction.tree
  let x₁ := liftKeptInput hsub x
  let x₂ := A.contraction.restrictInputMap hsub x
  let v := x.val.1
  let w := A.contraction.vertex v
  let f := (A.gauge v).toFun
  let z := T.inputPoint x.val
  have hw : x₂.val.1 = w := A.contraction.input_vertex x₁
  have hmark : f z = U.inputPoint x₂.val := A.inputPoint_eq x₁
  have hz : z ∈ closedDisc := sphere_subset_closedBall ((T.domain v).puncture_mem_discBoundary x.val.2.succ)
  have hfirst : C.exclusiveImage v ∈ 𝓝[(U.domain w).surface] (f z) := hC x₁
  have hsecond := hD x₂
  change D.exclusiveImage x₂.val.1 ∈
    𝓝[(B.contraction.tree.domain (B.contraction.vertex x₂.val.1)).surface]
      ((B.gauge x₂.val.1).toFun (U.inputPoint x₂.val)) at hsecond
  rw [← hmark, hw] at hsecond
  exact trans_exclusiveImage_mem_nhdsWithin hsub C D v ((A.gauge v).mapsTo_closed hz) hfirst hsecond

theorem trans_exclusiveOutputGerms (hsub : keep ⊆ step) (C : AffineCutFamily A) (D : AffineCutFamily B)
    (hC : C.ExclusiveOutputGerms) (hD : D.ExclusiveOutputGerms) : (C.trans hsub D).ExclusiveOutputGerms := by
  intro w
  let v := B.contraction.origin w
  let u := A.contraction.origin v
  have hv : A.contraction.vertex u = v := A.contraction.vertex_origin v
  have hw : B.contraction.vertex v = w := B.contraction.vertex_origin w
  let z := (A.contraction.tree.domain v).puncture 0
  have hz : z ∈ closedDisc := sphere_subset_closedBall ((A.contraction.tree.domain v).puncture_mem_discBoundary 0)
  have hm : (B.gauge v).toFun z = (B.contraction.tree.domain w).puncture 0 := by
    have h := B.outputPoint_eq v
    rwa [hw] at h
  have hfirst : C.exclusiveImage u ∈ 𝓝[(A.contraction.tree.domain (A.contraction.vertex u)).surface] z := by
    rw [hv]
    exact hC v
  have hsecond : D.exclusiveImage (A.contraction.vertex u) ∈
      𝓝[(B.contraction.tree.domain (B.contraction.vertex (A.contraction.vertex u))).surface]
        ((B.gauge (A.contraction.vertex u)).toFun z) := by
    rw [hv, hw, hm]
    exact hD w
  have h := trans_exclusiveImage_mem_nhdsWithin hsub C D u hz hfirst hsecond
  rw [hv, hw, hm] at h
  exact h

end AffineCutFamily
end JainFirst.NativeInterface.V2.DomainTree

