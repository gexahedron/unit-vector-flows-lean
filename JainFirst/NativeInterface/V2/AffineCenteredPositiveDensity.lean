module

public import JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatchGeometry
public import JainFirst.NativeInterface.V2.NormalizedArityCoordinates
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatchGeometry
import all JainFirst.NativeInterface.Coherence

/-! Positive points approach every nonnegative point inside the actual
centered region, at constant component parameters and source point. -/

open Filter Function Set Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

set_option backward.isDefEq.respectTransparency false

variable {O : Type} (T : DomainTree O) (hT : T.Valid)

theorem affineNormalizedCenteredSewingPatchWith_positive_approach
    (R : T.AffineBodyRadii hT) (hR : T.AffineBodyRadiiRegular hT R)
    (v : Fin (T.edges+1)) (p : SewingParameters T.edges T.bodyCount) (z : ℂ)
    (hp : ∀ e, 0 ≤ p.1 e) (hz : (p,z) ∈ (T.affineNormalizedCenteredSewingPatchWith hT R v).region) :
    let C := T.affineNormalizedCenteredSewingPatchWith hT R v
    ∃ seq : ℕ → SewingParameters T.edges T.bodyCount × ℂ, Tendsto seq atTop (𝓝 (p,z)) ∧
      ∀ᶠ k in atTop, seq k ∈ C.region ∧ SewingPositive (seq k).1 := by
  let C := T.affineNormalizedCenteredSewingPatchWith hT R v
  have hSrc := T.affineNormalizedCenteredSewingPatchWith_subset_source hT R v hz
  obtain ⟨ps,hps,hLimit⟩ := mem_closure_iff_seq_limit.1 (sewingNonnegative_mem_closure_positive p hp)
  let q (k : ℕ) : SewingParameters T.edges T.bodyCount := ((ps k).1,p.2)
  have hFst : Tendsto (fun k ↦ (ps k).1) atTop (𝓝 p.1) :=
    (continuous_fst.tendsto p).comp hLimit
  have hQ : Tendsto q atTop (𝓝 p) := hFst.prodMk_nhds tendsto_const_nhds
  let a : T.affineBodySource hT v := ⟨(p,z),hSrc⟩
  let aq (k : ℕ) : T.affineBodySource hT v := ⟨(q k,z),hSrc⟩
  have hA : Tendsto aq atTop (𝓝 a) := tendsto_subtype_rng.2 (hQ.prodMk_nhds tendsto_const_nhds)
  have hOpen := T.affineNormalizedCenteredSewingPatchWith_region_open hT R hR v
  have hN : {w : T.affineBodySource hT v | w.val ∈ C.region} ∈ 𝓝 a :=
    hOpen.mem_nhds (show a.val ∈ C.region from hz)
  refine ⟨fun k ↦ (q k,z),hQ.prodMk_nhds tendsto_const_nhds,?_⟩
  exact (hA.eventually hN).mono fun k hk ↦ ⟨hk,hps k⟩

end JainFirst.NativeInterface.V2.DomainTree
