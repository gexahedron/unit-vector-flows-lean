module

public import JainFirst.NativeInterface.V2.ConsecutiveBlockClusterSmoothModel
public import JainFirst.NativeInterface.V2.ConsecutiveBlockClusterVanishing
public import JainFirst.NativeInterface.V2.TreeLimitMarkClusters
import all JainFirst.NativeInterface.V2.ConsecutiveBlockClusterSmoothModel
import all JainFirst.NativeInterface.V2.ConsecutiveBlockClusterVanishing
import all JainFirst.NativeInterface.V2.Coherence

/-! The finite mask readback of an actual tree limit with its original arity indices. -/

public noncomputable section

open Complex Filter Function Set TauCeti Topology
open scoped ContDiff Topology

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {n m : ℕ} {X : Fin (n+1) → O} {Y : Fin (m+1) → O}
  {ds : ℕ → PolygonDomain n} {d : PolygonDomain m} {φ : ℕ → DiscAutomorphism}

/-- The complete active block set and its regular projective frame, computed
from the actual component limit with the original indexing. -/
theorem exists_projectiveBlockLayout_of_componentArity
    (hm : 2 ≤ m)
    (h : ∃ (r s : ℕ) (hn : n = r+1) (hm : m = s+1),
      ∃ π : Fin (r+2) → Fin (s+2),
        V4.ComponentLimit
          (fun i ↦ X (Fin.cast (congrArg (·+1) hn.symm) i))
          (fun i ↦ Y (Fin.cast (congrArg (·+1) hm.symm) i))
          (fun k ↦ hn ▸ ds k) (hm ▸ d) φ π) :
    ∃ (e : ConsecutiveMarkBlock m ↪ ConsecutiveMarkBlock n) (u : Fin n → ℂ),
      (∀ j : Fin n, Tendsto (fun k ↦ (outputFrame d).toFun ((φ k).invFun ((ds k).puncture j.succ)))
        atTop (𝓝 (u j))) ∧
      (∀ B : ConsecutiveMarkBlock m, u (e B).first = realBoundaryPoint (finiteCoordinate d B.first)) ∧
      (∀ B : ConsecutiveMarkBlock m, (X (e B).first.castSucc, X (e B).last.succ) =
        (Y B.first.castSucc, Y B.last.succ)) ∧
      (∀ (B : ConsecutiveMarkBlock m) (w : ℂ), w ≠ (finiteCoordinate d B.first : ℂ) →
        projectiveBlockMask u (e B) w = blockMask (finiteCoordinate d) B w) ∧
      (∀ (B : ConsecutiveMarkBlock m) (w : ℂ), w ≠ (finiteCoordinate d B.first : ℂ) →
        ProjectiveBlock.radialDiff w (u (e B).first) ≠ 0 ∧ u (e B).last ≠ 1 ∧
          ∀ j, (e B).IsNeighbor j → u (e B).first ≠ u j) ∧
      ∀ (B : ConsecutiveMarkBlock n), B ∉ range e → ∀ (w : ℂ), (∀ i, w ≠ (finiteCoordinate d i : ℂ)) →
        ∀ᶠ p : (Fin n → ℂ) × ℂ in 𝓝 (u,w),
          ∀ x : Fin n → ℝ, StrictMono x → (∀ j, p.1 j = realBoundaryPoint (x j)) →
            p.2 ≠ (x B.first : ℂ) → blockMask x B p.2 = 0 := by
  obtain ⟨r,s,rfl,rfl,π,hφ⟩ := h
  have hs : 1 ≤ s := by omega
  have hφ' : V4.ComponentLimit X Y ds d φ π := by simpa only [Fin.cast_refl,id_eq] using hφ
  let u := componentProjectiveMarks d π
  let e : ConsecutiveMarkBlock (s+1) ↪ ConsecutiveMarkBlock (r+1) :=
    ⟨(componentLimit_blockLayout hs hφ').expandBlock,(componentLimit_blockLayout hs hφ').expandBlock_injective⟩
  refine ⟨e,u,?_,componentLimit_expandedBlock_first_mark hs hφ',componentLimit_expandBlock_labels hs hφ',
    componentLimit_projectiveBlockMask_eq hs hφ',componentLimit_projectiveBlockMask_guards hs hφ',?_⟩
  · intro j
    exact (DomainTree.outputFrame_toFun_continuous d).continuousAt.tendsto.comp (hφ'.2.2.1 j.succ)
  · intro B hB w hw
    exact componentLimit_unexpandedMask_eventually_eq_zero hs hφ' B hB w hw

end JainFirst.NativeInterface.V2
