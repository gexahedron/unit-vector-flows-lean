module

public import JainFirst.Floer.SignedSquareHomotopy
public import JainFirst.Floer.StripBreakClassConservation
import all JainFirst.Floer.SignedSquareHomotopy

/-!
# Finite sewing of compactified strip maps and longitudinal clocks

A nonempty ordered chain of continuous transverse paths is sewn by the
actual `Path.trans` construction. Side labels are retained, and the full
signed integral class is the sum of all piece classes. Sewing the source
clocks at the same time retains the uniform comparison on every piece.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Metric Set Topology
open scoped BigOperators unitInterval

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

local notation "CI" => ChordInterval

variable {A : Type} [TopologicalSpace A]

/-- Sew an actual nonempty finite chain of paths with their labelled endpoint
sequence. The result uses the original paths, not a homotopy-class representative. -/
def sewFinitePaths : (N : ℕ) → (c : Fin (N + 2) → A) →
    (∀ i : Fin (N + 1), Path (c i.castSucc) (c i.succ)) → Path (c 0) (c (Fin.last (N + 1)))
  | 0, _c, u => (u 0).cast rfl rfl
  | N + 1, c, u => (u 0).trans
      (sewFinitePaths N (fun i ↦ c i.succ) fun i ↦ (u i.succ).cast rfl rfl)

/-- Every sample of the sewn path comes from one of the original pieces.
No approximation or reparametrization of the time coordinate is made. -/
theorem sewFinitePaths_point {N : ℕ} (c : Fin (N + 2) → A)
    (u : ∀ i : Fin (N + 1), Path (c i.castSucc) (c i.succ)) (s : CI) :
    ∃ (i : Fin (N + 1)) (r : CI), sewFinitePaths N c u s = u i r := by
  induction N generalizing s with
  | zero => exact ⟨0, s, rfl⟩
  | succ N ih =>
    change ∃ i r, ((u 0).trans (sewFinitePaths N (fun j ↦ c j.succ)
      fun j ↦ (u j.succ).cast rfl rfl)) s = u i r
    simp only [Path.trans_apply]
    split_ifs
    · exact ⟨0, _, rfl⟩
    · obtain ⟨i, r, h⟩ := ih (fun j ↦ c j.succ) (fun j ↦ (u j.succ).cast rfl rfl) _
      exact ⟨i.succ, r, h⟩

/-- Two sewn paths use exactly the same piece and parameter at each sample.
This synchronizes the actual target-square chain and its source clocks. -/
theorem sewFinitePaths_point_pair {B : Type} [TopologicalSpace B] {N : ℕ}
    (a : Fin (N + 2) → A) (b : Fin (N + 2) → B)
    (u : ∀ i : Fin (N + 1), Path (a i.castSucc) (a i.succ))
    (v : ∀ i : Fin (N + 1), Path (b i.castSucc) (b i.succ)) (s : CI) :
    ∃ (i : Fin (N + 1)) (r : CI), sewFinitePaths N a u s = u i r ∧
      sewFinitePaths N b v s = v i r := by
  induction N generalizing s with
  | zero => exact ⟨0, s, rfl, rfl⟩
  | succ N ih =>
    change ∃ i r, ((u 0).trans (sewFinitePaths N (fun j ↦ a j.succ)
      fun j ↦ (u j.succ).cast rfl rfl)) s = u i r ∧
        ((v 0).trans (sewFinitePaths N (fun j ↦ b j.succ)
          fun j ↦ (v j.succ).cast rfl rfl)) s = v i r
    simp only [Path.trans_apply]
    split_ifs
    · exact ⟨0, _, rfl, rfl⟩
    · obtain ⟨i, r, hu, hv⟩ := ih (fun j ↦ a j.succ) (fun j ↦ b j.succ)
        (fun j ↦ (u j.succ).cast rfl rfl) (fun j ↦ (v j.succ).cast rfl rfl) _
      exact ⟨i.succ, r, hu, hv⟩

variable {M O : Type} [TopologicalSpace M]

/-- Any retained horizontal label is preserved by finite sewing. -/
theorem sewFinitePaths_side {N : ℕ} (c : Fin (N + 2) → C(CI, M))
    (u : ∀ i : Fin (N + 1), Path (c i.castSucc) (c i.succ))
    {L : Set M} (t : CI) (h : ∀ i s, u i s t ∈ L) (s : CI) :
    sewFinitePaths N c u s t ∈ L := by
  obtain ⟨i, r, he⟩ := sewFinitePaths_point c u s
  rw [he]
  exact h i r

/-- The signed integral class of the actually sewn map is the sum of the
original signed classes, for any nonempty finite number of components. -/
theorem signedSquareClass_sewFinitePaths (L : O → Set M) (l r : O) {N : ℕ}
    (c : Fin (N + 2) → C(CI, M))
    (u : ∀ i : Fin (N + 1), Path (c i.castSucc) (c i.succ))
    (hl : ∀ i s, u i s 0 ∈ L l) (hr : ∀ i s, u i s 1 ∈ L r) :
    signedSquareClass L l r (sewFinitePaths N c u).toContinuousMap.uncurry
      (sewFinitePaths_side c u 0 hl) (sewFinitePaths_side c u 1 hr) =
      ∑ i, signedSquareClass L l r (u i).toContinuousMap.uncurry (hl i) (hr i) := by
  induction N with
  | zero => rw [Fin.sum_univ_one]; rfl
  | succ N ih =>
    let t (j : Fin (N + 2)) := c j.succ
    let v (i : Fin (N + 1)) : Path (t i.castSucc) (t i.succ) := (u i.succ).cast rfl rfl
    have hl' : ∀ i s, v i s 0 ∈ L l := fun i ↦ hl i.succ
    have hr' : ∀ i s, v i s 1 ∈ L r := fun i ↦ hr i.succ
    obtain ⟨h₀, h₁, ht⟩ := signedSquareClass_path_trans L l r (u 0) (sewFinitePaths N t v)
      (hl 0) (hr 0) (sewFinitePaths_side t v 0 hl') (sewFinitePaths_side t v 1 hr')
    rw [Fin.sum_univ_succ]
    calc
      _ = signedSquareClass L l r (u 0).toContinuousMap.uncurry (hl 0) (hr 0) +
          signedSquareClass L l r (sewFinitePaths N t v).toContinuousMap.uncurry
            (sewFinitePaths_side t v 0 hl') (sewFinitePaths_side t v 1 hr') := ht
      _ = _ := congrArg (fun x ↦ signedSquareClass L l r (u 0).toContinuousMap.uncurry
        (hl 0) (hr 0) + x) (ih t v hl' hr')

end JainFirst.Floer
