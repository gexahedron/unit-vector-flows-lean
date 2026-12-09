module

public import JainFirst.TwistedUnits
public import JainFirst.ParityBarFactorization
import all JainFirst.ParityBarFactorization
import all JainFirst.TwistedUnits
import all JainFirst.TwistedHigherPaths
import all JainFirst.TwistedComplexPathSums
import all JainFirst.OneSidedTwistedComplex
import all JainFirst.TwistedComplexBlockPaths
import all JainFirst.TwistedTransportCategory

/-!
# Bar composition in the twisted category

The binary marked path operation between singleton outer objects is the finite path formula
`TwoSidedBar.composeThrough`. This identifies the composition used by the bar factorization
with the actual binary operation of the category of one-sided twisted complexes.
-/

public noncomputable section

open Finset
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000

namespace JainFirst.AInfinityCategory.OneSidedTwistedComplex

open HigherPath


universe u v w

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} {C : AInfinityCategory Q}

private abbrev bridge (X Y : O) (T : C.OneSidedTwistedComplex) :=
  (![single C X 0, T, single C Y 0] : Fin 3 → C.OneSidedTwistedComplex)

private abbrev bridgeVertex (X Y : O) (T : C.OneSidedTwistedComplex) :=
  Vertex (sizes (bridge X Y T))

private theorem bridge_card (X Y : O) (T : C.OneSidedTwistedComplex) :
    (∑ t, sizes (bridge X Y T) t) = T.length + 2 := by
  rw [Fin.sum_univ_three]
  change 1 + T.length + 1 = T.length + 2
  omega

private abbrev bridgeTuple (X Y : O) (T : C.OneSidedTwistedComplex)
    (f : HomCochains (single C X 0) T) (g : HomCochains T (single C Y 0)) :
    ∀ e : Fin 2, HomCochains (bridge X Y T e.castSucc) (bridge X Y T e.succ) :=
  Fin.cons f (Fin.snoc (fun e ↦ e.elim0) g)

private def bridgeRaw (X Y : O) (T : C.OneSidedTwistedComplex)
    (f : HomCochains (single C X 0) T) (g : HomCochains T (single C Y 0))
    {k : ℕ} (mid : Fin k → bridgeVertex X Y T) : Q.ambient :=
  C.m.extend (pathLabel (bridge X Y T) ∘ path (vertex 0 (0 : Fin 1)) (vertex 2 (0 : Fin 1)) mid)
    (fun e ↦ pathMatrix (bridge X Y T) (bridgeTuple X Y T f g)
      (path (vertex 0 (0 : Fin 1)) (vertex 2 (0 : Fin 1)) mid e.castSucc)
      (path (vertex 0 (0 : Fin 1)) (vertex 2 (0 : Fin 1)) mid e.succ))

private theorem bridgeRaw_empty (X Y : O) (T : C.OneSidedTwistedComplex)
    (f : HomCochains (single C X 0) T) (g : HomCochains T (single C Y 0))
    (mid : Fin 0 → bridgeVertex X Y T) : bridgeRaw X Y T f g mid = 0 := by
  unfold bridgeRaw
  rw [path_nil]
  apply (C.m.extend _).map_coord_zero (0 : Fin 1)
  exact pathMatrix_zero_of_skip _ _ _ _ (by simp)

private theorem bridge_middle (X Y : O) (T : C.OneSidedTwistedComplex) {k : ℕ}
    (mid : Fin k → bridgeVertex X Y T)
    (h : StrictMono (path (vertex 0 (0 : Fin 1)) (vertex 2 (0 : Fin 1)) mid)) (e : Fin k) :
    ∃ i : Fin T.length, mid e = vertex (len := sizes (bridge X Y T)) 1 i := by
  have hl := h (show (0 : Fin (k + 1 + 1)) < e.succ.castSucc by
    change 0 < e.val + 1; omega)
  have hr := h (show e.succ.castSucc < Fin.last (k + 1) by
    change e.val + 1 < k + 1; omega)
  rw [path_start, path_middle] at hl
  rw [path_middle, path_end] at hr
  obtain ⟨⟨t, i⟩, hi⟩ := (finSigmaFinEquiv (n := sizes (bridge X Y T))).surjective (mid e)
  change vertex t i = mid e at hi
  rw [← hi, vertex_lt_vertex_iff] at hl hr
  fin_cases t
  · change Fin 1 at i
    have h0 : i = 0 := Fin.fin_one_eq_zero i
    subst i
    simp at hl
  · exact ⟨i, hi.symm⟩
  · change Fin 1 at i
    have h0 : i = 0 := Fin.fin_one_eq_zero i
    subst i
    simp at hr

private def bridgeRawIndex (X Y : O) (T : C.OneSidedTwistedComplex)
    (a : (n : Fin (T.length + 1)) × (Fin (n.val + 1) → Fin T.length)) :
    (k : Fin (∑ t, sizes (bridge X Y T) t)) × (Fin k.val → bridgeVertex X Y T) :=
  ⟨⟨a.1.val + 1, by rw [bridge_card]; omega⟩, fun e ↦ vertex 1 (a.2 e)⟩

private theorem bridgeRawIndex_injective (X Y : O) (T : C.OneSidedTwistedComplex) :
    Function.Injective (bridgeRawIndex X Y T) := by
  rintro ⟨n, p⟩ ⟨m, q⟩ h
  have hnm : n = m := by
    have h' := congrArg (fun a ↦ a.1.val) h
    dsimp [bridgeRawIndex] at h'
    exact Fin.ext (by omega)
  subst m
  congr 1
  funext e
  have he : vertex (len := sizes (bridge X Y T)) 1 (p e) = vertex 1 (q e) :=
    congrFun (eq_of_heq (Sigma.mk.inj h).2) e
  have he' := finSigmaFinEquiv.injective he
  exact eq_of_heq (Sigma.mk.inj he').2

private theorem bridgeRaw_outside_range (X Y : O) (T : C.OneSidedTwistedComplex)
    (f : HomCochains (single C X 0) T) (g : HomCochains T (single C Y 0))
    (a : (k : Fin (∑ t, sizes (bridge X Y T) t)) × (Fin k.val → bridgeVertex X Y T))
    (ha : a ∉ Set.range (bridgeRawIndex X Y T)) : bridgeRaw X Y T f g a.2 = 0 := by
  rcases a with ⟨⟨k, hk⟩, mid⟩
  cases k with
  | zero => exact bridgeRaw_empty X Y T f g mid
  | succ k =>
    by_cases hm : StrictMono (path (vertex 0 (0 : Fin 1)) (vertex 2 (0 : Fin 1)) mid)
    · choose p hp using bridge_middle X Y T mid hm
      apply False.elim
      apply ha
      have hbound : k < T.length + 1 := by rw [bridge_card] at hk; omega
      refine ⟨⟨⟨k, hbound⟩, p⟩, ?_⟩
      unfold bridgeRawIndex
      congr 1
      exact funext fun e ↦ (hp e).symm
    · exact evaluate_nonmono (operationOnPath C.m (pathLabel (bridge X Y T))) _ hm _
        (fun a b h ↦ pathMatrix_triangular _ _ a b h)

private theorem bridgeRaw_middle (X Y : O) (T : C.OneSidedTwistedComplex)
    (f : HomCochains (single C X 0) T) (g : HomCochains T (single C Y 0))
    {n : ℕ} (p : Fin (n + 1) → Fin T.length) :
    bridgeRaw X Y T f g (fun e ↦ vertex 1 (p e)) =
      C.m.extend (Fin.cons X (Fin.snoc (T.label ∘ p) Y))
        (Fin.cons (Q.ι X (T.label (p 0)) (f (0 : Fin 1) (p 0)))
          (Fin.snoc (fun e : Fin n ↦ Q.ι _ _ (T.δ (p e.castSucc) (p e.succ)))
            (Q.ι (T.label (p (Fin.last n))) Y (g (p (Fin.last n)) (0 : Fin 1))))) := by
  let mid : Fin (n + 1) → bridgeVertex X Y T := fun e ↦ vertex 1 (p e)
  have hv : pathLabel (bridge X Y T) ∘ path (vertex 0 (0 : Fin 1)) (vertex 2 (0 : Fin 1)) mid =
      Fin.cons X (Fin.snoc (T.label ∘ p) Y) := by
    funext e
    induction e using Fin.cases with
    | zero =>
      simp only [Function.comp_apply, path_start, label_vertex, Fin.cons_zero]
      rfl
    | succ e =>
      induction e using Fin.lastCases with
      | last =>
        simp only [Fin.cons_succ, Fin.snoc_last]
        rw [Fin.succ_last]
        simp only [Function.comp_apply, path_end, label_vertex]
        rfl
      | cast e =>
        simp only [Fin.cons_succ, Fin.snoc_castSucc]
        rw [Function.comp_apply, show e.castSucc.succ = e.succ.castSucc from Fin.ext rfl,
          path_middle, label_vertex]
        rfl
  have hx : (fun e : Fin (n + 2) ↦ pathMatrix (bridge X Y T) (bridgeTuple X Y T f g)
      (path (vertex 0 (0 : Fin 1)) (vertex 2 (0 : Fin 1)) mid e.castSucc)
      (path (vertex 0 (0 : Fin 1)) (vertex 2 (0 : Fin 1)) mid e.succ)) =
      Fin.cons (Q.ι X (T.label (p 0)) (f (0 : Fin 1) (p 0)))
        (Fin.snoc (fun e : Fin n ↦ Q.ι _ _ (T.δ (p e.castSucc) (p e.succ)))
          (Q.ι (T.label (p (Fin.last n))) Y (g (p (Fin.last n)) (0 : Fin 1)))) := by
    funext e
    induction e using Fin.cases with
    | zero =>
      simp only [path, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, Fin.snoc_apply_zero]
      change pathMatrix (bridge X Y T) (bridgeTuple X Y T f g)
        (vertex 0 (0 : Fin 1)) (vertex 1 (p 0)) = _
      exact pathMatrix_mark (bridge X Y T) (bridgeTuple X Y T f g) 0 (0 : Fin 1) (p 0)
    | succ e =>
      induction e using Fin.lastCases with
      | last =>
        simp only [path, Fin.cons_succ, Fin.snoc_last]
        rw [show (Fin.last n).succ.castSucc = (Fin.last n).castSucc.succ from Fin.ext rfl,
          Fin.cons_succ, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
        change pathMatrix (bridge X Y T) (bridgeTuple X Y T f g)
          (vertex 1 (p (Fin.last n))) (vertex 2 (0 : Fin 1)) = _
        exact pathMatrix_mark (bridge X Y T) (bridgeTuple X Y T f g) 1 (p (Fin.last n)) (0 : Fin 1)
      | cast e =>
        simp only [path, Fin.cons_succ, Fin.snoc_castSucc]
        rw [show e.castSucc.succ.castSucc = e.castSucc.castSucc.succ from Fin.ext rfl,
          Fin.cons_succ, Fin.snoc_castSucc,
          show e.castSucc.succ = e.succ.castSucc from Fin.ext rfl, Fin.snoc_castSucc]
        change pathMatrix (bridge X Y T) (bridgeTuple X Y T f g)
          (vertex 1 (p e.castSucc)) (vertex 1 (p e.succ)) = _
        exact pathMatrix_diag (bridge X Y T) (bridgeTuple X Y T f g) 1 _ _
  change C.m.extend _ _ = _
  rw [hv, hx]

/-- On singleton outer objects the binary twisted operation is the bar path formula.
This equality holds for all cochains, with no closedness hypothesis. -/
theorem twisted_comp_single_ends (X Y : O) (T : C.OneSidedTwistedComplex)
    (f : HomCochains (single C X 0) T) (g : HomCochains T (single C Y 0)) :
    singleCochainEquiv X Y 0 0
      ((twistedCategory C).m.comp (single C X 0) T (single C Y 0) f g) =
      TwoSidedBar.composeThrough C X Y T f g := by
  have he : Q.ι X Y
      (singleCochainEquiv X Y 0 0
      ((twistedCategory C).m.comp (single C X 0) T (single C Y 0) f g)) =
      ∑ k : Fin (∑ t, sizes (bridge X Y T) t),
        ∑ mid : Fin k.val → bridgeVertex X Y T, bridgeRaw X Y T f g mid := by
    rw [twisted_comp_eq]
    exact ι_multipleOperation_raw (bridge X Y T) (bridgeTuple X Y T f g) (0 : Fin 1) (0 : Fin 1)
  have hs := Fintype.sum_of_injective (bridgeRawIndex X Y T)
    (bridgeRawIndex_injective X Y T)
    (fun a ↦ bridgeRaw X Y T f g (fun e ↦ vertex 1 (a.2 e)))
    (fun a ↦ bridgeRaw X Y T f g a.2) (bridgeRaw_outside_range X Y T f g) (fun _ ↦ rfl)
  simp only [Fintype.sum_sigma] at hs
  rw [← hs] at he
  apply Q.inclusion_injective
  rw [he]
  unfold TwoSidedBar.composeThrough
  simp only [map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  rw [bridgeRaw_middle]
  simp only [ParityLinearQuiver.Operations.extend_apply]
  exact (reinclude_at_objects (by simp) (by simp) _).symm

end JainFirst.AInfinityCategory.OneSidedTwistedComplex
