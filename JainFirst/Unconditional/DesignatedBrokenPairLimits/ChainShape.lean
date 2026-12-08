module

public import JainFirst.Unconditional.DesignatedBrokenPairLimits.EndSlots
public import Mathlib.Data.List.Nodup
import all JainFirst.NativeInterface.V2.Boundary

/-! The rooted shape and the *actual* matched chord of every edge of a
unary bubble-free limit; no representative or edge is chosen anew. -/

public section

open Function Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits

open JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}

private theorem component_endPoint_one_of_two
    (c : BuildingComponent D J) (h : (c.ends D J).length = 2) :
    ∃ p, c.endPoint D J 1 = some p := by
  cases c with
  | main n X x z d u =>
    have hn : n + 1 = 2 := by simpa [BuildingComponent.ends] using h
    obtain rfl : n = 1 := by omega
    exact ⟨(d.puncture 1 : OnePoint ℂ),rfl⟩
  | disc a u => simp [BuildingComponent.ends] at h
  | sphere a Q u => simp [BuildingComponent.ends] at h

private theorem parent_eq_castSucc_of_injective
    {N : ℕ} (p : Fin N → Fin (N+1)) (hRoot : ∀ i, p i < i.succ)
    (hInj : Injective p) : ∀ i, p i = i.castSucc := by
  have hh (n : ℕ) : ∀ hn : n < N, p ⟨n,hn⟩ = (⟨n,hn⟩ : Fin N).castSucc := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      let i : Fin N := ⟨n,hn⟩
      change p i = i.castSucc
      by_contra hne
      have hLt : (p i).val < n := by
        have hBound : (p i).val < n+1 := hRoot i
        have hval : (p i).val ≠ n := fun h ↦ hne (Fin.ext h)
        omega
      let j : Fin N := ⟨(p i).val,hLt.trans hn⟩
      have hJ : p j = j.castSucc := ih _ hLt _
      have hEq : p i = j.castSucc := Fin.ext rfl
      have hIJ : i = j := hInj (hEq.trans hJ.symm)
      exact hne ((congrArg p hIJ).trans (hJ.trans (congrArg Fin.castSucc hIJ.symm)))
  exact fun i ↦ hh i.val i.isLt

/-- Two distinct edges cannot consume the same native incoming flag.
Rootedness then forces the *existing* vertex numbering to be the
ordered path: no quotient relabelling or new subsequence is needed. -/
theorem parent_eq_castSucc_of_unary_breakings
    {b : ParametrizedBuilding D J}
    (hLen : ∀ v, ((b.val.component v).ends D J).length = 2)
    (hBreak : ∀ e, b.val.link e = .breaking 1 0) :
    ∀ e, b.val.parent e = e.castSucc := by
  classical
  apply parent_eq_castSucc_of_injective b.val.parent b.property.1
  intro i j hij
  by_contra ne
  wlog hijLT : i < j generalizing i j
  · exact this (i := j) (j := i) hij.symm (Ne.symm ne) (lt_of_le_of_ne (le_of_not_gt hijLT) (Ne.symm ne))
  let v := b.val.parent i
  obtain ⟨p,hp⟩ := component_endPoint_one_of_two (b.val.component v) (hLen v)
  let block (e : Fin b.val.edges) :=
    (if b.val.parent e = v then ((b.val.component (b.val.parent e)).endPoint D J 1).toList else []) ++
    (if e.succ = v then ((b.val.component e.succ).endPoint D J 0).toList else [])
  have hFlags : graphFlags b.val.parent Fin.succ b.val.link
      (fun q ↦ (b.val.component q).endPoint D J) v = (List.ofFn block).flatten := by
    simp only [graphFlags,hBreak,block]
  have hND := b.property.2.2.1 v
  rw [hFlags,List.nodup_flatten] at hND
  have hPair := hND.2
  rw [List.pairwise_ofFn] at hPair
  have hpI : p ∈ block i := by
    have hPi : b.val.parent i = v := rfl
    simp [block,hPi,hp]
  have hpJ : p ∈ block j := by
    have hPj : b.val.parent j = v := hij.symm
    simp [block,hPj,hp]
  exact hPair (i := i) (j := j) hijLT hpI hpJ

/-- The matching identity is for the literal full chord paths at the
existing endpoints of the supplied native limit. -/
theorem unary_convergent_end_chain
    {X : Fin 2 → O}
    {x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last 1))}
    {u : ℕ → D.Configurations X x z} {b : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J X x z u b)
    (hLen : ∀ v, 2 ≤ ((b.val.component v).ends D J).length) :
    (∀ v, ((b.val.component v).ends D J).length = 2) ∧
    (∀ e, b.val.link e = .breaking 1 0) ∧ (∀ e, b.val.parent e = e.castSucc) ∧
    ∀ e : Fin b.val.edges, ∃ y, ((b.val.component e.castSucc).ends D J)[1]? = some y ∧
      ((b.val.component e.succ).ends D J)[0]? = some y := by
  obtain ⟨hTwo,hBreak⟩ := end_slots_of_unary_parametrized_limit h hLen
  have hParent := parent_eq_castSucc_of_unary_breakings hTwo hBreak
  refine ⟨hTwo,hBreak,hParent,fun e ↦ ?_⟩
  have hD := b.property.2.1 e
  rw [hBreak e,hParent e] at hD
  exact hD.2.2

end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.parent_eq_castSucc_of_unary_breakings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.parent_eq_castSucc_of_unary_breakings

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.unary_convergent_end_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.unary_convergent_end_chain
