module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.Exterior
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.BreakSpineEnumeration

/-! Exact original held chords, the physical energies, and all the real
turns of the principal chain of a given bubbled limit. Stationary main
maps remain admissible until the Fredholm budget decides their energy. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open Floer JainFirst.NativeInterface.V2
open JainFirst.Unconditional.Extraction JainFirst.Unconditional.DesignatedBrokenPairLimits

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {a b : O}

/-- The physical chain is read from the original chart at every vertex,
and therefore can be passed directly to the native relative index formula. -/
structure NativeBubbledMainChain (B : ParametrizedBuilding D J)
    (input output : D.Generators a b) where
  N : ℕ
  index : Fin (N+1) ↪o Fin (B.val.edges+1)
  contains_all :
    ∀ v, (∃ i,index i = v) ↔ ((B.val.component v).ends D J).length = 2
  raw : ∀ i, NativeRawUnaryMain a b (B.val.component (index i))
  strip : ∀ i, Floer.Strip (D.pairData a b) (raw i).input (raw i).output
  physical_energy : ∀ i,(strip i).energy = (B.val.component (index i)).energy D J
  physical_map : ∀ i,EqOn (stripMap (strip i).map)
    ((raw i).filled.solution.toFun ∘ UnaryStrip.unaryFullStripChart (raw i).domain) closedStrip
  real_break : ∀ j : Fin N, ∃ e : Fin B.val.edges, B.val.parent e = index j.castSucc ∧
    e.succ = index j.succ ∧ B.val.link e = .breaking 1 0
  output_chord : output = (raw 0).output
  matched_chords : ∀ j : Fin N,(raw j.castSucc).input = (raw j.succ).output
  input_chord : (raw (Fin.last N)).input = input

theorem native_bubbled_limit_ordered_main_chain
    (A : StripData form) (hU : UnaryMarkedStripData D)
    (hA : ∀ a' b',D.pairData a' b' = A)
    (p : M) {c : ℝ} (hc : c ≠ 0) (hH : ∀ t,A.hamiltonian (t,p) = c)
    (hab : a ≠ b) {input output : D.Generators a b}
    {u : ℕ → D.Configurations ![a,b] (unaryInputs D a b input) output}
    {B : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J ![a,b] (unaryInputs D a b input) output u B)
    (hNoOne : ∀ v, ((B.val.component v).ends D J).length ≠ 1) :
    Nonempty (NativeBubbledMainChain B input output) := by
  classical
  obtain ⟨hLen,hBreak,_,first,hFirst,hImage⟩ := unary_bubbled_main_spine h hNoOne
  let Main : Finset (Fin (B.val.edges+1)) :=
    Finset.univ.filter (fun v ↦ 0 < ((B.val.component v).ends D J).length)
  let Break := breakingEdges B.val
  have hMem (v : Fin (B.val.edges+1)) :
      v ∈ Main ↔ ((B.val.component v).ends D J).length = 2 := by
    simp only [Main,Finset.mem_filter,Finset.mem_univ,true_and]
    rcases hLen v with h | h <;> simp [h]
  have hF : first ∈ Main := (hMem _).2 hFirst
  have hMainBreak (e : Fin B.val.edges) (he : e ∈ Break) :
      B.val.parent e ∈ Main ∧ e.succ ∈ Main := by
    have hm := B.property.2.1 e
    rw [hBreak e he] at hm
    obtain ⟨_,_,l,hi,hj⟩ := hm
    exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,(Nat.zero_le _).trans_lt
      (List.getElem?_eq_some_iff.1 hi).choose⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _,(Nat.zero_le _).trans_lt
        (List.getElem?_eq_some_iff.1 hj).choose⟩⟩
  have hMin (v : Fin (B.val.edges+1)) (hv : v ∈ Main) : first ≤ v := by
    let j := Main.min' ⟨first,hF⟩
    have hj : j ∈ Main := Finset.min'_mem _ _
    have hJ : j = first := by
      by_contra hn
      have hJe : j ∈ Break.image Fin.succ := hImage.symm ▸ Finset.mem_erase.2 ⟨hn,hj⟩
      obtain ⟨e,he,hE⟩ := Finset.mem_image.1 hJe
      have hLt := B.property.1 e
      rw [hE] at hLt
      exact (not_lt_of_ge (Finset.min'_le _ _ (hMainBreak e he).1)) hLt
    exact hJ ▸ Finset.min'_le _ _ hv
  obtain ⟨N,f,hCover,hFirstEq,hPath⟩ := ordered_actual_break_spine B.val.parent B.property.1
    Main Break first hF hMin hImage (fun e he ↦ (hMainBreak e he).1)
    (native_break_parents_injective B hLen hBreak)
  have hC (v : Fin (B.val.edges+1)) :
      (∃ i,f i = v) ↔ ((B.val.component v).ends D J).length = 2 := by
    rw [← hMem,← hCover]
    simp
  let C (i : Fin (N+1)) := (native_bubbled_unary_raw_main A hU hA p hc hH h
    (f i) ((hC _).1 ⟨i,rfl⟩)).some
  have hStrip (i : Fin (N+1)) : ∃ v : Floer.Strip (D.pairData a b) (C i).input (C i).output,
      v.energy = (B.val.component (f i)).energy D J ∧
      EqOn (stripMap v.map) ((C i).filled.solution.toFun ∘
        UnaryStrip.unaryFullStripChart (C i).domain) closedStrip := by
    obtain ⟨v,hE,hMap⟩ := original_raw_unary_strip hU (C i).domain (C i).filled
    exact ⟨v,hE.trans (C i).energy.symm,hMap⟩
  choose V hv using hStrip
  have hNotFirst (e : Fin B.val.edges) (he : e ∈ Break) : e.succ ≠ f 0 := by
    have hm : e.succ ∈ Break.image Fin.succ := Finset.mem_image.2 ⟨e,he,rfl⟩
    rw [hImage] at hm
    exact fun hh ↦ (Finset.mem_erase.1 hm).1 (hh.trans hFirstEq)
  have hNotLast (e : Fin B.val.edges) (he : e ∈ Break) : B.val.parent e ≠ f (Fin.last N) := by
    intro hE
    obtain ⟨i,hi⟩ := (hC e.succ).2 ((hMem _).1 (hMainBreak e he).2)
    have hLt := B.property.1 e
    rw [hE,← hi] at hLt
    exact (not_lt_of_ge (f.monotone (Fin.le_last i))) hLt
  obtain ⟨hO,hI⟩ := native_bubbled_exterior_full_chords hab h (f 0) (f (Fin.last N))
    (C 0) (C (Fin.last N)) hBreak hNotFirst hNotLast
  have hMatched (j : Fin N) : (C j.castSucc).input = (C j.succ).output := by
    obtain ⟨e,he,hP,hChild⟩ := hPath j
    have hm := B.property.2.1 e
    rw [hBreak e he,hP,hChild,(C j.castSucc).ends,(C j.succ).ends] at hm
    obtain ⟨_,_,q,hi,hj⟩ := hm
    exact Subtype.ext ((Option.some_inj.1 hi).trans (Option.some_inj.1 hj).symm)
  exact ⟨⟨N,f,hC,C,V,(fun j ↦ (hv j).1),(fun j ↦ (hv j).2),
    (fun j ↦ by obtain ⟨e,he,hP,hChild⟩ := hPath j; exact ⟨e,hP,hChild,hBreak e he⟩),
    hO,hMatched,hI⟩⟩

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.native_bubbled_limit_ordered_main_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.native_bubbled_limit_ordered_main_chain
