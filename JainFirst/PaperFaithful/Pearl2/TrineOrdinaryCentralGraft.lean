module

public import JainFirst.PaperFaithful.Pearl2.TrineOrdinaryCentralSplit
import all JainFirst.Floer.Disc
import all JainFirst.Floer.StableDiscs
import all JainFirst.PaperFaithful.Pearl2.TrineOrdinaryUnaryFamily

/-! Graft the two original marked maps of an ordinary zero-time incidence
into a native tree. The output remains the original exterior mark. -/

public noncomputable section

open Metric Set TauCeti
open JainFirst.Floer
open scoped BigOperators ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2.OrdinaryBinary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {J : SmoothAlmostComplexStructure triangleModel TrineProduct}

local notation "DiscMap" => HolomorphicDisc triangleModel triangle J

private def pairComponent (u v : DiscMap) (i : Fin 2) : StableDiscComponent triangle J :=
  if i = 0 then .disc u else .disc v

private theorem disc_boundary_coe (u : DiscMap) (m : discBoundary) :
    ((m : ℂ) : OnePoint ℂ) ∈ (StableDiscComponent.disc u).boundary :=
  ⟨m, m.property, rfl⟩

private theorem pair_boundary_coe (u v : DiscMap) (i : Fin 2) (m : discBoundary) :
    ((m : ℂ) : OnePoint ℂ) ∈ (pairComponent u v i).boundary := by
  unfold pairComponent
  split <;> exact disc_boundary_coe _ m

private theorem pair_source_coe (u v : DiscMap) (i : Fin 2) (m : discBoundary) :
    ((m : ℂ) : OnePoint ℂ) ∈ (pairComponent u v i).source := by
  unfold pairComponent
  split <;> exact ⟨m, sphere_subset_closedBall m.property, rfl⟩

private def pairFlag (u v : DiscMap) (p q : discBoundary) (e : Fin 1 ⊕ Fin 1) :
    (pairComponent u v (e.elim (fun _ ↦ 0) Fin.succ)).source :=
  match e with
  | .inl _ => ⟨(p : ℂ), pair_source_coe _ _ 0 p⟩
  | .inr i => ⟨(q : ℂ), pair_source_coe _ _ i.succ q⟩

private def pairTree (u v : DiscMap) (p q out : discBoundary)
    (hd : p ≠ out) (hn : u.val.eval p = v.val.eval q) : MarkedDiscTree triangle J where
  nodes := 1
  component := pairComponent u v
  parent := fun _ ↦ 0
  parent_lt := fun i ↦ Fin.pos_iff_ne_zero.mpr (Fin.succ_ne_zero i)
  flag := pairFlag u v p q
  distinct := by
    intro e f hef _
    rcases e with e | e <;> rcases f with f | f
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · exact (Fin.succ_ne_zero f hef.symm).elim
    · exact (Fin.succ_ne_zero e hef).elim
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  boundary_iff := fun i ↦
    ⟨fun _ ↦ pair_boundary_coe u v i.succ q, fun _ ↦ pair_boundary_coe u v 0 p⟩
  disc_attaches_at_boundary := fun i _ ↦ pair_boundary_coe u v i.succ q
  sphere_attaches_at_infty := by
    intro i h
    have := pair_boundary_coe u v i.succ q
    rw [h] at this
    exact this.elim
  node_eq := by
    intro i
    change (pairComponent u v 0).toFun (p : ℂ) =
      (pairComponent u v i.succ).toFun (q : ℂ)
    rw [show pairComponent u v 0 = .disc u from rfl,
      show pairComponent u v i.succ = .disc v from ite_eq_right (Fin.succ_ne_zero i)]
    exact (congrArg Subtype.val hn : u.val p = v.val q)
  root_disc := ⟨(out : ℂ), pair_boundary_coe u v 0 out⟩
  markedVertex := 0
  mark := ⟨(out : ℂ), pair_boundary_coe u v 0 out⟩
  mark_distinct := by
    intro e he hn
    rcases e with e | e
    · exact hd (Subtype.ext (OnePoint.coe_injective hn))
    · exact Fin.succ_ne_zero e he

private def pairMark (u v : DiscMap) (p q out : discBoundary)
    (hd : p ≠ out) (hn : u.val.eval p = v.val.eval q) (i : Fin 2) (m : discBoundary) :
    TreeMark (pairTree u v p q out hd hn) :=
  ⟨i, ⟨(m : ℂ), pair_boundary_coe u v i m⟩⟩

private theorem pairFlagsCount (v : Fin 2) :
    (∑ e : Fin 1 ⊕ Fin 1, if e.elim (fun _ ↦ 0) Fin.succ = v then (1 : ℕ) else 0) = 1 := by
  fin_cases v <;> rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one] <;> decide

private theorem pairTree_stable (u v : DiscMap) (p q out : discBoundary)
    (hd : p ≠ out) (hn : u.val.eval p = v.val.eval q)
    (m : Fin 3 → TreeMark (pairTree u v p q out hd hn))
    (c b : Fin 2) (hc : c ≠ b) (hb : ∀ w : DiscMap,
      (pairTree u v p q out hd hn).component b = .disc w → w.val.Nonconstant)
    (hm : (∑ i, if (m i).1 = c then (1 : ℕ) else 0) = 2) :
    ∀ i (w : DiscMap), (pairTree u v p q out hd hn).component i = .disc w →
      ¬ w.val.Nonconstant → 3 ≤ splitSpecialCount (pairTree u v p q out hd hn) m i := by
  intro i w hdisc hconst
  have hi : i = c ∨ i = b := by
    by_contra! h
    have h₀ := i.isLt
    change i.val < 2 at h₀
    have h₁ := c.isLt
    have h₂ := b.isLt
    have hn₀ : i.val ≠ c.val := fun hv ↦ h.1 (Fin.ext hv)
    have hn₁ : i.val ≠ b.val := fun hv ↦ h.2 (Fin.ext hv)
    have hn₂ : c.val ≠ b.val := fun hv ↦ hc (Fin.ext hv)
    omega
  rcases hi with rfl | rfl
  · unfold splitSpecialCount
    change 3 ≤ (∑ j, if (m j).1 = i then (1 : ℕ) else 0) +
      ∑ e : Fin 1 ⊕ Fin 1, if e.elim (fun _ ↦ 0) Fin.succ = i then 1 else 0
    rw [hm, pairFlagsCount]
  · exact (hconst (hb w hdisc)).elim

namespace ZeroArmIncidence

open OrdinaryUnary

variable {port : Fin 3}

private theorem beadEval_rep (a : ZeroArmIncidence J port) (i : Fin 2) :
    a.bead.eval i = a.bead.representative.map.val.eval (a.bead.representative.mark i) := by
  unfold Bead.eval
  rw [← a.bead.representative_eq]
  rfl

private theorem coreEval_rep (a : ZeroArmIncidence J port) (i : Fin 3) :
    a.core.eval i = a.core.representative.map.val.eval (a.core.representative.mark i) := by
  rw [a.core.eval_eq_representative, a.core.representative_mark]

private theorem ordered_rep (a : ZeroArmIncidence J port) :
    Core.OrderedMarks a.core.representative.mark :=
  ⟨DiscAutomorphism.refl, by rw [a.core.representative_mark]; intro i; rfl⟩

private theorem eval_rep_attachment (a : ZeroArmIncidence J port) :
    a.core.representative.map.val.eval (a.core.representative.mark port) =
      a.bead.representative.map.val.eval (a.bead.representative.mark (nodeBeadMark port)) := by
  rw [← a.coreEval_rep, ← a.beadEval_rep]
  exact a.attach

private theorem twoExteriorAtCore (port : Fin 3) (c b : Fin 2) (hc : b ≠ c) :
    (∑ i : Fin 3, if (if i = port then b else c) = c then (1 : ℕ) else 0) = 2 := by
  fin_cases port <;> rw [Fin.sum_univ_three] <;> simp [hc]

/-- The zero-time incidence has an actual two-component source. The
underlying closed-disc maps and ordered marks are the selected geometric
representatives of the two orbits. -/
theorem exists_splitRepresentative (a : ZeroArmIncidence J port) :
    ∃ s : OrderedCentralSplit J port,
      s.coreMap = a.core.representative.map ∧
      s.coreMarks = a.core.representative.mark ∧
      s.beadMap = a.bead.representative.map ∧
      s.beadMarks = a.bead.representative.mark := by
  classical
  let c := a.core.representative.map
  let b := a.bead.representative.map
  let cm := a.core.representative.mark
  let bm := a.bead.representative.mark
  let p := cm port
  let q := bm (nodeBeadMark port)
  let e := bm (outerBeadMark port)
  have hqe : q ≠ e := fun h ↦ nodeBeadMark_ne_outer port (bm.injective h)
  have h := a.eval_rep_attachment
  by_cases hp : port = 0
  · have ht := h.symm
    let T := pairTree b c q p e hqe ht
    let m (i : Fin 3) : TreeMark T := if i = port then
      pairMark b c q p e hqe ht 0 e else pairMark b c q p e hqe ht 1 (cm i)
    refine ⟨{
      tree := T
      nodes_one := rfl
      edge := ⟨0, by change 0 < 1; decide⟩
      coreOnChild := true
      coreMap := c
      beadMap := b
      core_component := rfl
      bead_component := rfl
      exterior := m
      output_mark := ?_
      exterior_vertex := ?_
      coreMarks := cm
      core_order := a.ordered_rep
      core_node := rfl
      core_exterior := ?_
      beadMarks := bm
      bead_node := rfl
      bead_exterior := ?_
      stable := ?_ }, rfl, rfl, rfl, rfl⟩
    · simp only [m, hp, ite_true]
      rfl
    · intro i
      by_cases hi : i = port
      · simp only [m, hi, ite_true]; rfl
      · simp only [m, hi, ite_false]; rfl
    · intro i hi
      have he : m i = pairMark b c q p e hqe ht 1 (cm i) := ite_eq_right hi
      exact (congrArg (fun k : TreeMark T ↦ (k.2 : OnePoint ℂ)) he).symm
    · have he : m port = pairMark b c q p e hqe ht 0 e := ite_eq_left rfl
      exact (congrArg (fun k : TreeMark T ↦ (k.2 : OnePoint ℂ)) he).symm
    · apply pairTree_stable b c q p e hqe ht m 1 0 (by decide)
      · intro w hw
        have hs : StableDiscComponent.disc b = .disc w := hw
        have he := StableDiscComponent.disc.inj hs
        rw [← he]
        exact a.bead.representative_nonconstant
      · convert twoExteriorAtCore port 1 0 (by decide) using 1
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i = port <;> simp [m, pairMark, hi]
  · let e₀ := cm 0
    have he₀ : p ≠ e₀ := fun h ↦ hp (cm.injective h)
    let T := pairTree c b p q e₀ he₀ h
    let m (i : Fin 3) : TreeMark T := if i = port then
      pairMark c b p q e₀ he₀ h 1 e else pairMark c b p q e₀ he₀ h 0 (cm i)
    refine ⟨{
      tree := T
      nodes_one := rfl
      edge := ⟨0, by change 0 < 1; decide⟩
      coreOnChild := false
      coreMap := c
      beadMap := b
      core_component := rfl
      bead_component := rfl
      exterior := m
      output_mark := ?_
      exterior_vertex := ?_
      coreMarks := cm
      core_order := a.ordered_rep
      core_node := rfl
      core_exterior := ?_
      beadMarks := bm
      bead_node := rfl
      bead_exterior := ?_
      stable := ?_ }, rfl, rfl, rfl, rfl⟩
    · simp only [m, ite_eq_right (Ne.symm hp)]
      rfl
    · intro i
      by_cases hi : i = port
      · simp only [m, hi, ite_true]; rfl
      · simp only [m, hi, ite_false]; rfl
    · intro i hi
      have he : m i = pairMark c b p q e₀ he₀ h 0 (cm i) := ite_eq_right hi
      exact (congrArg (fun k : TreeMark T ↦ (k.2 : OnePoint ℂ)) he).symm
    · have he : m port = pairMark c b p q e₀ he₀ h 1 e := ite_eq_left rfl
      exact (congrArg (fun k : TreeMark T ↦ (k.2 : OnePoint ℂ)) he).symm
    · apply pairTree_stable c b p q e₀ he₀ h m 0 1 (by decide)
      · intro w hw
        have hs : StableDiscComponent.disc b = .disc w := hw
        have he := StableDiscComponent.disc.inj hs
        rw [← he]
        exact a.bead.representative_nonconstant
      · convert twoExteriorAtCore port 0 1 (by decide) using 1
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i = port <;> simp [m, pairMark, hi]

end ZeroArmIncidence

end JainFirst.PaperFaithful.Pearl2.OrdinaryBinary
