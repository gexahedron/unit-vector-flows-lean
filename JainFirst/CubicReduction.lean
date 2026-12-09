module

public import JainFirst.Graph
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Reduction to loopless cubic multigraphs

After deleting loops, replace each vertex by a cycle through its incident darts.
The expanded graph has an original edge, an incoming cycle edge and an outgoing
cycle edge at every expanded vertex. The construction also handles degree-two
vertices, where the replacement cycle is a digon.

The vertex-ring construction also appears in `openai/cdc-lean`, in
`CDCLean/Expansion.lean`. Here it is formulated for oriented edge labels and
transport of additive flows.
-/

public section

open scoped BigOperators

namespace JainFirst
namespace Graph

universe u v

variable {V : Type u} {E : Type v} (G : Graph V E)

private theorem one_lt_card_incident [Finite E] (hG : G.Bridgeless) (hl : G.Loopless)
    {w : V} (d : G.Incident w) : 1 < Nat.card (G.Incident w) := by
  classical
  have hcut : (decide (G.tail d.val.1 = w) : Bool) ≠ decide (G.head d.val.1 = w) := by
    rcases d with ⟨⟨e, b⟩, hd⟩
    cases b
    · have ht : G.tail e = w := hd
      have hh : G.head e ≠ w := fun hh => hl e (ht.trans hh.symm)
      simp [ht, hh]
    · have hh : G.head e = w := hd
      have ht : G.tail e ≠ w := fun ht => hl e (ht.trans hh.symm)
      simp [ht, hh]
  obtain ⟨e, he, hecut⟩ := hG (fun i => decide (i = w)) d.val.1 hcut
  change (decide (G.tail e = w) : Bool) ≠ decide (G.head e = w) at hecut
  apply Finite.one_lt_card_iff_nontrivial.mpr
  by_cases ht : G.tail e = w
  · let f : G.Incident w := ⟨(e, false), ht⟩
    exact ⟨f, d, fun h => he (congrArg (fun i => i.val.1) h)⟩
  · have hh : G.head e = w := by simpa [ht] using hecut
    let f : G.Incident w := ⟨(e, true), hh⟩
    exact ⟨f, d, fun h => he (congrArg (fun i => i.val.1) h)⟩

private noncomputable def incidentRotate [Finite E] (w : V) : Equiv.Perm (G.Incident w) :=
  let i := Finite.equivFin (G.Incident w)
  i.trans ((finRotate _).trans i.symm)

private noncomputable def cycleRotate [Finite E] : Equiv.Perm (Dart E) :=
  let fibers := Equiv.sigmaFiberEquiv G.vertex
  fibers.symm.trans ((Equiv.sigmaCongrRight G.incidentRotate).trans fibers)

private theorem cycleRotate_incident [Finite E] {w : V} (d : G.Incident w) :
    G.cycleRotate d.val = (G.incidentRotate w d).val := by
  obtain ⟨d, rfl⟩ := d
  rfl

private theorem cycleRotate_vertex [Finite E] (d : Dart E) :
    G.vertex (G.cycleRotate d) = G.vertex d := by
  rw [G.cycleRotate_incident (⟨d, rfl⟩ : G.Incident (G.vertex d))]
  exact (G.incidentRotate (G.vertex d) ⟨d, rfl⟩).property

private theorem finRotate_ne_self {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    finRotate n j ≠ j := by
  classical
  have hm : j ∈ (finRotate n).support := by
    rw [support_finRotate_of_le hn]
    exact Finset.mem_univ _
  exact Equiv.Perm.mem_support.mp hm

private theorem cycleRotate_ne_self [Finite E] (hG : G.Bridgeless) (hl : G.Loopless)
    (d : Dart E) : G.cycleRotate d ≠ d := by
  intro h
  let d' : G.Incident (G.vertex d) := ⟨d, rfl⟩
  have heq : G.incidentRotate _ d' = d' := by
    apply Subtype.ext
    rw [← G.cycleRotate_incident d']
    exact h
  let i := Finite.equivFin (G.Incident (G.vertex d))
  have heq' := congrArg i heq
  simp only [incidentRotate, Equiv.trans_apply, Equiv.apply_symm_apply, i] at heq'
  exact finRotate_ne_self (G.one_lt_card_incident hG hl d') _ heq'

private theorem cut_constant_on_incident [Finite E] (hG : G.Bridgeless) (hl : G.Loopless)
    (cut : Dart E → Bool) (hc : ∀ d, cut d = cut (G.cycleRotate d))
    {w : V} (d f : G.Incident w) : cut d.val = cut f.val := by
  let i := Finite.equivFin (G.Incident w)
  have hi (j : Fin (Nat.card (G.Incident w))) :
      cut (i.symm j).val = cut (i.symm (finRotate _ j)).val := by
    simpa only [G.cycleRotate_incident, incidentRotate, Equiv.trans_apply,
      Equiv.apply_symm_apply, i] using hc (i.symm j).val
  obtain ⟨n, hn⟩ := (isCycle_finRotate_of_le
    (G.one_lt_card_incident hG hl d)).exists_pow_eq
    (finRotate_ne_self (G.one_lt_card_incident hG hl d) (i d))
    (finRotate_ne_self (G.one_lt_card_incident hG hl d) (i f))
  have hp (k : ℕ) : cut (i.symm (i d)).val =
      cut (i.symm (((finRotate _) ^ k) (i d))).val := by
    induction k with
    | zero => simp
    | succ k hk => rw [pow_succ', Equiv.Perm.mul_apply]; exact hk.trans (hi _)
  simpa only [hn, Equiv.symm_apply_apply] using hp n

private theorem exists_second_crossing {D : Type*} [Fintype D] (s : Equiv.Perm D)
    (cut : D → Bool) {d : D} (hd : cut d ≠ cut (s d)) :
    ∃ f, f ≠ d ∧ cut f ≠ cut (s f) := by
  classical
  by_contra! h
  let changeAt (f : D) : ℤ := (cut f).toNat - (cut (s f)).toNat
  have hsum : ∑ f, changeAt f = 0 := by
    dsimp [changeAt]
    rw [Finset.sum_sub_distrib, Equiv.sum_comp s (fun f => ((cut f).toNat : ℤ)), sub_self]
  have hone : ∑ f, changeAt f = changeAt d := by
    apply Finset.sum_eq_single d
    · intro f _ hf
      simp [changeAt, h f hf]
    · simp
  have hne : changeAt d ≠ 0 := by
    rcases he : cut d with _ | _ <;> rcases he' : cut (s d) with _ | _ <;>
      simp_all [changeAt]
  exact hne (hone.symm.trans hsum)

/-- The cycle expansion, with original edges indexed by `Sum.inl` and new edges by
their initial dart. -/
private def cycleExpansion (s : Equiv.Perm (Dart E)) : Graph (Dart E) (E ⊕ Dart E) where
  tail := Sum.elim (fun e => (e, false)) id
  head := Sum.elim (fun e => (e, true)) s

private theorem cycleExpansion_loopless [Finite E] (hG : G.Bridgeless) (hl : G.Loopless) :
    (cycleExpansion G.cycleRotate).Loopless := by
  rintro (e | d)
  · intro h
    exact Bool.false_ne_true (congrArg Prod.snd h)
  · exact (G.cycleRotate_ne_self hG hl d).symm

private def cycleExpansionIncidentEquiv (s : Equiv.Perm (Dart E)) (d : Dart E) :
    Option Bool ≃ (cycleExpansion s).Incident d where
  toFun
    | none => ⟨(.inl d.1, d.2), by obtain ⟨e, b⟩ := d; cases b <;> rfl⟩
    | some false => ⟨(.inr d, false), rfl⟩
    | some true => ⟨(.inr (s.symm d), true), by simp [cycleExpansion]⟩
  invFun f := Sum.elim (fun _ => none) (fun _ => some f.val.2) f.val.1
  left_inv i := by rcases i with _ | (_ | _) <;> rfl
  right_inv f := by
    obtain ⟨⟨e, b⟩, hf⟩ := f
    cases e with
    | inl e =>
      have he : (e, b) = d := by cases b <;> exact hf
      subst d
      cases b <;> rfl
    | inr e =>
      apply Subtype.ext
      cases b
      · have he : e = d := hf
        subst d
        rfl
      · have he : s e = d := hf
        subst d
        change (Sum.inr (s.symm (s e)), true) = (Sum.inr e, true)
        rw [Equiv.symm_apply_apply]

private theorem cycleExpansion_cubic [Finite E] (s : Equiv.Perm (Dart E)) :
    (cycleExpansion s).Cubic := by
  intro d
  rw [← Nat.card_congr (cycleExpansionIncidentEquiv s d), Nat.card_eq_fintype_card,
    Fintype.card_option, Fintype.card_bool]

private theorem cycleExpansion_bridgeless [Fintype E] (hG : G.Bridgeless) (hl : G.Loopless) :
    (cycleExpansion G.cycleRotate).Bridgeless := by
  classical
  intro cut e hcut
  cases e with
  | inr d =>
    obtain ⟨f, hfd, hcf⟩ := exists_second_crossing G.cycleRotate cut hcut
    exact ⟨.inr f, fun h => hfd (Sum.inr.inj h), hcf⟩
  | inl e =>
    by_cases hc : ∃ d, cut d ≠ cut (G.cycleRotate d)
    · obtain ⟨d, hd⟩ := hc
      exact ⟨.inr d, by simp, hd⟩
    · have hnoRing (d : Dart E) : cut d = cut (G.cycleRotate d) :=
        not_ne_iff.mp fun hd => hc ⟨d, hd⟩
      let oldCut (w : V) : Bool :=
        if h : Nonempty (G.Incident w) then cut (Classical.choice h).val else false
      have hcompare (d : Dart E) : oldCut (G.vertex d) = cut d := by
        have hd : Nonempty (G.Incident (G.vertex d)) := ⟨⟨d, rfl⟩⟩
        simp only [oldCut, dite_eq_left hd]
        exact G.cut_constant_on_incident hG hl cut hnoRing (Classical.choice hd) ⟨d, rfl⟩
      have hbridge : oldCut (G.tail e) ≠ oldCut (G.head e) := by
        rw [← G.vertex_tail, ← G.vertex_head, hcompare, hcompare]
        exact hcut
      obtain ⟨f, hfe, hcross⟩ := hG oldCut e hbridge
      refine ⟨.inl f, fun h => hfe (Sum.inl.inj h), ?_⟩
      change cut (f, false) ≠ cut (f, true)
      rwa [← hcompare (f, false), ← hcompare (f, true)]

open scoped Classical in
private theorem sum_fiber_indicator {A W : Type*} [AddCommGroup A] [Fintype W]
    {q : W → V} (v : V) (w : W) (a : A) :
    (∑ j : {i // q i = v}, if w = j.val then a else 0) =
      if q w = v then a else 0 := by
  classical
  by_cases hw : q w = v
  · rw [ite_eq_left hw, Finset.sum_eq_single (⟨w, hw⟩ : {i // q i = v})]
    · simp
    · intro j _ hj
      exact ite_eq_right fun h => hj (Subtype.ext h.symm)
    · simp
  · rw [ite_eq_right hw]
    apply Finset.sum_eq_zero
    intro j _
    exact ite_eq_right fun h => hw ((congrArg q h).trans j.property)

open scoped Classical in
private theorem divergence_after_vertex_map {A W : Type*} [AddCommGroup A]
    [Fintype W] [Fintype E] (H : Graph W E) (q : W → V) (x : E → A) (w : V) :
    (∑ i : {j // q j = w}, H.divergence x i.val) =
      (⟨q ∘ H.tail, q ∘ H.head⟩ : Graph V E).divergence x w := by
  classical
  unfold divergence
  rw [Finset.sum_sub_distrib]
  congr 1
  all_goals
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    exact sum_fiber_indicator w _ _

private theorem divergence_cycleExpansion [Fintype E] {A : Type*} [AddCommGroup A]
    (x : E ⊕ Dart E → A) (hx : ∀ d, (cycleExpansion G.cycleRotate).divergence x d = 0)
    (w : V) : G.divergence (fun e => x (.inl e)) w = 0 := by
  classical
  have hs := divergence_after_vertex_map (cycleExpansion G.cycleRotate) G.vertex x w
  rw [Finset.sum_eq_zero (fun d _ => hx d.val)] at hs
  let out (e : E) := if G.tail e = w then x (.inl e) else 0
  let inc (e : E) := if G.head e = w then x (.inl e) else 0
  let ringOut (d : Dart E) := if G.vertex d = w then x (.inr d) else 0
  let ringIn (d : Dart E) := if G.vertex (G.cycleRotate d) = w then x (.inr d) else 0
  have hring : (∑ d, ringIn d) = ∑ d, ringOut d := by
    apply Finset.sum_congr rfl
    intro d _
    exact ite_congr (congrArg (· = w) (G.cycleRotate_vertex d)) (fun _ => rfl) (fun _ => rfl)
  unfold divergence at hs
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hs
  change 0 = ((∑ e, out e) + (∑ d, ringOut d)) - ((∑ e, inc e) + (∑ d, ringIn d)) at hs
  rw [hring, add_sub_add_right_eq_sub] at hs
  exact hs.symm

private abbrev NonloopEdge := {e : E // G.tail e ≠ G.head e}

private def deleteLoops : Graph V G.NonloopEdge where
  tail e := G.tail e.val
  head e := G.head e.val

private theorem deleteLoops_bridgeless (hG : G.Bridgeless) : G.deleteLoops.Bridgeless := by
  intro cut e he
  obtain ⟨f, hfe, hf⟩ := hG cut e.val he
  have hn : G.tail f ≠ G.head f := fun h => hf (congrArg cut h)
  exact ⟨⟨f, hn⟩, fun h => hfe (congrArg Subtype.val h), hf⟩

open scoped Classical in
private theorem divergence_deleteLoops [Fintype E] {A : Type*} [AddCommGroup A]
    (x : E → A) (w : V) :
    G.deleteLoops.divergence (fun e => x e.val) w = G.divergence x w := by
  classical
  let out (e : E) := if G.tail e = w then x e else 0
  let inc (e : E) := if G.head e = w then x e else 0
  have ht := Fintype.sum_subtype_add_sum_subtype (fun e => G.tail e ≠ G.head e) out
  have hh := Fintype.sum_subtype_add_sum_subtype (fun e => G.tail e ≠ G.head e) inc
  have hc :
      (∑ e : {e // ¬ G.tail e ≠ G.head e}, out e.val) =
      ∑ e : {e // ¬ G.tail e ≠ G.head e}, inc e.val := by
    apply Finset.sum_congr rfl
    intro e _
    exact ite_congr (congrArg (· = w) (not_ne_iff.mp e.property)) (fun _ => rfl) (fun _ => rfl)
  change (∑ e : G.NonloopEdge, out e.val) - (∑ e : G.NonloopEdge, inc e.val) =
    (∑ e, out e) - (∑ e, inc e)
  rw [← ht, ← hh, hc, add_sub_add_right_eq_sub]

/-- If every finite bridgeless loopless cubic multigraph has a unit-vector flow,
then so does every finite bridgeless multigraph. -/
theorem exists_unitFlow_of_cubic [Fintype E] (hG : G.Bridgeless)
    (hcubic : ∀ {W F : Type v} [Fintype W] [Fintype F] (H : Graph W F),
      H.Loopless → H.Cubic → H.Bridgeless → ∃ x, H.IsUnitFlow x) :
    ∃ x, G.IsUnitFlow x := by
  classical
  let H := G.deleteLoops
  have hH : H.Bridgeless := G.deleteLoops_bridgeless hG
  have hl : H.Loopless := fun e => e.property
  obtain ⟨x, hxnorm, hxdiv⟩ := hcubic (cycleExpansion H.cycleRotate)
    (H.cycleExpansion_loopless hH hl) (cycleExpansion_cubic H.cycleRotate)
    (H.cycleExpansion_bridgeless hH hl)
  let unit : Vec3 := EuclideanSpace.single 0 1
  let flow (e : E) : Vec3 :=
    if he : G.tail e ≠ G.head e then x (.inl ⟨e, he⟩) else unit
  refine ⟨flow, ?_, fun w => ?_⟩
  · intro e
    by_cases he : G.tail e ≠ G.head e
    · simpa [flow, he] using hxnorm (.inl ⟨e, he⟩)
    · rw [show flow e = unit from dite_eq_right he]
      simp [unit]
  · rw [← G.divergence_deleteLoops flow w]
    have hext : (fun e : G.NonloopEdge => flow e.val) = fun e => x (.inl e) := by
      funext e
      exact dite_eq_left e.property
    rw [hext]
    exact H.divergence_cycleExpansion x hxdiv w

end Graph
end JainFirst
