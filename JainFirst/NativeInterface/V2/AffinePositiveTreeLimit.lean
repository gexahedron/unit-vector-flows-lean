module

public import JainFirst.NativeInterface.V2.AffineTreeContraction
public import JainFirst.NativeInterface.V2.AffineSpliceLimits
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.AffineSpliceLimits
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.OneNodeRecovery
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.TrackedCornerPlumbing
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Polygon

/-!
# Continuity of the affine tree recurrence at positive parameters

Every step is at the greatest original edge still present. The next
combinatorial tree depends only on the inherited marked flags and labels.
-/

open Filter Function Set
open scoped BigOperators Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open EdgeContraction MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

/-- Domain variation on one fixed rooted labelled tree. -/
@[expose] def withComponentDomains (T : DomainTree O) (d : ∀ v, Domain (T.arity v)) : DomainTree O :=
  {T with domain := d}

theorem withComponentDomains_valid {T : DomainTree O} (hT : T.Valid) (d : ∀ v, Domain (T.arity v)) :
    (T.withComponentDomains d).Valid := hT

private def lastEdge (T : DomainTree O) (hn : 0 < T.edges) : Fin T.edges :=
  ⟨T.edges - 1, by omega⟩

private theorem lastEdge_is_max {T : DomainTree O} (hn : 0 < T.edges) (i : Fin T.edges) :
    i ≤ lastEdge T hn := by
  have hi := i.isLt
  change i.val ≤ T.edges - 1
  omega

private theorem maxPositiveEdge_eq_last {T : DomainTree O} (hn : 0 < T.edges)
    (p : Fin T.edges → ℝ) (hp : ∀ e, 0 < p e)
    (hs : (Finset.univ.filter fun e : Fin T.edges ↦ p e ≠ 0).Nonempty) :
    (Finset.univ.filter fun e : Fin T.edges ↦ p e ≠ 0).max' hs = lastEdge T hn := by
  apply le_antisymm (lastEdge_is_max hn _)
  apply Finset.le_max'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hp _).ne'⟩

private theorem affineBounded_zeroEdges (fuel : ℕ) (T : DomainTree O) (hT : T.Valid)
    (p : Fin T.edges → ℝ) (hp : ∀ e, 0 ≤ p e) (hF : T.edges ≤ fuel) (hz : T.edges = 0) :
    (affineBounded fuel T hT p hp hF).contraction.tree = T := by
  cases fuel with
  | zero =>
    rw [affineBounded]
    rfl
  | succ fuel =>
    rw [affineBounded]
    have hall (e : Fin T.edges) : p e = 0 := by have h := e.isLt; omega
    rw [dite_eq_left hall]
    rfl

private def positiveStep (fuel : ℕ) (T : DomainTree O) (hT : T.Valid)
    (p : Fin T.edges → ℝ) (hp : ∀ e, 0 < p e) (hF : T.edges ≤ fuel + 1) (a : Fin T.edges) :
    AffineContraction T hT {e | p e = 0} := by
  let A := singleAffineContraction T hT a (oneNodeScale (p a))
    (oneNodeScale_pos (hp a)) ((oneNodeScale_lt _).trans (by norm_num))
  have hFuel : A.contraction.tree.edges ≤ fuel := by
    change T.edges - 1 ≤ fuel
    omega
  exact A.trans (fun e he ↦ ((hp e).ne' he).elim)
    (affineBounded fuel A.contraction.tree A.contraction.valid
      (fun e ↦ p (A.contraction.retained e).val) (fun e ↦ (hp _).le) hFuel)

private theorem affineBounded_positiveStep (fuel : ℕ) (T : DomainTree O) (hT : T.Valid)
    (p : Fin T.edges → ℝ) (hp : ∀ e, 0 < p e) (hF : T.edges ≤ fuel + 1) (hn : 0 < T.edges) :
    affineBounded (fuel + 1) T hT p (fun e ↦ (hp e).le) hF = positiveStep fuel T hT p hp hF (lastEdge T hn) := by
  rw [affineBounded]
  have hne : ¬(∀ e, p e = 0) := fun h ↦ (hp (lastEdge T hn)).ne' (h _)
  rw [dite_eq_right hne]
  let sewn := Finset.univ.filter (fun e : Fin T.edges ↦ p e ≠ 0)
  have hs : sewn.Nonempty := ⟨lastEdge T hn, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hp _).ne'⟩⟩
  change positiveStep fuel T hT p hp hF (sewn.max' hs) = _
  exact congrArg (positiveStep fuel T hT p hp hF) (maxPositiveEdge_eq_last hn p hp hs)

private theorem affineBounded_pos_step (fuel : ℕ) (T : DomainTree O) (hT : T.Valid)
    (p : Fin T.edges → ℝ) (hp : ∀ e, 0 < p e) (hF : T.edges ≤ fuel + 1) (hn : 0 < T.edges) :
    let a := lastEdge T hn
    let A := singleAffineContraction T hT a (oneNodeScale (p a))
      (oneNodeScale_pos (hp a)) ((oneNodeScale_lt _).trans (by norm_num))
    let q (e : Fin A.contraction.tree.edges) := p (A.contraction.retained e).val
    let hA : A.contraction.tree.edges ≤ fuel := by
      change T.edges - 1 ≤ fuel
      omega
    (affineBounded (fuel + 1) T hT p (fun e ↦ (hp e).le) hF).contraction.tree =
      (affineBounded fuel A.contraction.tree A.contraction.valid q (fun e ↦ (hp _).le) hA).contraction.tree := by
  exact congrArg (fun A ↦ A.contraction.tree) (affineBounded_positiveStep fuel T hT p hp hF hn)

private theorem affineBounded_pos_gauge (fuel : ℕ) (T : DomainTree O) (hT : T.Valid)
    (p : Fin T.edges → ℝ) (hp : ∀ e, 0 < p e) (hF : T.edges ≤ fuel + 1) (hn : 0 < T.edges)
    (v : Fin (T.edges + 1)) :
    let a := lastEdge T hn
    let A := singleAffineContraction T hT a (oneNodeScale (p a))
      (oneNodeScale_pos (hp a)) ((oneNodeScale_lt _).trans (by norm_num))
    let q (e : Fin A.contraction.tree.edges) := p (A.contraction.retained e).val
    let hA : A.contraction.tree.edges ≤ fuel := by
      change T.edges - 1 ≤ fuel
      omega
    (affineBounded (fuel + 1) T hT p (fun e ↦ (hp e).le) hF).gauge v =
      (A.gauge v).trans ((affineBounded fuel A.contraction.tree A.contraction.valid q
        (fun e ↦ (hp _).le) hA).gauge (A.contraction.vertex v)) := by
  exact congrArg (fun A ↦ A.gauge v) (affineBounded_positiveStep fuel T hT p hp hF hn)

private theorem continuous_domainCast {n m : ℕ} (h : n = m) :
    Continuous ((congrArg Domain h).mpr : Domain m → Domain n) := by
  subst m
  exact continuous_id

private theorem contractedDomains_tendsto {T : DomainTree O} (hT : T.Valid) (a : Fin T.edges)
    {ds : ℕ → ∀ v, Domain (T.arity v)} (hd : ∀ v, Tendsto (fun k ↦ ds k v) atTop (𝓝 (T.domain v)))
    {rs : ℕ → ℝ} {r : ℝ} (hr : Tendsto rs atTop (𝓝 r)) (hrs : ∀ k, 0 < rs k)
    (hrs' : ∀ k, rs k < 1 / 2) (hr₀ : 0 < r) (hr₀' : r < 1 / 2)
    (v : Fin (T.edges - 1 + 1)) :
    let Ts (k : ℕ) := T.withComponentDomains (ds k)
    let f (k : ℕ) := sewnDomain (withComponentDomains_valid hT (ds k))
      (T := Ts k) a (rs k) (hrs k) (hrs' k)
    Tendsto (fun k ↦ contractedDomain (T := Ts k) a (f k) v) atTop
      (𝓝 (contractedDomain (T := T) a (sewnDomain hT a r hr₀ hr₀') v)) := by
  let Ts (k : ℕ) := T.withComponentDomains (ds k)
  let f (k : ℕ) := sewnDomain (withComponentDomains_valid hT (ds k))
    (T := Ts k) a (rs k) (hrs k) (hrs' k)
  let D := sewnDomain hT a r hr₀ hr₀'
  change Tendsto (fun k ↦ contractedDomain (T := Ts k) a (f k) v) atTop
    (𝓝 (contractedDomain (T := T) a D v))
  by_cases hv : (retainedVertices (T := T) a v).val = T.parent a
  · have hcast : contractedArity (T := T) a v = mergedArity (T := T) a := ite_eq_left hv
    have hm : Tendsto f atTop (𝓝 D) :=
      mergedDomain_tendsto_positive (hd (T.parent a)) (hd a.succ) hr (T.slot a)
        (childArity_pos hT a) hrs hrs' hr₀ hr₀'
    let C : Domain (mergedArity (T := T) a) → Domain (contractedArity (T := T) a v) :=
      (congrArg Domain hcast).mpr
    have hC : Continuous C := continuous_domainCast hcast
    have hl (k : ℕ) : contractedDomain (T := Ts k) a (f k) v = C (f k) := by
      unfold contractedDomain
      exact dite_eq_left hv
    have h0 : contractedDomain (T := T) a D v = C D := by
      unfold contractedDomain
      exact dite_eq_left hv
    rw [h0]
    simpa only [Function.comp_def, ← hl] using hC.continuousAt.tendsto.comp hm
  · let w := (retainedVertices (T := T) a v).val
    have hcast : contractedArity (T := T) a v = T.arity w := ite_eq_right hv
    let C : Domain (T.arity w) → Domain (contractedArity (T := T) a v) :=
      (congrArg Domain hcast).mpr
    have hC : Continuous C := continuous_domainCast hcast
    have hl (k : ℕ) : contractedDomain (T := Ts k) a (f k) v = C (ds k w) := by
      unfold contractedDomain
      exact dite_eq_right hv
    have h0 : contractedDomain (T := T) a D v = C (T.domain w) := by
      unfold contractedDomain
      exact dite_eq_right hv
    rw [h0]
    simpa only [Function.comp_def, ← hl] using hC.continuousAt.tendsto.comp (hd w)

set_option maxHeartbeats 1600000 in
private theorem affineBounded_positive_family (fuel : ℕ) (T : DomainTree O) (hT : T.Valid)
    (ds : ℕ → ∀ v, Domain (T.arity v))
    (hd : ∀ v, Tendsto (fun k ↦ ds k v) atTop (𝓝 (T.domain v)))
    (ps : ℕ → Fin T.edges → ℝ) (p : Fin T.edges → ℝ)
    (hps : ∀ k e, 0 < ps k e) (hp : ∀ e, 0 < p e)
    (hlim : ∀ e, Tendsto (fun k ↦ ps k e) atTop (𝓝 (p e))) (hF : T.edges ≤ fuel) :
    let U := (affineBounded fuel T hT p (fun e ↦ (hp e).le) hF).contraction.tree
    let Us (k : ℕ) := (affineBounded fuel (T.withComponentDomains (ds k)) (withComponentDomains_valid hT _)
      (ps k) (fun e ↦ (hps k e).le) hF).contraction.tree
    ∃ es : ℕ → ∀ v, Domain (U.arity v),
      (∀ k, Us k = U.withComponentDomains (es k)) ∧
      ∀ v, Tendsto (fun k ↦ es k v) atTop (𝓝 (U.domain v)) := by
  dsimp only
  induction fuel generalizing T with
  | zero =>
    have hz : T.edges = 0 := Nat.eq_zero_of_le_zero hF
    rw [affineBounded_zeroEdges 0 T hT p (fun e ↦ (hp e).le) hF hz]
    refine ⟨ds, fun k ↦ ?_, hd⟩
    exact affineBounded_zeroEdges 0 (T.withComponentDomains (ds k)) (withComponentDomains_valid hT _)
      (ps k) (fun e ↦ (hps k e).le) hF hz
  | succ fuel ih =>
    by_cases hz : T.edges = 0
    · rw [affineBounded_zeroEdges (fuel + 1) T hT p (fun e ↦ (hp e).le) hF hz]
      refine ⟨ds, fun k ↦ ?_, hd⟩
      exact affineBounded_zeroEdges (fuel + 1) (T.withComponentDomains (ds k)) (withComponentDomains_valid hT _)
        (ps k) (fun e ↦ (hps k e).le) hF hz
    · have hn : 0 < T.edges := Nat.pos_of_ne_zero hz
      let a := lastEdge T hn
      let A := singleAffineContraction T hT a (oneNodeScale (p a))
        (oneNodeScale_pos (hp a)) ((oneNodeScale_lt _).trans (by norm_num))
      let W := A.contraction.tree
      let Ts (k : ℕ) := T.withComponentDomains (ds k)
      let As (k : ℕ) := singleAffineContraction (Ts k) (withComponentDomains_valid hT (ds k)) a
        (oneNodeScale (ps k a)) (oneNodeScale_pos (hps k a))
        ((oneNodeScale_lt _).trans (by norm_num))
      let ws (k : ℕ) (v : Fin (W.edges + 1)) : Domain (W.arity v) := (As k).contraction.tree.domain v
      let q (e : Fin W.edges) := p (A.contraction.retained e).val
      let qs (k : ℕ) (e : Fin W.edges) := ps k (A.contraction.retained e).val
      have hq (e : Fin W.edges) : 0 < q e := hp _
      have hqs (k : ℕ) (e : Fin W.edges) : 0 < qs k e := hps k _
      have hConv (e : Fin W.edges) : Tendsto (fun k ↦ qs k e) atTop (𝓝 (q e)) := hlim _
      have hFuel : W.edges ≤ fuel := by
        change T.edges - 1 ≤ fuel
        omega
      have hScale : Tendsto (fun k ↦ oneNodeScale (ps k a)) atTop (𝓝 (oneNodeScale (p a))) :=
        contDiff_oneNodeScale.continuous.continuousAt.tendsto.comp (hlim a)
      have hDom (v : Fin (W.edges + 1)) : Tendsto (fun k ↦ ws k v) atTop (𝓝 (W.domain v)) :=
        contractedDomains_tendsto hT a hd hScale (fun k ↦ oneNodeScale_pos (hps k a))
          (fun k ↦ (oneNodeScale_lt _).trans (by norm_num)) (oneNodeScale_pos (hp a))
          ((oneNodeScale_lt _).trans (by norm_num)) v
      have hStep := affineBounded_pos_step fuel T hT p hp hF hn
      change (affineBounded (fuel + 1) T hT p (fun e ↦ (hp e).le) hF).contraction.tree =
        (affineBounded fuel W A.contraction.valid q (fun e ↦ (hq e).le) hFuel).contraction.tree at hStep
      rw [hStep]
      obtain ⟨es, hEss, he⟩ := ih W A.contraction.valid ws hDom qs q hqs hq hConv hFuel
      refine ⟨es, fun k ↦ ?_, he⟩
      have hk := affineBounded_pos_step fuel (Ts k) (withComponentDomains_valid hT _) (ps k) (hps k) hF hn
      change (affineBounded (fuel + 1) (Ts k) (withComponentDomains_valid hT _) (ps k)
          (fun e ↦ (hps k e).le) hF).contraction.tree =
        (affineBounded fuel (W.withComponentDomains (ws k))
          (withComponentDomains_valid A.contraction.valid _) (qs k) (fun e ↦ (hqs k e).le) hFuel).contraction.tree at hk
      exact hk.trans (hEss k)

/-- The fully sewn recurrence has a fixed labelled shape and actual converging domains. -/
theorem affineContract_positive_family (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (seq : ℕ → SewingParameters T.edges b) (p : SewingParameters T.edges b)
    (hseq : ∀ k, SewingPositive (seq k)) (hp : SewingPositive p)
    (hlim : Tendsto seq atTop (𝓝 p)) :
    let U := (T.affineContract hT p (fun e ↦ (hp e).le)).contraction.tree
    let Us (k : ℕ) := (T.affineContract hT (seq k) (fun e ↦ (hseq k e).le)).contraction.tree
    ∃ es : ℕ → ∀ v, Domain (U.arity v),
      (∀ k, Us k = U.withComponentDomains (es k)) ∧
      ∀ v, Tendsto (fun k ↦ es k v) atTop (𝓝 (U.domain v)) := by
  have hlim' (e : Fin T.edges) : Tendsto (fun k ↦ (seq k).1 e) atTop (𝓝 (p.1 e)) :=
    ((continuous_apply e).comp continuous_fst).continuousAt.tendsto.comp hlim
  exact affineBounded_positive_family T.edges T hT (fun _ ↦ T.domain)
    (fun _ ↦ tendsto_const_nhds) (fun k ↦ (seq k).1) p.1 hseq hp hlim' le_rfl

end JainFirst.NativeInterface.V2.DomainTree

