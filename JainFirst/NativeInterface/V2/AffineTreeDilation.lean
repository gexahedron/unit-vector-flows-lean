module

public import JainFirst.NativeInterface.V2.AffineTreeWidths
import all JainFirst.NativeInterface.V2.AffineTreeWidths
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.AffineSpliceCoordinates
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.TrackedCornerCharts
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Disc
import all JainFirst.Floer.Polygon

/-!
# Continuous dilation of each original edge

The original available gap and the continuously assembled child width
determine the exact affine coefficient at this edge.
-/

open Filter Function Set
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer EdgeContraction MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {T : DomainTree O}

/-- The dilation of this edge in the two original output frames. -/
def edgeDilation (T : DomainTree O) (hT : T.Valid) (p : Fin T.edges → ℝ) (e : Fin T.edges) : ℝ :=
  let g := inputGap (T.domain (T.parent e)) (T.slot e)
  (2 * oneNodeScale (p e)) * g / (g + T.assembledWidth hT p e.succ)

theorem edgeDilation_pos (T : DomainTree O) (hT : T.Valid) (p : Fin T.edges → ℝ)
    (hp : ∀ e, 0 ≤ p e) (e : Fin T.edges) (he : 0 < p e) : 0 < T.edgeDilation hT p e := by
  have hg := inputGap_pos (T.domain (T.parent e)) (T.slot e)
  have hw := assembledWidth_nonneg T hT p hp e.succ
  exact div_pos (mul_pos (mul_pos (by norm_num) (oneNodeScale_pos he)) hg) (add_pos_of_pos_of_nonneg hg hw)

theorem edgeDilation_zero (T : DomainTree O) (hT : T.Valid) (p : Fin T.edges → ℝ)
    (e : Fin T.edges) (he : p e = 0) : T.edgeDilation hT p e = 0 := by
  simp [edgeDilation, he, oneNodeScale_zero]

theorem edgeDilation_tendsto (T : DomainTree O) (hT : T.Valid)
    (ps : ℕ → Fin T.edges → ℝ) (p : Fin T.edges → ℝ) (hp : ∀ e, 0 ≤ p e)
    (hlim : ∀ e, Tendsto (fun k ↦ ps k e) atTop (𝓝 (p e))) (e : Fin T.edges) :
    Tendsto (fun k ↦ T.edgeDilation hT (ps k) e) atTop (𝓝 (T.edgeDilation hT p e)) := by
  let g := inputGap (T.domain (T.parent e)) (T.slot e)
  have hg : 0 < g := inputGap_pos _ _
  have hw := assembledWidth_tendsto T hT ps p hp hlim e.succ
  have hr := contDiff_oneNodeScale.continuous.continuousAt.tendsto.comp (hlim e)
  have hn : g + T.assembledWidth hT p e.succ ≠ 0 :=
    (add_pos_of_pos_of_nonneg hg (assembledWidth_nonneg T hT p hp e.succ)).ne'
  have h := ((hr.const_mul 2).mul_const g).div (tendsto_const_nhds.add hw) hn
  exact h.congr fun k ↦ Pi.div_apply _ _ k

private theorem inputGap_eq_of_heq {n m : ℕ} (h : n = m) {d : Domain n} {e : Domain m}
    (H : HEq d e) {i : Fin n} {j : Fin m} (hi : i.val = j.val) :
    inputGap d i = inputGap e j := by
  subst m
  rw [eq_of_heq H, Fin.ext hi]

private theorem inputGap_retained (hT : T.Valid) (a : Fin T.edges) (r : ℝ)
    (hr : 0 < r) (hr' : r < 1 / 2) (f : Fin (T.edges - 1))
    (hNotChild : T.parent (retainedEdges a f).val ≠ a.succ) :
    let U := (singleAffineContraction T hT a r hr hr').contraction.tree
    inputGap (U.domain (U.parent f)) (U.slot f) =
      inputGap (T.domain (T.parent (retainedEdges a f).val)) (T.slot (retainedEdges a f).val) := by
  let U := (singleAffineContraction T hT a r hr hr').contraction.tree
  let e := (retainedEdges a f).val
  let x := retainedNodalInput hT a f
  let D := sewnDomain hT a r hr hr'
  have hV : (retainedVertices a (U.parent f)).val = T.parent e := by
    change (retainedVertices a (contractVertex hT a (T.parent e))).val = _
    rw [retainedVertices_contractVertex, ite_eq_right hNotChild]
  change inputGap (U.domain (U.parent f)) (U.slot f) = inputGap (T.domain (T.parent e)) (T.slot e)
  by_cases hp : T.parent e = T.parent a
  · have hM := hV.trans hp
    have har : U.arity (U.parent f) = mergedArity a := ite_eq_left hM
    have hD : HEq (U.domain (U.parent f)) D :=
      contractEdge_domain_at_merge hT a D (U.parent f) hM
    let t := Fin.cast (congrArg T.arity hp) (T.slot e)
    have ht : t ≠ T.slot a := fun he ↦ (retainedEdges a f).property
      (hT.2.2.1 e a hp (congrArg Fin.val he))
    let j := spliceInput (T.slot a) (childArity_pos hT a) (.inl ⟨t, ht⟩)
    have hs : (U.slot f).val = j.val := contractInput_slot_parent hT a x hp
    have h1 : inputGap (U.domain (U.parent f)) (U.slot f) = inputGap D j :=
      inputGap_eq_of_heq har hD hs
    have h2 : inputGap D j = inputGap (T.domain (T.parent a)) t :=
      inputGap_merged_parent (T.domain (T.parent a)) (T.domain a.succ) (T.slot a)
        (childArity_pos hT a) r hr hr' ⟨t, ht⟩
    have h3 : inputGap (T.domain (T.parent a)) t = inputGap (T.domain (T.parent e)) (T.slot e) :=
      inputGap_eq_of_heq (congrArg T.arity hp.symm) (dependent_apply_heq T.domain hp.symm) rfl
    exact h1.trans (h2.trans h3)
  · have hCopy : (retainedVertices a (U.parent f)).val ≠ T.parent a := hV ▸ hp
    have har : U.arity (U.parent f) = T.arity (T.parent e) := by
      change contractedArity a (U.parent f) = _
      unfold contractedArity
      rw [ite_eq_right hCopy, hV]
    have hD : HEq (U.domain (U.parent f)) (T.domain (T.parent e)) := by
      change HEq (contractedDomain a D _) _
      unfold contractedDomain
      split
      · rename_i hh
        exact (hCopy hh).elim
      · exact (mpr_heq_of_sort_eq _ _).trans (dependent_apply_heq T.domain hV)
    have hs : (U.slot f).val = (T.slot e).val := contractInput_slot_other hT a x hNotChild hp
    exact inputGap_eq_of_heq har hD hs

private theorem edgeDilation_at_greatest (T : DomainTree O) (hT : T.Valid)
    (p : Fin T.edges → ℝ) (hp : ∀ e, 0 ≤ p e) (a : Fin T.edges)
    (ha : ∀ e, 0 < p e → e ≤ a) (haPos : 0 < p a) :
    T.edgeDilation hT p a =
      (childAffine (T.domain (T.parent a)) (T.domain a.succ) (T.slot a)
        (childArity_pos hT a) (oneNodeScale (p a)) (oneNodeScale_pos haPos)).scale := by
  rw [childAffine_scale_eq, edgeDilation, assembledWidth_child_of_greatest T hT p hp a ha]

private theorem edgeDilation_retained (T : DomainTree O) (hT : T.Valid)
    (p : Fin T.edges → ℝ) (hp : ∀ e, 0 ≤ p e) (a : Fin T.edges)
    (ha : ∀ e, 0 < p e → e ≤ a) (haPos : 0 < p a) (f : Fin (T.edges - 1))
    (hf : 0 < p (retainedEdges a f).val) :
    let A := singleAffineContraction T hT a (oneNodeScale (p a)) (oneNodeScale_pos haPos)
      ((oneNodeScale_lt _).trans (by norm_num))
    let U := A.contraction.tree
    let q (f : Fin U.edges) := p (retainedEdges a f).val
    U.edgeDilation A.contraction.valid q f = T.edgeDilation hT p (retainedEdges a f).val := by
  let r := oneNodeScale (p a)
  have hr : 0 < r := oneNodeScale_pos haPos
  have hr' : r < 1 / 2 := (oneNodeScale_lt _).trans (by norm_num)
  let A := singleAffineContraction T hT a r hr hr'
  let U := A.contraction.tree
  let e := (retainedEdges a f).val
  let q (f : Fin U.edges) := p (retainedEdges a f).val
  have hlt : e < a := lt_of_le_of_ne (ha e hf) (retainedEdges a f).property
  have hc : e.succ < a.succ := Fin.succ_lt_succ_iff.mpr hlt
  have hp' : T.parent e ≠ a.succ := ((hT.2.1 e).trans hc).ne
  have hGap := inputGap_retained hT a r hr hr' f hp'
  change inputGap (U.domain (U.parent f)) (U.slot f) = inputGap (T.domain (T.parent e)) (T.slot e) at hGap
  have hChild : A.contraction.vertex e.succ = f.succ := A.contraction.vertex_child f
  have hW := assembledWidth_step T hT p hp a ha haPos e.succ hc.ne
  change U.assembledWidth A.contraction.valid q (A.contraction.vertex e.succ) = _ at hW
  rw [hChild] at hW
  change U.edgeDilation A.contraction.valid q f = T.edgeDilation hT p e
  simp only [edgeDilation, hGap, hW, q, e]

private theorem between_eq {s t a b c d : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hScale : s = t) (hSource : a = b) (hTarget : c = d) :
    BoundaryAffine.between s a c hs = BoundaryAffine.between t b d ht := by
  subst t
  subst b
  subst d
  rfl

private def greatestSewn (T : DomainTree O) (p : Fin T.edges → ℝ) (hn : ¬∀ e, p e = 0) : Fin T.edges :=
  (Finset.univ.filter fun e : Fin T.edges ↦ p e ≠ 0).max' (by
    obtain ⟨e, he⟩ := not_forall.mp hn
    exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩⟩)

private theorem greatestSewn_pos (T : DomainTree O) (p : Fin T.edges → ℝ)
    (hp : ∀ e, 0 ≤ p e) (hn : ¬∀ e, p e = 0) : 0 < p (greatestSewn T p hn) := by
  let S := Finset.univ.filter (fun e : Fin T.edges ↦ p e ≠ 0)
  have he : p (greatestSewn T p hn) ≠ 0 :=
    (Finset.mem_filter.1 (Finset.max'_mem S _)).2
  exact lt_of_le_of_ne (hp _) he.symm

private theorem le_greatestSewn (T : DomainTree O) (p : Fin T.edges → ℝ)
    (hn : ¬∀ e, p e = 0) (e : Fin T.edges) (he : 0 < p e) : e ≤ greatestSewn T p hn :=
  Finset.le_max' _ e (Finset.mem_filter.2 ⟨Finset.mem_univ _, he.ne'⟩)

private theorem affineBounded_gauge_step (fuel : ℕ) (T : DomainTree O) (hT : T.Valid)
    (p : Fin T.edges → ℝ) (hp : ∀ e, 0 ≤ p e) (hF : T.edges ≤ fuel + 1)
    (hn : ¬∀ e, p e = 0) (v : Fin (T.edges + 1)) :
    let a := greatestSewn T p hn
    let A := singleAffineContraction T hT a (oneNodeScale (p a))
      (oneNodeScale_pos (greatestSewn_pos T p hp hn)) ((oneNodeScale_lt _).trans (by norm_num))
    let q (f : Fin A.contraction.tree.edges) := p (A.contraction.retained f).val
    let hFuel : A.contraction.tree.edges ≤ fuel := by
      change T.edges - 1 ≤ fuel
      omega
    (affineBounded (fuel + 1) T hT p hp hF).gauge v =
      (A.gauge v).trans ((affineBounded fuel A.contraction.tree A.contraction.valid q
        (fun e ↦ hp _) hFuel).gauge (A.contraction.vertex v)) := by
  dsimp only
  rw [affineBounded, dite_eq_right hn]
  rfl

set_option maxHeartbeats 1800000 in
private theorem affineBounded_dilation (fuel : ℕ) (T : DomainTree O) (hT : T.Valid)
    (p : Fin T.edges → ℝ) (hp : ∀ e, 0 ≤ p e) (hF : T.edges ≤ fuel) (e : Fin T.edges) (he : 0 < p e) :
    let G := (affineBounded fuel T hT p hp hF).gauge
    let F := (BoundaryAffine.between (T.edgeDilation hT p e) (T.firstFiniteCoordinate hT e.succ)
      (finiteCoordinate (T.domain (T.parent e)) (T.slot e)) (edgeDilation_pos T hT p hp e he)).gauge
    EqOn ((G (T.parent e)).invFun ∘ (G e.succ).toFun)
      ((outputFrame (T.domain (T.parent e))).invFun ∘ F.toFun ∘ (outputFrame (T.domain e.succ)).toFun)
      closedDisc := by
  dsimp only
  induction fuel generalizing T with
  | zero =>
    have h := e.isLt
    omega
  | succ fuel ih =>
    have hn : ¬∀ f, p f = 0 := fun h ↦ he.ne' (h e)
    let a := greatestSewn T p hn
    have haPos : 0 < p a := greatestSewn_pos T p hp hn
    have ha (f : Fin T.edges) (hf : 0 < p f) : f ≤ a := le_greatestSewn T p hn f hf
    let r := oneNodeScale (p a)
    have hr : 0 < r := oneNodeScale_pos haPos
    have hr' : r < 1 / 2 := (oneNodeScale_lt _).trans (by norm_num)
    let A := singleAffineContraction T hT a r hr hr'
    let U := A.contraction.tree
    let q (f : Fin U.edges) := p (A.contraction.retained f).val
    have hq (f : Fin U.edges) : 0 ≤ q f := hp _
    have hFuel : U.edges ≤ fuel := by
      change T.edges - 1 ≤ fuel
      omega
    let B := affineBounded fuel U A.contraction.valid q hq hFuel
    have hGauge (v : Fin (T.edges + 1)) :
        (affineBounded (fuel + 1) T hT p hp hF).gauge v =
          (A.gauge v).trans (B.gauge (A.contraction.vertex v)) :=
      affineBounded_gauge_step fuel T hT p hp hF hn v
    intro z hz
    by_cases hEq : e = a
    · subst e
      let F := childAffine (T.domain (T.parent a)) (T.domain a.succ) (T.slot a) (childArity_pos hT a) r hr
      have hScale : F.scale = T.edgeDilation hT p a := (edgeDilation_at_greatest T hT p hp a ha haPos).symm
      have hF' : F = BoundaryAffine.between (T.edgeDilation hT p a) (T.firstFiniteCoordinate hT a.succ)
          (finiteCoordinate (T.domain (T.parent a)) (T.slot a)) (edgeDilation_pos T hT p hp a he) :=
        between_eq F.scale_pos _ hScale rfl rfl
      have hv : A.contraction.vertex (T.parent a) = A.contraction.vertex a.succ :=
        (contractVertex_eq_iff hT a _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
      rw [Function.comp_apply, hGauge (T.parent a), hGauge a.succ]
      change (A.gauge (T.parent a)).invFun
          ((B.gauge (A.contraction.vertex (T.parent a))).invFun
            ((B.gauge (A.contraction.vertex a.succ)).toFun ((A.gauge a.succ).toFun z))) = _
      rw [hv, (B.gauge (A.contraction.vertex a.succ)).inverse.1 ((A.gauge a.succ).mapsTo_closed hz)]
      have hpA : A.gauge (T.parent a) = outputFrame (T.domain (T.parent a)) := by
        change sewnGauge hT a r hr (T.parent a) = _
        unfold sewnGauge
        rw [ite_eq_right (hT.2.1 a).ne, ite_eq_left rfl]
      have hcA : A.gauge a.succ = (outputFrame (T.domain a.succ)).trans F.gauge := by
        change sewnGauge hT a r hr a.succ = _
        unfold sewnGauge
        rw [ite_eq_left rfl]
        rfl
      rw [hpA, hcA, hF']
      rfl
    · have hlt : e < a := lt_of_le_of_ne (ha e he) hEq
      have hEC : e.succ < a.succ := Fin.succ_lt_succ_iff.mpr hlt
      have hc : e.succ ≠ a.succ := hEC.ne
      have hpA : T.parent e ≠ a.succ := ((hT.2.1 e).trans hEC).ne
      let f := A.contraction.retained.symm ⟨e, hEq⟩
      have hf : (A.contraction.retained f).val = e :=
        congrArg Subtype.val (A.contraction.retained.apply_symm_apply ⟨e, hEq⟩)
      have hqf : 0 < q f := by change 0 < p (A.contraction.retained f).val; rwa [hf]
      have hPar : A.contraction.vertex (T.parent e) = U.parent f := by
        have h := A.contraction.parent f
        rwa [hf] at h
      have hChild : A.contraction.vertex e.succ = f.succ := by
        have h := A.contraction.vertex_child f
        rwa [hf] at h
      have hB := ih U A.contraction.valid q hq hFuel f hqf
      have hNewScale : U.edgeDilation A.contraction.valid q f = T.edgeDilation hT p e := by
        have h := edgeDilation_retained T hT p hp a ha haPos f hqf
        change U.edgeDilation A.contraction.valid q f = T.edgeDilation hT p (A.contraction.retained f).val at h
        rwa [hf] at h
      have hNewSource : U.firstFiniteCoordinate A.contraction.valid f.succ = T.firstFiniteCoordinate hT e.succ := by
        have h := single_first_coordinate hT a r hr hr' e.succ hc
        change U.firstFiniteCoordinate A.contraction.valid (A.contraction.vertex e.succ) = _ at h
        rwa [hChild] at h
      have hNewTarget : finiteCoordinate (U.domain (U.parent f)) (U.slot f) =
          finiteCoordinate (T.domain (T.parent e)) (T.slot e) := by
        have hv : T.parent (retainedEdges a f).val ≠ a.succ := by
          change T.parent (A.contraction.retained f).val ≠ _
          rwa [hf]
        have h := single_node_coordinate hT a r hr hr' f hv
        change finiteCoordinate (U.domain (U.parent f)) (U.slot f) =
          finiteCoordinate (T.domain (T.parent (A.contraction.retained f).val))
            (T.slot (A.contraction.retained f).val) at h
        rwa [hf] at h
      have hFrameC : (outputFrame (U.domain f.succ)).toFun ((A.gauge e.succ).toFun z) =
          (outputFrame (T.domain e.succ)).toFun z := by
        have h := single_frame hT a r hr hr' e.succ hc z
        change (outputFrame (U.domain (A.contraction.vertex e.succ))).toFun ((A.gauge e.succ).toFun z) = _ at h
        rwa [hChild] at h
      have hEqP : EqOn ((A.gauge (T.parent e)).trans (outputFrame (U.domain (U.parent f)))).toFun
          (outputFrame (T.domain (T.parent e))).toFun closedDisc := by
        intro w _
        have h := single_frame hT a r hr hr' (T.parent e) hpA w
        change (outputFrame (U.domain (A.contraction.vertex (T.parent e)))).toFun
          ((A.gauge (T.parent e)).toFun w) = _ at h
        rwa [hPar] at h
      let F := (BoundaryAffine.between (T.edgeDilation hT p e) (T.firstFiniteCoordinate hT e.succ)
        (finiteCoordinate (T.domain (T.parent e)) (T.slot e)) (edgeDilation_pos T hT p hp e he)).gauge
      let w := F.toFun ((outputFrame (T.domain e.succ)).toFun z)
      have hw : w ∈ closedDisc := F.mapsTo_closed ((outputFrame (T.domain e.succ)).mapsTo_closed hz)
      have hMid := hB ((A.gauge e.succ).mapsTo_closed hz)
      change (B.gauge (U.parent f)).invFun ((B.gauge f.succ).toFun ((A.gauge e.succ).toFun z)) =
        (outputFrame (U.domain (U.parent f))).invFun
          ((BoundaryAffine.between (U.edgeDilation A.contraction.valid q f)
            (U.firstFiniteCoordinate A.contraction.valid f.succ)
            (finiteCoordinate (U.domain (U.parent f)) (U.slot f))
            (edgeDilation_pos U A.contraction.valid q hq f hqf)).gauge.toFun
              ((outputFrame (U.domain f.succ)).toFun ((A.gauge e.succ).toFun z))) at hMid
      rw [between_eq (edgeDilation_pos U A.contraction.valid q hq f hqf)
        (edgeDilation_pos T hT p hp e he) hNewScale hNewSource hNewTarget, hFrameC] at hMid
      change _ = (outputFrame (U.domain (U.parent f))).invFun w at hMid
      rw [Function.comp_apply, hGauge (T.parent e), hGauge e.succ]
      change (A.gauge (T.parent e)).invFun
        ((B.gauge (A.contraction.vertex (T.parent e))).invFun
          ((B.gauge (A.contraction.vertex e.succ)).toFun ((A.gauge e.succ).toFun z))) =
        (outputFrame (T.domain (T.parent e))).invFun w
      rw [hPar, hChild, hMid]
      exact inverse_eqOn_of_forward_eqOn _ _ hEqP hw

/-- The exact original-edge relative map at an arbitrary corner where that edge is sewn. -/
theorem affineContract_relative_dilation (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e) (e : Fin T.edges) (he : 0 < p.1 e) :
    let G := (T.affineContract hT p hp).gauge
    let F := (BoundaryAffine.between (T.edgeDilation hT p.1 e) (T.firstFiniteCoordinate hT e.succ)
      (finiteCoordinate (T.domain (T.parent e)) (T.slot e)) (edgeDilation_pos T hT p.1 hp e he)).gauge
    EqOn ((G (T.parent e)).invFun ∘ (G e.succ).toFun)
      ((outputFrame (T.domain (T.parent e))).invFun ∘ F.toFun ∘ (outputFrame (T.domain e.succ)).toFun)
      closedDisc :=
  affineBounded_dilation T.edges T hT p.1 hp le_rfl e he

end JainFirst.NativeInterface.V2.DomainTree

