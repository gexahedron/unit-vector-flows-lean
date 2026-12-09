module

public import JainFirst.NativeInterface.V2.AffineTreeMarginCuts
public import JainFirst.NativeInterface.V2.AffineCutExclusiveGerms
public import JainFirst.NativeInterface.V2.AffineSpliceExclusiveGerms
import all JainFirst.NativeInterface.V2.AffineTreeMarginCuts
import all JainFirst.NativeInterface.V2.AffineCutExclusiveGerms
import all JainFirst.NativeInterface.V2.AffineTreeCuts
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-! Each surviving flag owns a full exclusive surface germ at every actual affine corner. -/

open Filter Function Set
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open EdgeContraction MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

section Single

variable (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges) (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4)

local notation "A" => singleAt T hT a r hr hr'
local notation "C" => T.singleAffineMarginCutFamily hT a r hr hr'

private theorem exclusiveImage_parent : (C).exclusiveImage (T.parent a) = (C).image (T.parent a) \ (C).image a.succ := by
  ext z
  constructor
  · intro hz
    exact ⟨hz.1, (C).exclusiveImage_avoids (hT.2.1 a).ne' (singleAt_vertex_child T hT a r hr hr') hz⟩
  · intro hz
    refine ⟨hz.1, fun u hne hfibre hu ↦ ?_⟩
    change contractVertex hT a u = contractVertex hT a (T.parent a) at hfibre
    rcases (contractVertex_eq_iff hT a _ _).mp hfibre with he | ⟨_, he⟩ | ⟨he, _⟩
    · exact hne he
    · exact (hT.2.1 a).ne he
    · exact hz.2 (he ▸ hu)

private theorem exclusiveImage_child : (C).exclusiveImage a.succ = (C).image a.succ \ (C).image (T.parent a) := by
  ext z
  constructor
  · intro hz
    exact ⟨hz.1, (C).exclusiveImage_avoids (hT.2.1 a).ne (singleAt_vertex_child T hT a r hr hr').symm hz⟩
  · intro hz
    refine ⟨hz.1, fun u hne hfibre hu ↦ ?_⟩
    change contractVertex hT a u = contractVertex hT a a.succ at hfibre
    rcases (contractVertex_eq_iff hT a _ _).mp hfibre with he | ⟨he, _⟩ | ⟨he, _⟩
    · exact hne he
    · exact hz.2 (he ▸ hu)
    · exact hne he

private theorem exclusiveImage_other (v : Fin (T.edges + 1)) (hP : v ≠ T.parent a) (hC : v ≠ a.succ) :
    (C).exclusiveImage v = (T.domain v).surface := by
  have he : (C).exclusiveImage v = (C).image v := by
    ext z
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun u hne hfibre _ ↦ ?_⟩⟩
    change contractVertex hT a u = contractVertex hT a v at hfibre
    rcases (contractVertex_eq_iff hT a _ _).mp hfibre with he | ⟨_, he⟩ | ⟨_, he⟩
    · exact hne he
    · exact hC he
    · exact hP he
  rw [he, AffineCutFamily.image, singleAffineMarginCutFamily_region_other T hT a r hr hr' v hP hC]
  change (sewnGauge hT a r hr v).toFun '' (T.domain v).surface = _
  rw [sewnGauge, ite_eq_right hC, ite_eq_right hP]
  exact image_id _

theorem singleAffineMarginCutFamily_exclusiveInputGerms : (C).ExclusiveInputGerms := by
  rintro ⟨⟨v, i⟩, hx⟩
  change (C).exclusiveImage v ∈ 𝓝[((A).contraction.tree.domain ((A).contraction.vertex v)).surface]
    (((A).gauge v).toFun ((T.domain v).puncture i.succ))
  by_cases hC : v = a.succ
  · subst v
    rw [exclusiveImage_child T hT a r hr hr', singleAt_vertex_child T hT a r hr hr',
      singleSurface_parent T hT a r hr hr']
    change (((A).gauge a.succ).toFun '' singleMarginRegion T hT a r hr hr' a.succ) \
      (((A).gauge (T.parent a)).toFun '' singleMarginRegion T hT a r hr hr' (T.parent a)) ∈
      𝓝[(sewnDomain hT a r hr (hr'.trans (by norm_num))).surface]
        ((sewnGauge hT a r hr a.succ).toFun ((T.domain a.succ).puncture i.succ))
    rw [marginImage_child T hT a r hr hr', marginImage_parent T hT a r hr hr', sewnGauge, ite_eq_left rfl]
    exact childCutImage_exclusive_input _ _ _ _ _ _ hr' i
  · by_cases hP : v = T.parent a
    · subst v
      have hi : i ≠ T.slot a := by
        intro he
        subst i
        exact hx a (by simp) rfl
      rw [exclusiveImage_parent T hT a r hr hr', singleSurface_parent T hT a r hr hr']
      change (((A).gauge (T.parent a)).toFun '' singleMarginRegion T hT a r hr hr' (T.parent a)) \
        (((A).gauge a.succ).toFun '' singleMarginRegion T hT a r hr hr' a.succ) ∈
        𝓝[(sewnDomain hT a r hr (hr'.trans (by norm_num))).surface]
          ((sewnGauge hT a r hr (T.parent a)).toFun ((T.domain (T.parent a)).puncture i.succ))
      rw [marginImage_parent T hT a r hr hr', marginImage_child T hT a r hr hr', sewnGauge,
        ite_eq_right (hT.2.1 a).ne, ite_eq_left rfl]
      exact parentCutImageWithMargin_exclusive_input _ _ _ _ _ _ hr' i hi
    · rw [exclusiveImage_other T hT a r hr hr' v hP hC, singleSurface_other T hT a r hr hr' v hC hP]
      exact self_mem_nhdsWithin

theorem singleAffineMarginCutFamily_exclusiveOutputGerms : (C).ExclusiveOutputGerms := by
  intro w
  let v := (A).contraction.origin w
  have hv : (A).contraction.vertex v = w := (A).contraction.vertex_origin w
  have hout : ((A).gauge v).toFun ((T.domain v).puncture 0) = ((A).contraction.tree.domain w).puncture 0 := by
    have h := (A).outputPoint_eq v
    rwa [hv] at h
  have hC : v ≠ a.succ := (retainedVertices a w).property
  change (C).exclusiveImage v ∈ 𝓝[((A).contraction.tree.domain w).surface] (((A).contraction.tree.domain w).puncture 0)
  rw [← hout, ← hv]
  by_cases hP : v = T.parent a
  · rw [hP, exclusiveImage_parent T hT a r hr hr', singleSurface_parent T hT a r hr hr']
    change (((A).gauge (T.parent a)).toFun '' singleMarginRegion T hT a r hr hr' (T.parent a)) \
      (((A).gauge a.succ).toFun '' singleMarginRegion T hT a r hr hr' a.succ) ∈
      𝓝[(sewnDomain hT a r hr (hr'.trans (by norm_num))).surface]
        ((sewnGauge hT a r hr (T.parent a)).toFun ((T.domain (T.parent a)).puncture 0))
    rw [marginImage_parent T hT a r hr hr', marginImage_child T hT a r hr hr', sewnGauge,
      ite_eq_right (hT.2.1 a).ne, ite_eq_left rfl, outputFrame_output]
    exact parentCutImageWithMargin_exclusive_output _ _ _ _ _ _ hr'
  · rw [exclusiveImage_other T hT a r hr hr' v hP hC, singleSurface_other T hT a r hr hr' v hC hP]
    exact self_mem_nhdsWithin

end Single

private theorem identityCutFamily_exclusiveGerms (T : DomainTree O) (hT : T.Valid) (keep : Set (Fin T.edges))
    (hall : ∀ e, e ∈ keep) :
    let C := identityCutFamily T hT keep hall
    C.ExclusiveInputGerms ∧ C.ExclusiveOutputGerms := by
  have h (v : Fin (T.edges + 1)) (z : ℂ) :
      (identityCutFamily T hT keep hall).exclusiveImage v ∈ 𝓝[(T.domain v).surface] z := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ⟨⟨x, hx, rfl⟩, fun u hne hfibre _ ↦ hne hfibre⟩
  exact ⟨fun x ↦ h x.val.1 _, fun w ↦ h w _⟩

private theorem exclusiveGerms_congr {T : DomainTree O} {hT : T.Valid} {keep : Set (Fin T.edges)}
    {A B : AffineContraction T hT keep} {C : AffineCutFamily A} {D : AffineCutFamily B}
    (h : A = B) (hCD : HEq C D) :
    (C.ExclusiveInputGerms ∧ C.ExclusiveOutputGerms) ↔ (D.ExclusiveInputGerms ∧ D.ExclusiveOutputGerms) := by
  cases h
  cases hCD
  rfl

private theorem affineBoundedMarginCuts_exclusiveGerms (fuel : ℕ) (T : DomainTree O) (hT : T.Valid)
    (p : Fin T.edges → ℝ) (hp : ∀ e, 0 ≤ p e) (hF : T.edges ≤ fuel) :
    let C := affineBoundedMarginCuts fuel T hT p hp hF
    C.ExclusiveInputGerms ∧ C.ExclusiveOutputGerms := by
  induction fuel generalizing T with
  | zero =>
    rw [affineBoundedMarginCuts]
    exact identityCutFamily_exclusiveGerms _ _ _ _
  | succ fuel ih =>
    classical
    by_cases hall : ∀ e, p e = 0
    · let A := affineIdentity T hT {e | p e = 0} hall
      let D := identityCutFamily T hT {e | p e = 0} hall
      have hA : affineBounded (fuel + 1) T hT p hp hF = A := by
        simp only [affineBounded, dite_eq_left hall, A]
      have hD : HEq (affineBoundedMarginCuts (fuel + 1) T hT p hp hF) D := by
        simp only [affineBoundedMarginCuts, dite_eq_left hall, D]
        exact (mpr_heq_of_sort_eq _ _).trans (mpr_heq_of_sort_eq _ _)
      exact (exclusiveGerms_congr hA hD).mpr (identityCutFamily_exclusiveGerms _ _ _ _)
    · let sewn := Finset.univ.filter (fun e : Fin T.edges ↦ p e ≠ 0)
      have hn : sewn.Nonempty := by
        obtain ⟨e, he⟩ := not_forall.mp hall
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
      let a := sewn.max' hn
      have ha : p a ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem sewn hn)).2
      let r := oneNodeScale (p a)
      have hr : 0 < r := oneNodeScale_pos (lt_of_le_of_ne (hp a) ha.symm)
      have hr' : r < 1 / 4 := oneNodeScale_lt _
      let A := singleAt T hT a r hr hr'
      have hsub : {e | p e = 0} ⊆ {e | e ≠ a} := fun e he hEq ↦ ha (hEq ▸ he)
      let q (e : Fin A.contraction.tree.edges) := p (A.contraction.retained e).val
      have hq (e : Fin A.contraction.tree.edges) : 0 ≤ q e := hp _
      have hFuel : A.contraction.tree.edges ≤ fuel := by
        change T.edges - 1 ≤ fuel
        omega
      let B := affineBounded fuel A.contraction.tree A.contraction.valid q hq hFuel
      let C := singleAffineMarginCutFamily T hT a r hr hr'
      let D := affineBoundedMarginCuts fuel A.contraction.tree A.contraction.valid q hq hFuel
      have hA : affineBounded (fuel + 1) T hT p hp hF = A.trans hsub B := by
        rw [affineBounded, dite_eq_right hall]
      have hCD : HEq (affineBoundedMarginCuts (fuel + 1) T hT p hp hF) (C.trans hsub D) := by
        simp only [affineBoundedMarginCuts, dite_eq_right hall]
        exact (mpr_heq_of_sort_eq _ _).trans (mpr_heq_of_sort_eq _ _)
      have hI : C.ExclusiveInputGerms := singleAffineMarginCutFamily_exclusiveInputGerms T hT a r hr hr'
      have hO : C.ExclusiveOutputGerms := singleAffineMarginCutFamily_exclusiveOutputGerms T hT a r hr hr'
      obtain ⟨hDI, hDO⟩ := ih A.contraction.tree A.contraction.valid q hq hFuel
      exact (exclusiveGerms_congr hA hCD).mpr
        ⟨C.trans_exclusiveInputGerms hsub D hI hDI, C.trans_exclusiveOutputGerms hsub D hO hDO⟩

/-- At every nonnegative corner parameter, the actual surviving ends lie in the
exclusive cut image of their original component. -/
theorem affineMarginCutFamily_exclusiveGerms (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e) :
    let C := T.affineMarginCutFamily hT p hp
    C.ExclusiveInputGerms ∧ C.ExclusiveOutputGerms :=
  affineBoundedMarginCuts_exclusiveGerms T.edges T hT p.1 hp le_rfl

end JainFirst.NativeInterface.V2.DomainTree

