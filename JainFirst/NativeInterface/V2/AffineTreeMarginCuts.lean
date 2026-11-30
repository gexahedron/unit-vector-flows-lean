module

public import JainFirst.NativeInterface.V2.AffineSpliceMargin
public import JainFirst.NativeInterface.V2.AffineTreeCuts
import all JainFirst.NativeInterface.V2.AffineSpliceMargin
import all JainFirst.NativeInterface.V2.AffineTreeCuts
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.TrackedCornerCharts
import all JainFirst.NativeInterface.V2.TrackedCornerPlumbing
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-!
Use the strictly inset neck at each actual splice. These cuts have the
same contracted component domains and gauges. Their images cover each
actual fibre at every corner.
-/

open Complex Function Set

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open EdgeContraction MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

private def singleMarginRegion (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) (v : Fin (T.edges + 1)) : Set ℂ :=
  (singleAffineCutFamily T hT a r hr hr').region v ∩
    (if v = T.parent a then
      {z | innerRadiusWithMargin (T.domain (T.parent a)) (T.slot a) r <
        ‖rootOffset (T.domain (T.parent a)) (T.slot a) r ((outputFrame (T.domain (T.parent a))).toFun z)‖}
    else univ)

private theorem singleMarginRegion_nonparent (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) (v : Fin (T.edges + 1)) (hv : v ≠ T.parent a) :
    singleMarginRegion T hT a r hr hr' v = (singleAffineCutFamily T hT a r hr hr').region v := by
  simp only [singleMarginRegion, ite_eq_right hv, inter_univ]

private theorem singleMarginRegion_parent (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) :
    singleMarginRegion T hT a r hr hr' (T.parent a) = parentCutWithMargin (T.domain (T.parent a)) (T.slot a) r := by
  have hOld : (singleAffineCutFamily T hT a r hr hr').region (T.parent a) =
      parentCut (T.domain (T.parent a)) (T.slot a) r := by
    change singleCutRegion T hT a r hr (T.parent a) = _
    rw [singleCutRegion, ite_eq_right (hT.2.1 a).ne, ite_eq_left rfl]
  rw [singleMarginRegion, ite_eq_left rfl, hOld]
  ext z
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨parentCutWithMargin_subset _ _ _ hr h, h.2⟩⟩

private theorem singleMarginRegion_child (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) :
    singleMarginRegion T hT a r hr hr' a.succ =
      childCut (T.domain (T.parent a)) (T.domain a.succ) (T.slot a) (childArity_pos hT a) r hr := by
  rw [singleMarginRegion_nonparent T hT a r hr hr' a.succ (hT.2.1 a).ne']
  change singleCutRegion T hT a r hr a.succ = _
  rw [singleCutRegion, ite_eq_left rfl]

private theorem marginImage_parent (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) :
    ((singleAt T hT a r hr hr').gauge (T.parent a)).toFun '' singleMarginRegion T hT a r hr hr' (T.parent a) =
      parentCutImageWithMargin (T.domain (T.parent a)) (T.slot a) r := by
  rw [singleMarginRegion_parent T hT a r hr hr']
  change (sewnGauge hT a r hr (T.parent a)).toFun '' _ = _
  rw [sewnGauge, ite_eq_right (hT.2.1 a).ne, ite_eq_left rfl]
  rfl

private theorem marginImage_child (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) :
    ((singleAt T hT a r hr hr').gauge a.succ).toFun '' singleMarginRegion T hT a r hr hr' a.succ =
      childCutImage (T.domain (T.parent a)) (T.domain a.succ) (T.slot a) (childArity_pos hT a) r hr := by
  rw [singleMarginRegion_nonparent T hT a r hr hr' a.succ (hT.2.1 a).ne']
  exact singleImage_child T hT a r hr hr'

private theorem singleMarginOverlap_in_neck (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) {x y : ℂ}
    (hx : x ∈ singleMarginRegion T hT a r hr hr' (T.parent a))
    (hy : y ∈ singleMarginRegion T hT a r hr hr' a.succ)
    (he : ((singleAt T hT a r hr hr').gauge (T.parent a)).toFun x =
      ((singleAt T hT a r hr hr').gauge a.succ).toFun y) :
    let N := cutNeckWithMargin (T.domain (T.parent a)) (T.domain a.succ) (T.slot a) (childArity_pos hT a) r hr hr'
    ((singleAt T hT a r hr hr').gauge (T.parent a)).toFun x ∈ N ∧
      ((singleAt T hT a r hr hr').gauge a.succ).toFun y ∈ N := by
  let A := singleAt T hT a r hr hr'
  have hxI : (A.gauge (T.parent a)).toFun x ∈ parentCutImageWithMargin (T.domain (T.parent a)) (T.slot a) r := by
    rw [← marginImage_parent T hT a r hr hr']
    exact ⟨x, hx, rfl⟩
  have hyI : (A.gauge a.succ).toFun y ∈
      childCutImage (T.domain (T.parent a)) (T.domain a.succ) (T.slot a) (childArity_pos hT a) r hr := by
    rw [← marginImage_child T hT a r hr hr']
    exact ⟨y, hy, rfl⟩
  have hN : (A.gauge (T.parent a)).toFun x ∈
      cutNeckWithMargin (T.domain (T.parent a)) (T.domain a.succ) (T.slot a) (childArity_pos hT a) r hr hr' := by
    rw [← cutImages_withMargin_overlap]
    exact ⟨hxI, he.symm ▸ hyI⟩
  exact ⟨hN, he ▸ hN⟩

/-- The actual one-step cut with strict room around every inherited input. -/
def singleAffineMarginCutFamily (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) :
    AffineCutFamily (singleAffineContraction T hT a r hr (hr'.trans (by norm_num))) := by
  let A := singleAt T hT a r hr hr'
  let C := singleAffineCutFamily T hT a r hr hr'
  let R := singleMarginRegion T hT a r hr hr'
  let N := cutNeckWithMargin (T.domain (T.parent a)) (T.domain a.succ) (T.slot a) (childArity_pos hT a) r hr hr'
  refine
    { region := R
      thin := fun v ↦ if v = a.succ ∨ v = T.parent a then R v ∩ (A.gauge v).toFun ⁻¹' N else ∅
      region_subset_surface := fun v z hz ↦ C.region_subset_surface v hz.1
      thin_subset_region := ?_
      mapsTo := fun v z hz ↦ C.mapsTo v hz.1
      overlap_thin := ?_
      covers := ?_ }
  · intro v
    split
    · exact inter_subset_left
    · exact empty_subset _
  · intro v w x y hne hfibre hx hy he
    change contractVertex hT a v = contractVertex hT a w at hfibre
    rcases (contractVertex_eq_iff hT a _ _).mp hfibre with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hne h).elim
    · obtain ⟨hn₁, hn₂⟩ := singleMarginOverlap_in_neck T hT a r hr hr' hx hy he
      rw [ite_eq_left (Or.inr rfl), ite_eq_left (Or.inl rfl)]
      exact ⟨⟨hx, hn₁⟩, ⟨hy, hn₂⟩⟩
    · obtain ⟨hn₂, hn₁⟩ := singleMarginOverlap_in_neck T hT a r hr hr' hy hx he.symm
      rw [ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl)]
      exact ⟨⟨hx, hn₁⟩, ⟨hy, hn₂⟩⟩
  · intro w z hz
    by_cases hw : A.contraction.vertex (T.parent a) = w
    · have hD : (A.contraction.tree.domain w).surface =
          (sewnDomain hT a r hr (hr'.trans (by norm_num))).surface := by
        rw [← hw]
        exact singleSurface_parent T hT a r hr hr'
      have hCover := cutImages_withMargin_cover (T.domain (T.parent a)) (T.domain a.succ) (T.slot a)
        (childArity_pos hT a) r hr hr'
      rw [← marginImage_parent T hT a r hr hr', ← marginImage_child T hT a r hr hr'] at hCover
      have hmem : z ∈ ((A.gauge (T.parent a)).toFun '' R (T.parent a)) ∪ ((A.gauge a.succ).toFun '' R a.succ) := by
        rw [hCover]
        exact hD ▸ hz
      rcases hmem with h | h
      · obtain ⟨x, hx, he⟩ := h
        exact ⟨T.parent a, hw, x, hx, he⟩
      · obtain ⟨x, hx, he⟩ := h
        exact ⟨a.succ, (singleAt_vertex_child T hT a r hr hr').trans hw, x, hx, he⟩
    · obtain ⟨v, hv, x, hx, he⟩ := C.covers w z hz
      have hne : v ≠ T.parent a := fun h ↦ hw (h ▸ hv)
      refine ⟨v, hv, x, ?_, he⟩
      change x ∈ singleMarginRegion T hT a r hr hr' v
      rwa [singleMarginRegion_nonparent T hT a r hr hr' v hne]

theorem singleAffineMarginCutFamily_region_parent (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) :
    (T.singleAffineMarginCutFamily hT a r hr hr').region (T.parent a) =
      parentCutWithMargin (T.domain (T.parent a)) (T.slot a) r := singleMarginRegion_parent T hT a r hr hr'

theorem singleAffineMarginCutFamily_region_child (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) :
    (T.singleAffineMarginCutFamily hT a r hr hr').region a.succ =
      childCut (T.domain (T.parent a)) (T.domain a.succ) (T.slot a)
        ((by decide : (1 : ℕ) ≤ 2).trans (hT.1 a.succ)) r hr := singleMarginRegion_child T hT a r hr hr'

theorem singleAffineMarginCutFamily_region_other (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) (v : Fin (T.edges + 1)) (hP : v ≠ T.parent a)
    (hC : v ≠ a.succ) : (T.singleAffineMarginCutFamily hT a r hr hr').region v = (T.domain v).surface := by
  change singleMarginRegion T hT a r hr hr' v = _
  rw [singleMarginRegion_nonparent T hT a r hr hr' v hP]
  change singleCutRegion T hT a r hr v = _
  rw [singleCutRegion, ite_eq_right hC, ite_eq_right hP]

theorem singleAffineMarginCutFamily_overlap (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) :
    let C := T.singleAffineMarginCutFamily hT a r hr hr'
    C.image (T.parent a) ∩ C.image a.succ =
      cutNeckWithMargin (T.domain (T.parent a)) (T.domain a.succ) (T.slot a)
        ((by decide : (1 : ℕ) ≤ 2).trans (hT.1 a.succ)) r hr hr' := by
  change ((singleAt T hT a r hr hr').gauge (T.parent a)).toFun '' singleMarginRegion T hT a r hr hr' (T.parent a) ∩
    ((singleAt T hT a r hr hr').gauge a.succ).toFun '' singleMarginRegion T hT a r hr hr' a.succ = _
  rw [marginImage_parent T hT a r hr hr', marginImage_child T hT a r hr hr']
  exact cutImages_withMargin_overlap _ _ _ _ _ _ hr'

private def affineBoundedMarginCuts : (fuel : ℕ) → (T : DomainTree O) → (hT : T.Valid) →
    (p : Fin T.edges → ℝ) → (hp : ∀ e, 0 ≤ p e) → (hF : T.edges ≤ fuel) →
    AffineCutFamily (affineBounded fuel T hT p hp hF)
  | 0, T, hT, p, hp, hF => by
    rw [affineBounded]
    exact identityCutFamily T hT _ _
  | fuel + 1, T, hT, p, hp, hF => by
    classical
    rw [affineBounded]
    split
    · exact identityCutFamily T hT _ _
    · rename_i hall
      let sewn := Finset.univ.filter (fun e : Fin T.edges ↦ p e ≠ 0)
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
      have hFuel : A.contraction.tree.edges ≤ fuel := by
        change T.edges - 1 ≤ fuel
        omega
      exact (T.singleAffineMarginCutFamily hT a r hr hr').trans hsub
        (affineBoundedMarginCuts fuel A.contraction.tree A.contraction.valid
          (fun e ↦ p (A.contraction.retained e).val) (fun e ↦ hp (A.contraction.retained e).val) hFuel)

/-- The recursively inset cuts on the actual affine fibre at any nonnegative parameter. -/
def affineMarginCutFamily (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e) : AffineCutFamily (T.affineContract hT p hp) :=
  affineBoundedMarginCuts T.edges T hT p.1 hp le_rfl

end JainFirst.NativeInterface.V2.DomainTree
