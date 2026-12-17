module

public import JainFirst.NativeInterface.V2.AffineTreeContraction
public import JainFirst.NativeInterface.V2.AffineSpliceCuts
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.AffineSpliceCuts
import all JainFirst.NativeInterface.V2.TrackedCornerCharts
import all JainFirst.NativeInterface.V2.TrackedCornerPlumbing
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.TwoEdgeCorner
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Disc
import all JainFirst.Floer.Polygon

/-!
Cut the actual domains of the affine contraction recurrence. At successive
splices the original cut regions are restricted by the inverse image of
the next cut. Their images cover each resulting fibre at every corner.
-/

open Complex Function Set Metric
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer EdgeContraction MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {T : DomainTree O} {hT : T.Valid}

/-- Cut regions on the original components with respect to this actual
affine contraction. Coverage is in each of its specified target fibres. -/
structure AffineCutFamily {keep : Set (Fin T.edges)} (A : AffineContraction T hT keep) where
  region : Fin (T.edges + 1) → Set ℂ
  thin : Fin (T.edges + 1) → Set ℂ
  region_subset_surface : ∀ v, region v ⊆ (T.domain v).surface
  thin_subset_region : ∀ v, thin v ⊆ region v
  mapsTo : ∀ v, MapsTo (A.gauge v).toFun (region v) (A.contraction.tree.domain (A.contraction.vertex v)).surface
  overlap_thin : ∀ {v w x y}, v ≠ w → A.contraction.vertex v = A.contraction.vertex w →
    x ∈ region v → y ∈ region w → (A.gauge v).toFun x = (A.gauge w).toFun y →
      x ∈ thin v ∧ y ∈ thin w
  covers : ∀ w z, z ∈ (A.contraction.tree.domain w).surface →
    ∃ v, A.contraction.vertex v = w ∧ ∃ x ∈ region v, (A.gauge v).toFun x = z

namespace AffineCutFamily

variable {step keep : Set (Fin T.edges)}
variable {A : AffineContraction T hT keep}

/-- The exact image of one of the original cut components. -/
def image (C : AffineCutFamily A) (v : Fin (T.edges + 1)) : Set ℂ :=
  (A.gauge v).toFun '' C.region v

theorem image_subset_surface (C : AffineCutFamily A) (v : Fin (T.edges + 1)) :
    C.image v ⊆ (A.contraction.tree.domain (A.contraction.vertex v)).surface := by
  rintro _ ⟨x, hx, rfl⟩
  exact C.mapsTo v hx

/-- The image of all cut patches in a fibre is its entire actual surface. -/
theorem fibre_cover (C : AffineCutFamily A) (w : Fin (A.contraction.tree.edges + 1)) :
    (⋃ v : {v // A.contraction.vertex v = w}, C.image v.val) =
      (A.contraction.tree.domain w).surface := by
  ext z
  constructor
  · intro hz
    obtain ⟨v, hv⟩ := mem_iUnion.mp hz
    have h := C.image_subset_surface v.val hv
    rwa [v.property] at h
  · intro hz
    obtain ⟨v, hv, x, hx, h⟩ := C.covers w z hz
    exact mem_iUnion.mpr ⟨⟨v, hv⟩, x, hx, h⟩

theorem injOn_region (C : AffineCutFamily A) (v : Fin (T.edges + 1)) :
    InjOn (A.gauge v).toFun (C.region v) :=
  (A.gauge v).inverse.1.injOn.mono (fun _ hz ↦ (C.region_subset_surface v hz).1)

variable {A₁ : AffineContraction T hT step} (hsub : keep ⊆ step)
variable {B : AffineContraction A₁.contraction.tree A₁.contraction.valid
  (A₁.contraction.pullbackKeep keep)}

/-- Restrict each cut chart by the inverse image of the next cut chart in
its actual target fibre. Both sets of thin regions restrict to this cut. -/
def trans (C : AffineCutFamily A₁) (D : AffineCutFamily B) :
    AffineCutFamily (A₁.trans hsub B) where
  region v := C.region v ∩ (A₁.gauge v).toFun ⁻¹' D.region (A₁.contraction.vertex v)
  thin v :=
    (C.region v ∩ (A₁.gauge v).toFun ⁻¹' D.region (A₁.contraction.vertex v)) ∩
      (C.thin v ∪ (A₁.gauge v).toFun ⁻¹' D.thin (A₁.contraction.vertex v))
  region_subset_surface v _ hz := C.region_subset_surface v hz.1
  thin_subset_region _ _ hz := hz.1
  mapsTo v _ hz := D.mapsTo (A₁.contraction.vertex v) hz.2
  overlap_thin := by
    intro v w x y hne htarget hx hy he
    change (B.gauge (A₁.contraction.vertex v)).toFun ((A₁.gauge v).toFun x) =
      (B.gauge (A₁.contraction.vertex w)).toFun ((A₁.gauge w).toFun y) at he
    by_cases hmid : A₁.contraction.vertex v = A₁.contraction.vertex w
    · rw [← hmid] at he
      have hxS := C.mapsTo v hx.1
      have hyS := C.mapsTo w hy.1
      have h := (B.gauge (A₁.contraction.vertex v)).inverse.1.injOn hxS.1 hyS.1 he
      obtain ⟨htx, hty⟩ := C.overlap_thin hne hmid hx.1 hy.1 h
      exact ⟨⟨hx, Or.inl htx⟩, ⟨hy, Or.inl hty⟩⟩
    · obtain ⟨htx, hty⟩ := D.overlap_thin hmid htarget hx.2 hy.2 he
      exact ⟨⟨hx, Or.inr htx⟩, ⟨hy, Or.inr hty⟩⟩
  covers w z hz := by
    obtain ⟨u, hu, y, hy, hyz⟩ := D.covers w z hz
    obtain ⟨v, hv, x, hx, hxy⟩ := C.covers u y (D.region_subset_surface u hy)
    refine ⟨v, ?_, x, ⟨hx, ?_⟩, ?_⟩
    · change B.contraction.vertex (A₁.contraction.vertex v) = w
      rwa [hv]
    · change (A₁.gauge v).toFun x ∈ D.region (A₁.contraction.vertex v)
      rwa [hxy, hv]
    · change (B.gauge (A₁.contraction.vertex v)).toFun ((A₁.gauge v).toFun x) = z
      rwa [hxy, hv]

theorem trans_image (C : AffineCutFamily A₁) (D : AffineCutFamily B) (v : Fin (T.edges + 1)) :
    (C.trans hsub D).image v =
      (B.gauge (A₁.contraction.vertex v)).toFun '' (C.image v ∩ D.region (A₁.contraction.vertex v)) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(A₁.gauge v).toFun x, ⟨⟨x, hx.1, rfl⟩, hx.2⟩, rfl⟩
  · rintro ⟨_, ⟨⟨x, hx, rfl⟩, hD⟩, rfl⟩
    exact ⟨x, ⟨hx, hD⟩, rfl⟩

/-- An overlap in a common intermediate fibre is restricted by the next
cut and carried by that fibre's actual gauge. -/
theorem trans_overlap_of_same_fibre (C : AffineCutFamily A₁) (D : AffineCutFamily B)
    (v w : Fin (T.edges + 1)) (hvw : A₁.contraction.vertex v = A₁.contraction.vertex w) :
    (C.trans hsub D).image v ∩ (C.trans hsub D).image w =
      (B.gauge (A₁.contraction.vertex v)).toFun ''
        ((C.image v ∩ C.image w) ∩ D.region (A₁.contraction.vertex v)) := by
  rw [trans_image hsub C D v, trans_image hsub C D w, ← hvw]
  let s := D.region (A₁.contraction.vertex v)
  change _ = _ '' ((C.image v ∩ C.image w) ∩ s)
  have hs : s ⊆ closedDisc := fun z hz ↦ (D.region_subset_surface _ hz).1
  have hinj := (B.gauge (A₁.contraction.vertex v)).inverse.1.injOn
  rw [← hinj.image_inter (inter_subset_right.trans hs) (inter_subset_right.trans hs)]
  congr 1
  ext z
  simp only [mem_inter_iff]
  tauto

end AffineCutFamily

private def identityCutFamily (T : DomainTree O) (hT : T.Valid) (keep : Set (Fin T.edges))
    (hall : ∀ e, e ∈ keep) : AffineCutFamily (affineIdentity T hT keep hall) where
  region v := (T.domain v).surface
  thin _ := ∅
  region_subset_surface _ := Subset.rfl
  thin_subset_region _ := empty_subset _
  mapsTo _ := mapsTo_id _
  overlap_thin hne h := (hne h).elim
  covers w z hz := ⟨w, rfl, z, hz, rfl⟩

private abbrev singleAt (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) :=
  singleAffineContraction T hT a r hr (hr'.trans (by norm_num))

private theorem singleAt_vertex_child (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) :
    (singleAt T hT a r hr hr').contraction.vertex a.succ =
      (singleAt T hT a r hr hr').contraction.vertex (T.parent a) :=
  (contractVertex_eq_iff hT a a.succ (T.parent a)).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))

private theorem singleSurface_parent (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) :
    let A := singleAt T hT a r hr hr'
    (A.contraction.tree.domain (A.contraction.vertex (T.parent a))).surface =
      (sewnDomain hT a r hr (hr'.trans (by norm_num))).surface := by
  let D := sewnDomain hT a r hr (hr'.trans (by norm_num))
  let w := contractVertex hT a (T.parent a)
  have hw : (retainedVertices a w).val = T.parent a := by
    change (retainedVertices a (contractVertex hT a (T.parent a))).val = _
    rw [retainedVertices_contractVertex, ite_eq_right (hT.2.1 a).ne]
  have ha : (contractEdge hT a D).arity w = mergedArity a := ite_eq_left hw
  have hd := contractEdge_domain_at_merge hT a D w hw
  exact TwoEdgeCorner.surface_eq_of_heq_domains ha hd

private theorem singleSurface_other (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) (v : Fin (T.edges + 1))
    (hC : v ≠ a.succ) (hP : v ≠ T.parent a) :
    let A := singleAt T hT a r hr hr'
    (A.contraction.tree.domain (A.contraction.vertex v)).surface = (T.domain v).surface := by
  let D := sewnDomain hT a r hr (hr'.trans (by norm_num))
  let w := contractVertex hT a v
  have hw : (retainedVertices a w).val = v := by
    change (retainedVertices a (contractVertex hT a v)).val = _
    rw [retainedVertices_contractVertex, ite_eq_right hC]
  have hne : (retainedVertices a w).val ≠ T.parent a := hw ▸ hP
  have ha : (contractEdge hT a D).arity w = T.arity v := by
    change contractedArity a w = _
    unfold contractedArity
    rw [ite_eq_right hne, hw]
  have hd : HEq ((contractEdge hT a D).domain w) (T.domain v) := by
    change HEq (contractedDomain a D w) (T.domain v)
    unfold contractedDomain
    split
    · rename_i hn
      exact (hne hn).elim
    · exact (mpr_heq_of_sort_eq _ _).trans (dependent_apply_heq T.domain hw)
  exact TwoEdgeCorner.surface_eq_of_heq_domains ha hd

private def singleCutRegion (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (r : ℝ) (hr : 0 < r) (v : Fin (T.edges + 1)) : Set ℂ :=
  if v = a.succ then
    childCut (T.domain (T.parent a)) (T.domain a.succ) (T.slot a) (childArity_pos hT a) r hr
  else if v = T.parent a then parentCut (T.domain (T.parent a)) (T.slot a) r
  else (T.domain v).surface

private theorem singleCutRegion_subset (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (r : ℝ) (hr : 0 < r) (v : Fin (T.edges + 1)) :
    singleCutRegion T hT a r hr v ⊆ (T.domain v).surface := by
  intro z hz
  by_cases hv : v = a.succ
  · subst v
    rw [singleCutRegion, ite_eq_left rfl] at hz
    exact hz.1
  · by_cases hp : v = T.parent a
    · subst v
      rw [singleCutRegion, ite_eq_right hv, ite_eq_left rfl] at hz
      exact hz.1
    · rwa [singleCutRegion, ite_eq_right hv, ite_eq_right hp] at hz

private theorem singleCutRegion_mapsTo (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) (v : Fin (T.edges + 1)) :
    let A := singleAt T hT a r hr hr'
    MapsTo (A.gauge v).toFun (singleCutRegion T hT a r hr v)
      (A.contraction.tree.domain (A.contraction.vertex v)).surface := by
  let A := singleAt T hT a r hr hr'
  change MapsTo (A.gauge v).toFun (singleCutRegion T hT a r hr v)
    (A.contraction.tree.domain (A.contraction.vertex v)).surface
  by_cases hv : v = a.succ
  · subst v
    rw [singleAt_vertex_child T hT a r hr hr', singleSurface_parent T hT a r hr hr']
    change MapsTo (sewnGauge hT a r hr a.succ).toFun (singleCutRegion T hT a r hr a.succ) _
    rw [sewnGauge, ite_eq_left rfl, singleCutRegion, ite_eq_left rfl]
    exact childCut_mapsTo _ _ _ _ _ _ hr'
  · by_cases hp : v = T.parent a
    · subst v
      rw [singleSurface_parent T hT a r hr hr']
      change MapsTo (sewnGauge hT a r hr (T.parent a)).toFun (singleCutRegion T hT a r hr (T.parent a)) _
      rw [sewnGauge, ite_eq_right hv, ite_eq_left rfl, singleCutRegion, ite_eq_right hv, ite_eq_left rfl]
      exact parentCut_mapsTo _ _ _ _ _ _ hr'
    · rw [singleSurface_other T hT a r hr hr' v hv hp]
      change MapsTo (sewnGauge hT a r hr v).toFun (singleCutRegion T hT a r hr v) _
      rw [sewnGauge, ite_eq_right hv, ite_eq_right hp, singleCutRegion, ite_eq_right hv, ite_eq_right hp]
      exact mapsTo_id _

private theorem singleImage_parent (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) :
    ((singleAt T hT a r hr hr').gauge (T.parent a)).toFun ''
      singleCutRegion T hT a r hr (T.parent a) =
      parentCutImage (T.domain (T.parent a)) (T.slot a) r := by
  change (sewnGauge hT a r hr (T.parent a)).toFun '' singleCutRegion T hT a r hr (T.parent a) = _
  have hne : T.parent a ≠ a.succ := (hT.2.1 a).ne
  rw [sewnGauge, ite_eq_right hne, ite_eq_left rfl, singleCutRegion, ite_eq_right hne, ite_eq_left rfl]
  rfl

private theorem singleImage_child (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) :
    ((singleAt T hT a r hr hr').gauge a.succ).toFun '' singleCutRegion T hT a r hr a.succ =
      childCutImage (T.domain (T.parent a)) (T.domain a.succ) (T.slot a) (childArity_pos hT a) r hr := by
  change (sewnGauge hT a r hr a.succ).toFun '' singleCutRegion T hT a r hr a.succ = _
  rw [sewnGauge, ite_eq_left rfl, singleCutRegion, ite_eq_left rfl]
  rfl

private theorem singleOverlap_mem_neck (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) {x y : ℂ}
    (hx : x ∈ singleCutRegion T hT a r hr (T.parent a)) (hy : y ∈ singleCutRegion T hT a r hr a.succ)
    (he : ((singleAt T hT a r hr hr').gauge (T.parent a)).toFun x =
      ((singleAt T hT a r hr hr').gauge a.succ).toFun y) :
    let N := cutNeck (T.domain (T.parent a)) (T.domain a.succ) (T.slot a) (childArity_pos hT a) r hr hr'
    ((singleAt T hT a r hr hr').gauge (T.parent a)).toFun x ∈ N ∧
      ((singleAt T hT a r hr hr').gauge a.succ).toFun y ∈ N := by
  let A := singleAt T hT a r hr hr'
  have hxI : (A.gauge (T.parent a)).toFun x ∈ parentCutImage (T.domain (T.parent a)) (T.slot a) r := by
    rw [← singleImage_parent T hT a r hr hr']
    exact ⟨x, hx, rfl⟩
  have hyI : (A.gauge a.succ).toFun y ∈
      childCutImage (T.domain (T.parent a)) (T.domain a.succ) (T.slot a) (childArity_pos hT a) r hr := by
    rw [← singleImage_child T hT a r hr hr']
    exact ⟨y, hy, rfl⟩
  have hn : (A.gauge (T.parent a)).toFun x ∈
      cutNeck (T.domain (T.parent a)) (T.domain a.succ) (T.slot a) (childArity_pos hT a) r hr hr' := by
    rw [← cutImages_overlap]
    exact ⟨hxI, he.symm ▸ hyI⟩
  exact ⟨hn, he ▸ hn⟩

/-- The two sewn components receive the actual affine cuts. All other
components keep their whole punctured surfaces. -/
def singleAffineCutFamily (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) :
    AffineCutFamily (singleAffineContraction T hT a r hr (hr'.trans (by norm_num))) := by
  let A := singleAt T hT a r hr hr'
  let D := sewnDomain hT a r hr (hr'.trans (by norm_num))
  let R := singleCutRegion T hT a r hr
  let N := cutNeck (T.domain (T.parent a)) (T.domain a.succ) (T.slot a) (childArity_pos hT a) r hr hr'
  refine
    { region := R
      thin := fun v ↦ if v = a.succ ∨ v = T.parent a then R v ∩ (A.gauge v).toFun ⁻¹' N else ∅
      region_subset_surface := singleCutRegion_subset T hT a r hr
      thin_subset_region := ?_
      mapsTo := singleCutRegion_mapsTo T hT a r hr hr'
      overlap_thin := ?_
      covers := ?_ }
  · intro v
    split
    · exact inter_subset_left
    · exact empty_subset _
  · intro v w x y hne hfibre hx hy he
    change contractVertex hT a v = contractVertex hT a w at hfibre
    rcases (contractVertex_eq_iff hT a v w).mp hfibre with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hne h).elim
    · obtain ⟨h₁, h₂⟩ := singleOverlap_mem_neck T hT a r hr hr' hx hy he
      rw [ite_eq_left (Or.inr rfl), ite_eq_left (Or.inl rfl)]
      exact ⟨⟨hx, h₁⟩, ⟨hy, h₂⟩⟩
    · obtain ⟨h₂, h₁⟩ := singleOverlap_mem_neck T hT a r hr hr' hy hx he.symm
      rw [ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl)]
      exact ⟨⟨hx, h₁⟩, ⟨hy, h₂⟩⟩
  · intro w z hz
    have hChild := singleAt_vertex_child T hT a r hr hr'
    by_cases hw : A.contraction.vertex (T.parent a) = w
    · have hS : (A.contraction.tree.domain w).surface = D.surface := by
        rw [← hw]
        exact singleSurface_parent T hT a r hr hr'
      have hzD : z ∈ D.surface := hS ▸ hz
      have hCover := cutImages_cover (T.domain (T.parent a)) (T.domain a.succ) (T.slot a)
        (childArity_pos hT a) r hr hr'
      rw [← singleImage_parent T hT a r hr hr', ← singleImage_child T hT a r hr hr'] at hCover
      have hmem : z ∈ ((A.gauge (T.parent a)).toFun '' R (T.parent a)) ∪ ((A.gauge a.succ).toFun '' R a.succ) := by
        rwa [hCover]
      rcases hmem with h | h
      · obtain ⟨x, hx, he⟩ := h
        exact ⟨T.parent a, hw, x, hx, he⟩
      · obtain ⟨x, hx, he⟩ := h
        exact ⟨a.succ, hChild.trans hw, x, hx, he⟩
    · let v := A.contraction.origin w
      have hv : A.contraction.vertex v = w := A.contraction.vertex_origin w
      have hp : v ≠ T.parent a := fun h ↦ hw (h ▸ hv)
      have hc : v ≠ a.succ := fun h ↦ hw (hChild.symm.trans (h ▸ hv))
      have hS := singleSurface_other T hT a r hr hr' v hc hp
      change (A.contraction.tree.domain (A.contraction.vertex v)).surface = (T.domain v).surface at hS
      rw [hv] at hS
      have hz' : z ∈ R v := by
        change z ∈ singleCutRegion T hT a r hr v
        rw [singleCutRegion, ite_eq_right hc, ite_eq_right hp]
        exact hS ▸ hz
      refine ⟨v, hv, z, hz', ?_⟩
      change (sewnGauge hT a r hr v).toFun z = _
      rw [sewnGauge, ite_eq_right hc, ite_eq_right hp]
      rfl

/-- The actual one-step overlap is exactly the concentric affine neck. -/
theorem singleAffineCutFamily_overlap (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 4) :
    let C := singleAffineCutFamily T hT a r hr hr'
    C.image (T.parent a) ∩ C.image a.succ =
      cutNeck (T.domain (T.parent a)) (T.domain a.succ) (T.slot a)
        ((by decide : (1 : ℕ) ≤ 2).trans (hT.1 a.succ)) r hr hr' := by
  change ((singleAt T hT a r hr hr').gauge (T.parent a)).toFun '' singleCutRegion T hT a r hr (T.parent a) ∩
    ((singleAt T hT a r hr hr').gauge a.succ).toFun '' singleCutRegion T hT a r hr a.succ = _
  rw [singleImage_parent T hT a r hr hr', singleImage_child T hT a r hr hr']
  exact cutImages_overlap _ _ _ _ _ _ hr'

private def affineBoundedCuts : (fuel : ℕ) → (T : DomainTree O) → (hT : T.Valid) →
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
      exact (singleAffineCutFamily T hT a r hr hr').trans hsub
        (affineBoundedCuts fuel A.contraction.tree A.contraction.valid
          (fun e ↦ p (A.contraction.retained e).val) (fun e ↦ hp (A.contraction.retained e).val) hFuel)

/-- The constructed cut patches of an arbitrary stable tree at every
nonnegative point of the actual affine family. -/
def affineCutFamily (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e) :
    AffineCutFamily (T.affineContract hT p hp) :=
  affineBoundedCuts T.edges T hT p.1 hp le_rfl

private theorem region_eq_of_heq {keep : Set (Fin T.edges)}
    {A B : AffineContraction T hT keep} {C : AffineCutFamily A} {D : AffineCutFamily B}
    (h : A = B) (hCD : HEq C D) (v : Fin (T.edges + 1)) : C.region v = D.region v := by
  cases h
  cases hCD
  rfl

/-- At the deepest corner each cut region is the entire original surface. -/
theorem affineCutFamily_nodal_region (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e) (hzero : SewingNodal p)
    (v : Fin (T.edges + 1)) : (T.affineCutFamily hT p hp).region v = (T.domain v).surface := by
  have h (fuel : ℕ) (hF : T.edges ≤ fuel) :
      (affineBoundedCuts fuel T hT p.1 hp hF).region v = (T.domain v).surface := by
    cases fuel with
    | zero => rw [affineBoundedCuts]; rfl
    | succ fuel =>
      have hz : ∀ e : Fin T.edges, p.1 e = 0 := hzero
      have hA : affineBounded (fuel + 1) T hT p.1 hp hF = affineIdentity T hT _ hz := by
        simp only [affineBounded, dite_eq_left hz]
      have hCD : HEq (affineBoundedCuts (fuel + 1) T hT p.1 hp hF)
          (identityCutFamily T hT {e | p.1 e = 0} hz) := by
        simp only [affineBoundedCuts, dite_eq_left hz]
        exact (mpr_heq_of_sort_eq _ _).trans (mpr_heq_of_sort_eq _ _)
      exact region_eq_of_heq hA hCD v
  exact h T.edges le_rfl

end JainFirst.NativeInterface.V2.DomainTree
