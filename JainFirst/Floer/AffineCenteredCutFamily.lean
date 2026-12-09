module

public import JainFirst.Floer.AffineCenteredTreeRegions
public import JainFirst.Floer.AffineTreeCenteredMargins
public import JainFirst.NativeInterface.V2.AffineTreeCuts
public import JainFirst.NativeInterface.V2.AffineTreeParent
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.Floer.AffineTreeCenteredMargins
import all JainFirst.Floer.AffineTreeNeckHamiltonian
import all JainFirst.NativeInterface.V2.AffineTreePatches
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.Coherence

/-! Actual centered cut regions on the positive affine parent with simultaneous end radii. -/

public noncomputable section

open Complex Function Metric Set TauCeti

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

variable {O : Type} (T : DomainTree O) (hT : T.Valid) {b : ℕ} (R : T.AffineTreeEndRadii hT)
  (p : SewingParameters T.edges b) (hp : SewingPositive p)

local notation "A₀" => T.affineContract hT p (fun e ↦ le_of_lt (hp e))
local notation "S" => PolygonDomain.surface (T.affineParentDomain hT p hp)
local notation "distance" => T.affineCenteredNodeDistance hT p (fun e ↦ le_of_lt (hp e))

/-- The outer cut in the actual parent lies in the prescribed input cap. -/
def affineCenteredOuterCollar (e : Fin T.edges) : Set ℂ :=
  {y | y ∈ S ∧ distance e y < T.affineEdgeOuterRadius hT R e}

/-- The closed inner collar is the transported child output radius. -/
def affineCenteredInnerCollar (e : Fin T.edges) : Set ℂ :=
  {y | y ∈ S ∧ distance e y ≤ T.edgeDilation hT p.1 e * (R e.succ).output}

/-- The actual common-parent image of a retained source. -/
def affineCenteredImageRegion (v : Fin (T.edges + 1)) : Set ℂ :=
  S ∩ T.rootedCollarRegion (T.affineCenteredOuterCollar hT R p hp) (T.affineCenteredInnerCollar hT R p hp) v

private theorem fibreSurface_eq_positiveSurface (v : Fin (T.edges + 1)) :
    ((A₀).contraction.tree.domain ((A₀).contraction.vertex v)).surface = S := by
  rw [affinePositiveVertex_eq_zero T hT p hp ((A₀).contraction.vertex v), ← affineParentDomain_surface T hT p hp]

private theorem outer_within_parentOutput {v : Fin (T.edges + 1)} (e : Fin T.edges) (he : T.parent e = v)
    {y : ℂ} (hy : y ∈ T.affineCenteredOuterCollar hT R p hp e) :
    ‖outputHalfPlaneCoordinate (T.domain v) (((A₀).gauge v).invFun y) -
      (finiteCoordinate (T.domain v) (T.affineFirstInput hT v) : ℂ)‖ < (R v).output := by
  subst v
  exact (R (T.parent e)).inputCap_within_outputRadius (T.slot e) hy.2.le

private theorem affineCenteredCollars_nested (e f : Fin T.edges) (hef : T.parent f = e.succ) :
    T.affineCenteredOuterCollar hT R p hp f ⊆ T.affineCenteredInnerCollar hT R p hp e := by
  intro y hy
  refine ⟨hy.1,?_⟩
  have hY : y ∈ ((A₀).contraction.tree.domain ((A₀).contraction.vertex e.succ)).surface := by
    rw [T.fibreSurface_eq_positiveSurface hT p hp e.succ]
    exact hy.1
  have hBound := T.outer_within_parentOutput hT R p hp f hef hy
  have hD := T.affineContract_neckCoordinate_on_fibre hT p (fun i ↦ (hp i).le) e (hp e) y hY
  change distance e y = _ at hD
  rw [hD]
  exact (mul_lt_mul_of_pos_left hBound (edgeDilation_pos T hT p.1 (fun i ↦ (hp i).le) e (hp e))).le

private theorem inputFlags_caps_disjoint (z : Fin (T.edges + 1) → ℂ) {i j : T.InputFlag}
    (hV : i.1 = j.1) (hne : i ≠ j)
    (hi : ‖z i.1 - (finiteCoordinate (T.domain i.1) i.2 : ℂ)‖ ≤ (R i.1).input i.2)
    (hj : ‖z j.1 - (finiteCoordinate (T.domain j.1) j.2 : ℂ)‖ ≤ (R j.1).input j.2) : False := by
  rcases i with ⟨v,i⟩
  rcases j with ⟨w,j⟩
  change v = w at hV
  subst w
  have hij : i ≠ j := by
    intro h
    subst j
    exact hne rfl
  exact (R v).inputCaps_disjoint hij hi hj

private theorem affineCenteredOuter_siblings_disjoint (e f : Fin T.edges)
    (hef : T.parent e = T.parent f) (hne : e ≠ f) :
    Disjoint (T.affineCenteredOuterCollar hT R p hp e) (T.affineCenteredOuterCollar hT R p hp f) := by
  rw [Set.disjoint_left]
  intro y he hf
  exact T.inputFlags_caps_disjoint hT R
    (fun v ↦ outputHalfPlaneCoordinate (T.domain v) (((A₀).gauge v).invFun y))
    (i := T.nodalInput e) (j := T.nodalInput f) hef (fun hn ↦ hne (nodalInput_injective hT hn)) he.2.le hf.2.le

variable (hBound : ∀ e, T.edgeDilation hT p.1 e * (R e.succ).output < T.affineEdgeOuterRadius hT R e)

include hBound in
private theorem affineCenteredInner_subset_outer (e : Fin T.edges) :
    T.affineCenteredInnerCollar hT R p hp e ⊆ T.affineCenteredOuterCollar hT R p hp e :=
  fun _ h ↦ ⟨h.1, h.2.trans_lt (hBound e)⟩

include hBound in
/-- The centered image regions cover the actual punctured affine parent. -/
theorem affineCenteredImageRegion_cover :
    (⋃ v, T.affineCenteredImageRegion hT R p hp v) = S := by
  have hSub (v : Fin (T.edges + 1)) : T.affineCenteredImageRegion hT R p hp v ⊆ S := fun _ h ↦ h.1
  apply subset_antisymm (iUnion_subset hSub)
  intro y hy
  have hC := T.rootedCollarRegion_cover (T.affineCenteredOuterCollar hT R p hp) (T.affineCenteredInnerCollar hT R p hp)
    hT (T.affineCenteredInner_subset_outer hT R p hp hBound)
  have hM : y ∈ ⋃ v, T.rootedCollarRegion (T.affineCenteredOuterCollar hT R p hp) (T.affineCenteredInnerCollar hT R p hp) v := by
    rw [hC]
    exact mem_univ _
  obtain ⟨v,hv⟩ := mem_iUnion.mp hM
  exact mem_iUnion.mpr ⟨v,hy,hv⟩

include hBound in
theorem affineCenteredImageRegion_overlap_adjacent {v w : Fin (T.edges + 1)} (hne : v ≠ w)
    {y : ℂ} (hv : y ∈ T.affineCenteredImageRegion hT R p hp v) (hw : y ∈ T.affineCenteredImageRegion hT R p hp w) :
    (∃ e : Fin T.edges, T.parent e = v ∧ e.succ = w) ∨ (∃ e : Fin T.edges, T.parent e = w ∧ e.succ = v) :=
  T.rootedCollarRegion_overlap_adjacent (T.affineCenteredOuterCollar hT R p hp) (T.affineCenteredInnerCollar hT R p hp)
    (T.affineCenteredInner_subset_outer hT R p hp hBound) (T.affineCenteredCollars_nested hT R p hp)
    hT (T.affineCenteredOuter_siblings_disjoint hT R p hp) hne hv.2 hw.2

private def affineCenteredSourceRegion (v : Fin (T.edges + 1)) : Set ℂ :=
  (T.domain v).surface ∩ ((A₀).gauge v).toFun ⁻¹' T.affineCenteredImageRegion hT R p hp v

include hBound in
/-- The centered collar regions are cut charts of the actual fully sewn affine parent. -/
def affineCenteredCutFamily : AffineCutFamily A₀ where
  region := T.affineCenteredSourceRegion hT R p hp
  thin v := T.affineCenteredSourceRegion hT R p hp v ∩
    {z | ∃ w, w ≠ v ∧ ((A₀).gauge v).toFun z ∈ T.affineCenteredImageRegion hT R p hp w}
  region_subset_surface _ _ hz := hz.1
  thin_subset_region _ _ hz := hz.1
  mapsTo v _ hz := by
    rw [T.fibreSurface_eq_positiveSurface hT p hp v]
    exact hz.2.1
  overlap_thin := by
    intro v w x y hne _ hx hy he
    refine ⟨⟨hx,w,hne.symm,?_⟩,⟨hy,v,hne,?_⟩⟩
    · rw [he]
      exact hy.2
    · rw [← he]
      exact hx.2
  covers w y hy := by
    have hw : w = 0 := affinePositiveVertex_eq_zero T hT p hp w
    have hY : y ∈ S := by rwa [affineParentDomain_surface T hT p hp, ← hw]
    obtain ⟨v,hv⟩ := mem_iUnion.mp (by rwa [T.affineCenteredImageRegion_cover hT R p hp hBound] :
      y ∈ ⋃ v, T.affineCenteredImageRegion hT R p hp v)
    let g := (A₀).gauge v
    have hvw : (A₀).contraction.vertex v = w := (affinePositiveVertex_eq_zero T hT p hp _).trans hw.symm
    have hY' : y ∈ ((A₀).contraction.tree.domain ((A₀).contraction.vertex v)).surface := by rwa [hvw]
    have hz := T.affineContract_inverse_maps_surface hT p (fun e ↦ (hp e).le) v hY'
    have hImage : g.toFun (g.invFun y) ∈ T.affineCenteredImageRegion hT R p hp v := by
      rw [g.inverse.2 hY.1]
      exact hv
    exact ⟨v,hvw,g.invFun y,⟨hz,hImage⟩,g.inverse.2 hY.1⟩

theorem affineCenteredCutFamily_image_eq (v : Fin (T.edges + 1)) :
    (T.affineCenteredCutFamily hT R p hp hBound).image v = T.affineCenteredImageRegion hT R p hp v := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact hz.2
  · intro hy
    let g := (A₀).gauge v
    have hY : y ∈ ((A₀).contraction.tree.domain ((A₀).contraction.vertex v)).surface := by
      rw [T.fibreSurface_eq_positiveSurface hT p hp v]
      exact hy.1
    have hz := T.affineContract_inverse_maps_surface hT p (fun e ↦ (hp e).le) v hY
    have hImage : g.toFun (g.invFun y) ∈ T.affineCenteredImageRegion hT R p hp v := by
      rw [g.inverse.2 hy.1.1]
      exact hy
    exact ⟨g.invFun y,⟨hz,hImage⟩,g.inverse.2 hy.1.1⟩

end JainFirst.NativeInterface.V2.DomainTree
