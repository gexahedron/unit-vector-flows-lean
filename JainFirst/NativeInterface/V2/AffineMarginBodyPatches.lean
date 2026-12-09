module

public import JainFirst.NativeInterface.V2.AffineBodyParent
public import JainFirst.NativeInterface.V2.AffineRawMarginPositive
import all JainFirst.NativeInterface.V2.AffineBodyParent
import all JainFirst.NativeInterface.V2.AffineRawMarginPositive
import all JainFirst.NativeInterface.V2.AffineSignedRegionGeometry
import all JainFirst.NativeInterface.V2.AffineRawMarginRegularity
import all JainFirst.NativeInterface.V2.AffineRawCutRegularity
import all JainFirst.NativeInterface.V2.AffineTreeMarginCuts
import all JainFirst.NativeInterface.V2.AffineTreePatches
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.AffineTreeParent
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass

/-!
The actual affine parent with moving components has signed open charts
using strict insets at the child input marks. On the positive stratum
these are the recursively inset cuts and their actual affine gauges.
-/

open Function Set
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

private def sewingBodies (T : DomainTree O) (hT : T.Valid) (p : SewingParameters T.edges T.bodyCount)
    (v : Fin (T.edges + 1)) : Domain (T.arity v) := T.bodyDomains hT p.2 v

private theorem sewingBodies_angle_contDiff (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges + 1)) :
    ContDiff ℝ ∞ (fun p ↦ (sewingBodies T hT p v).angle) :=
  (bodyDomains_angle_contDiff T hT v).comp contDiff_snd

/-- Actual signed component patch with independent moving body coordinates
and strict margin cuts at the finite necks. -/
def affineMarginBodySewingPatch (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges + 1)) :
    SewingPatch O T.edges T.bodyCount T.sewnArity (T.arity v) where
  parentLabels := T.affineParentLabels hT T.bodyCount
  parentDomain := T.affineBodyParentDomain hT
  componentLabels := T.labels v
  componentDomain := fun p ↦ sewingBodies T hT p v
  region := T.rawDiscMarginRegion hT (sewingBodies T hT) affineSewingScales v
  thin := T.rawDiscMarginRegion hT (sewingBodies T hT) affineSewingScales v ∩
    {w | ∃ hp : ∀ e, 0 ≤ w.1.1 e,
      let d := sewingBodies T hT w.1
      let U := T.withComponentDomains d
      w.2 ∈ (U.affineMarginCutFamily (withComponentDomains_valid hT d) w.1 hp).thin v}
  embed := T.rawDiscCutEmbed hT (sewingBodies T hT) affineSewingScales v

theorem affineMarginBodySewingPatch_representsVertex (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges + 1)) :
    RepresentsVertex (T.affineMarginBodySewingPatch hT v) T v := by
  refine ⟨rfl, (fun _ ↦ 0, T.bodyCenter hT), fun _ ↦ rfl, ?_, fun _ ↦ rfl⟩
  change T.bodyDomains hT (T.bodyCenter hT) v = T.domain v
  exact congrFun (bodyDomains_center T hT) v

theorem affineMarginBodySewingPatch_parentDomain_positive (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges + 1))
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) :
    (T.affineMarginBodySewingPatch hT v).parentDomain p = T.affineBodyPositiveDomain hT p hp :=
  affineBodyParentDomain_positive T hT p hp

theorem affineMarginBodySewingPatch_nodal_region (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges + 1))
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingNodal p) :
    {z | (p, z) ∈ (T.affineMarginBodySewingPatch hT v).region} =
      ((T.affineMarginBodySewingPatch hT v).componentDomain p).surface :=
  rawDiscMarginRegion_nodal T hT (sewingBodies T hT) affineSewingScales v p (affineSewingScales_nodal hp)

theorem affineMarginBodySewingPatch_region_open (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges + 1)) :
    let C := T.affineMarginBodySewingPatch hT v
    IsOpen {w : {w : SewingParameters T.edges T.bodyCount × ℂ | w.2 ∈ (C.componentDomain w.1).surface} |
      w.val ∈ C.region} :=
  isOpen_rawDiscMarginRegion T hT (sewingBodies T hT) affineSewingScales v (sewingBodies_angle_contDiff T hT)
    contDiff_affineSewingScales

theorem affineMarginBodySewingPatch_embed_contDiffOn (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges + 1)) :
    let C := T.affineMarginBodySewingPatch hT v
    ContDiffOn ℝ ∞ (fun w : SewingParameters T.edges T.bodyCount × ℂ ↦ C.embed w.1 w.2) C.region :=
  contDiffOn_rawDiscMarginEmbed T hT (sewingBodies T hT) affineSewingScales v (sewingBodies_angle_contDiff T hT)
    contDiff_affineSewingScales

theorem affineMarginBodySewingPatch_component_angles (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges + 1)) :
    ∀ i, ContDiff ℝ ∞ (fun p ↦ ((T.affineMarginBodySewingPatch hT v).componentDomain p).angle i) :=
  contDiff_pi.mp (sewingBodies_angle_contDiff T hT v)

theorem affineMarginBodySewingPatch_thin_subset_region (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges + 1)) :
    (T.affineMarginBodySewingPatch hT v).thin ⊆ (T.affineMarginBodySewingPatch hT v).region := inter_subset_left

theorem affineMarginBodySewingPatch_positive_region (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges + 1))
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) :
    let d := T.bodyDomains hT p.2
    let U := T.withComponentDomains d
    let hU := withComponentDomains_valid hT d
    {z | (p, z) ∈ (T.affineMarginBodySewingPatch hT v).region} =
      (U.affineMarginCutFamily hU p (fun e ↦ (hp e).le)).region v :=
  rawDiscMarginRegion_positive T hT (sewingBodies T hT) v p hp

theorem affineMarginBodySewingPatch_positive_thin (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges + 1))
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) :
    let d := T.bodyDomains hT p.2
    let U := T.withComponentDomains d
    let hU := withComponentDomains_valid hT d
    {z | (p, z) ∈ (T.affineMarginBodySewingPatch hT v).thin} =
      (U.affineMarginCutFamily hU p (fun e ↦ (hp e).le)).thin v := by
  let d := T.bodyDomains hT p.2
  let U := T.withComponentDomains d
  let hU := withComponentDomains_valid hT d
  let hnn : ∀ e, 0 ≤ p.1 e := fun e ↦ (hp e).le
  let F := U.affineMarginCutFamily hU p hnn
  dsimp only
  ext z
  constructor
  · exact fun h ↦ h.2.choose_spec
  · intro hz
    have hR : (p, z) ∈ (T.affineMarginBodySewingPatch hT v).region := by
      change z ∈ {z | (p, z) ∈ (T.affineMarginBodySewingPatch hT v).region}
      rw [affineMarginBodySewingPatch_positive_region T hT v p hp]
      exact F.thin_subset_region v hz
    exact ⟨hR, hnn, hz⟩

theorem affineMarginBodySewingPatch_eq_actual (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges + 1))
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) :
    let C := T.affineMarginBodySewingPatch hT v
    let d := T.bodyDomains hT p.2
    let U := T.withComponentDomains d
    let hU := withComponentDomains_valid hT d
    EqOn (C.embed p) ((U.affineContract hU p (fun e ↦ (hp e).le)).gauge v).toFun {z | (p, z) ∈ C.region} :=
  (rawDiscCutEmbed_eq_affineContract T hT (sewingBodies T hT) v p hp).mono fun _ hz ↦ hz.1

private theorem affineMarginBodySewingPatch_parent_surface (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges + 1))
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) :
    let d := T.bodyDomains hT p.2
    let U := T.withComponentDomains d
    let hU := withComponentDomains_valid hT d
    let A := U.affineContract hU p (fun e ↦ (hp e).le)
    ((T.affineMarginBodySewingPatch hT v).parentDomain p).surface = (A.contraction.tree.domain 0).surface := by
  let d := T.bodyDomains hT p.2
  let U := T.withComponentDomains d
  let hU := withComponentDomains_valid hT d
  dsimp only
  rw [affineMarginBodySewingPatch_parentDomain_positive T hT v p hp, affineBodyPositiveDomain_surface T hT p hp]
  exact affineParentDomain_surface U hU p hp

theorem affineMarginBodySewingPatch_positive_geometry (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges + 1))
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) :
    let C := T.affineMarginBodySewingPatch hT v
    let R := {z | (p, z) ∈ C.region}
    ContDiffOn ℝ ∞ (C.embed p) R ∧ InjOn (C.embed p) R ∧ R ⊆ (C.componentDomain p).surface ∧
      MapsTo (C.embed p) R (C.parentDomain p).surface := by
  let d := T.bodyDomains hT p.2
  let U := T.withComponentDomains d
  let hU := withComponentDomains_valid hT d
  let hnn : ∀ e, 0 ≤ p.1 e := fun e ↦ (hp e).le
  let A := U.affineContract hU p hnn
  let F := U.affineMarginCutFamily hU p hnn
  have hR := affineMarginBodySewingPatch_positive_region T hT v p hp
  have hE := affineMarginBodySewingPatch_eq_actual T hT v p hp
  dsimp only at hR hE ⊢
  rw [hR, affineMarginBodySewingPatch_parent_surface T hT v p hp]
  rw [hR] at hE
  have hv := affinePositiveVertex_eq_zero U hU p hp (A.contraction.vertex v)
  have hf : ContDiffOn ℝ ∞ (A.gauge v).toFun (F.region v) :=
    (A.gauge v).contDiffOn_closedDisc.mono fun _ hz ↦ (F.region_subset_surface v hz).1
  refine ⟨hf.congr hE, ?_, F.region_subset_surface v, ?_⟩
  · intro x hx y hy hxy
    apply F.injOn_region v hx hy
    rwa [← hE hx, ← hE hy]
  · intro z hz
    rw [hE hz, ← hv]
    exact F.mapsTo v hz

/-- At a positive parameter these cuts cover the actual entire sewn surface. -/
theorem affineMarginBodySewingPatch_positive_cover (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p) :
    (⋃ v, (T.affineMarginBodySewingPatch hT v).embed p ''
      {z | (p, z) ∈ (T.affineMarginBodySewingPatch hT v).region}) =
      ((T.affineMarginBodySewingPatch hT 0).parentDomain p).surface := by
  let d := T.bodyDomains hT p.2
  let U := T.withComponentDomains d
  let hU := withComponentDomains_valid hT d
  let hnn : ∀ e, 0 ≤ p.1 e := fun e ↦ (hp e).le
  let A := U.affineContract hU p hnn
  let F := U.affineMarginCutFamily hU p hnn
  have hI (v : Fin (T.edges + 1)) :
      (T.affineMarginBodySewingPatch hT v).embed p '' {z | (p, z) ∈ (T.affineMarginBodySewingPatch hT v).region} =
        F.image v := by
    have hE := affineMarginBodySewingPatch_eq_actual T hT v p hp
    dsimp only at hE
    unfold AffineCutFamily.image
    rw [← affineMarginBodySewingPatch_positive_region T hT v p hp]
    exact hE.image_eq
  simp only [hI, affineMarginBodySewingPatch_parent_surface T hT 0 p hp]
  rw [← F.fibre_cover 0]
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨v, hz⟩
    exact ⟨⟨v, affinePositiveVertex_eq_zero U hU p hp (A.contraction.vertex v)⟩, hz⟩
  · rintro ⟨v, hz⟩
    exact ⟨v.val, hz⟩

/-- Every overlap of distinct positive patches is in the actual
recursively inset necks of both source charts. -/
theorem affineMarginBodySewingPatch_positive_overlap_thin (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) (hp : SewingPositive p)
    {v w : Fin (T.edges + 1)} (hne : v ≠ w) {x y : ℂ}
    (hx : (p, x) ∈ (T.affineMarginBodySewingPatch hT v).region)
    (hy : (p, y) ∈ (T.affineMarginBodySewingPatch hT w).region)
    (he : (T.affineMarginBodySewingPatch hT v).embed p x = (T.affineMarginBodySewingPatch hT w).embed p y) :
    (p, x) ∈ (T.affineMarginBodySewingPatch hT v).thin ∧
      (p, y) ∈ (T.affineMarginBodySewingPatch hT w).thin := by
  let d := T.bodyDomains hT p.2
  let U := T.withComponentDomains d
  let hU := withComponentDomains_valid hT d
  let hnn : ∀ e, 0 ≤ p.1 e := fun e ↦ (hp e).le
  let A := U.affineContract hU p hnn
  let F := U.affineMarginCutFamily hU p hnn
  have hxR := Set.ext_iff.mp (affineMarginBodySewingPatch_positive_region T hT v p hp) x |>.mp hx
  have hyR := Set.ext_iff.mp (affineMarginBodySewingPatch_positive_region T hT w p hp) y |>.mp hy
  have he' := ((affineMarginBodySewingPatch_eq_actual T hT v p hp) hx).symm.trans
    (he.trans ((affineMarginBodySewingPatch_eq_actual T hT w p hp) hy))
  have hv := affinePositiveVertex_eq_zero U hU p hp (A.contraction.vertex v)
  have hw := affinePositiveVertex_eq_zero U hU p hp (A.contraction.vertex w)
  obtain ⟨h₁, h₂⟩ := F.overlap_thin hne (hv.trans hw.symm) hxR hyR he'
  exact ⟨⟨hx, hnn, h₁⟩, ⟨hy, hnn, h₂⟩⟩

end JainFirst.NativeInterface.V2.DomainTree

namespace JainFirst.NativeInterface.V2

/-- Signed open charts of the actual moving affine stable-disc family with
strict margins at the inherited child inputs. -/
def affineMarginBodyAtlas (O : Type) (q b n m : ℕ) : Set (SewingPatch O q b n m) :=
  {C | ∃ (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges + 1)),
    q = T.edges ∧ b = T.bodyCount ∧ n = T.sewnArity ∧ m = T.arity v ∧ HEq C (T.affineMarginBodySewingPatch hT v)}

private theorem affineMarginBodyAtlas_forall {O : Type} (P : ∀ q b n m, SewingPatch O q b n m → Prop)
    (h : ∀ (T : DomainTree O) (hT : T.Valid) (v : Fin (T.edges + 1)),
      P T.edges T.bodyCount T.sewnArity (T.arity v) (T.affineMarginBodySewingPatch hT v)) :
    ∀ q b n m C, C ∈ affineMarginBodyAtlas O q b n m → P q b n m C := by
  intro q b n m C hC
  obtain ⟨T, hT, v, rfl, rfl, rfl, rfl, heq⟩ := hC
  rw [eq_of_heq heq]
  exact h T hT v

/-- The margin atlas realizes the signed local geometric plumbing of every
stable labelled tree, with genuine affine automorphisms on positive cuts. -/
theorem affineMarginBodyAtlas_realization (O : Type) : PlumbingRealization (affineMarginBodyAtlas O) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T hT v
    refine ⟨T.bodyCount, T.sewnArity, T.affineMarginBodySewingPatch hT v,
      ⟨T, hT, v, rfl, rfl, rfl, rfl, HEq.rfl⟩, rfl, ?_⟩
    exact T.affineMarginBodySewingPatch_representsVertex hT v
  · exact affineMarginBodyAtlas_forall _ (fun T hT v ↦ T.affineMarginBodySewingPatch_positive_geometry hT v)
  · exact affineMarginBodyAtlas_forall _ (fun T hT v ↦ T.affineMarginBodySewingPatch_thin_subset_region hT v)
  · apply affineMarginBodyAtlas_forall
    intro T hT v
    refine ⟨?_, T.affineMarginBodySewingPatch_region_open hT v, T.affineMarginBodySewingPatch_embed_contDiffOn hT v,
      T.affineMarginBodySewingPatch_component_angles hT v, ?_⟩
    · intro p hp z hz
      have h := T.affineMarginBodySewingPatch_nodal_region hT v p hp
      change z ∈ {w | (p, w) ∈ (T.affineMarginBodySewingPatch hT v).region}
      rwa [h]
    · intro p hp
      exact ⟨_, T.affineMarginBodySewingPatch_eq_actual hT v p hp⟩

end JainFirst.NativeInterface.V2
