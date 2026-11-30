module

public import JainFirst.NativeInterface.V2.AffineTreeCuts
public import JainFirst.NativeInterface.V2.AffineTreeParent
import all JainFirst.NativeInterface.V2.AffineTreeCuts
import all JainFirst.NativeInterface.V2.AffineTreeParent
import all JainFirst.NativeInterface.V2.AffinePositiveConformalLimit
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass

/-!
The recursive affine cuts give one `SewingPatch` for every original
component. Each point of a nonnegative fibre is in the image of a patch
assigned to that exact contracted component. At a positive parameter all
patches have the same actual parent, and at the deepest corner their regions
are the entire original punctured surfaces.
-/

open Function Set
open scoped ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer

set_option backward.isDefEq.respectTransparency false

variable {O : Type} (T : DomainTree O) (hT : T.Valid) {b : ℕ}

/-- The patch at an original vertex of the actual affine sewing family.
The parent field is used on positive fibres. At all other nonnegative
parameters the embedding lands in the corresponding contracted component. -/
def affineSewingPatch (b : ℕ) (v : Fin (T.edges + 1)) :
    SewingPatch O T.edges b T.sewnArity (T.arity v) := by
  classical
  exact
    { parentLabels := T.affineParentLabels hT b
      componentLabels := T.labels v
      parentDomain := fun p ↦
        if hp : SewingPositive p then T.affineParentDomain hT p hp
        else T.affineParentDomain hT (T.unitSewingParameter b) (T.unitSewingParameter_positive b)
      componentDomain := fun _ ↦ T.domain v
      region := {w | ∃ hp : ∀ e, 0 ≤ w.1.1 e, w.2 ∈ (T.affineCutFamily hT w.1 hp).region v}
      thin := {w | ∃ hp : ∀ e, 0 ≤ w.1.1 e, w.2 ∈ (T.affineCutFamily hT w.1 hp).thin v}
      embed := fun p z ↦
        if hp : ∀ e, 0 ≤ p.1 e then ((T.affineContract hT p hp).gauge v).toFun z else z }

theorem affineSewingPatch_representsVertex (v : Fin (T.edges + 1)) :
    RepresentsVertex (T.affineSewingPatch hT b v) T v :=
  ⟨rfl, (fun _ ↦ 0, fun _ ↦ 0), fun _ ↦ rfl, rfl, fun _ ↦ rfl⟩

theorem affineSewingPatch_common_parent (v w : Fin (T.edges + 1)) (p : SewingParameters T.edges b) :
    (T.affineSewingPatch hT b v).parentDomain p = (T.affineSewingPatch hT b w).parentDomain p ∧
    (T.affineSewingPatch hT b v).parentLabels = (T.affineSewingPatch hT b w).parentLabels :=
  ⟨rfl, rfl⟩

theorem affineSewingPatch_parentDomain_positive (v : Fin (T.edges + 1))
    (p : SewingParameters T.edges b) (hpos : SewingPositive p) :
    (T.affineSewingPatch hT b v).parentDomain p = T.affineParentDomain hT p hpos := by
  unfold affineSewingPatch
  exact dite_eq_left hpos

theorem affineSewingPatch_parentLabels_positive (v : Fin (T.edges + 1))
    (p : SewingParameters T.edges b) (hpos : SewingPositive p) :
    (T.affineSewingPatch hT b v).parentLabels = T.affineParentLabelsAt hT p hpos :=
  T.affineParentLabels_eq hT p hpos

theorem affineSewingPatch_region_eq (v : Fin (T.edges + 1))
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e) :
    {z | (p, z) ∈ (T.affineSewingPatch hT b v).region} = (T.affineCutFamily hT p hp).region v := by
  ext z
  change (∃ h : ∀ e, 0 ≤ p.1 e, z ∈ (T.affineCutFamily hT p h).region v) ↔ _
  exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨hp, hz⟩⟩

theorem affineSewingPatch_thin_eq (v : Fin (T.edges + 1))
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e) :
    {z | (p, z) ∈ (T.affineSewingPatch hT b v).thin} = (T.affineCutFamily hT p hp).thin v := by
  ext z
  change (∃ h : ∀ e, 0 ≤ p.1 e, z ∈ (T.affineCutFamily hT p h).thin v) ↔ _
  exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨hp, hz⟩⟩

theorem affineSewingPatch_embed_eq (v : Fin (T.edges + 1))
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e) :
    (T.affineSewingPatch hT b v).embed p = ((T.affineContract hT p hp).gauge v).toFun := by
  funext z
  unfold affineSewingPatch
  exact dite_eq_left hp

theorem affineSewingPatch_thin_subset_region (v : Fin (T.edges + 1)) :
    (T.affineSewingPatch hT b v).thin ⊆ (T.affineSewingPatch hT b v).region := by
  rintro ⟨p, z⟩ ⟨hp, hz⟩
  exact ⟨hp, (T.affineCutFamily hT p hp).thin_subset_region v hz⟩

theorem affineSewingPatch_region_subset_surface (v : Fin (T.edges + 1))
    (p : SewingParameters T.edges b) :
    {z | (p, z) ∈ (T.affineSewingPatch hT b v).region} ⊆ (T.domain v).surface := by
  rintro z ⟨hp, hz⟩
  exact (T.affineCutFamily hT p hp).region_subset_surface v hz

theorem affineSewingPatch_nodal_region (v : Fin (T.edges + 1))
    (p : SewingParameters T.edges b) (hzero : SewingNodal p) :
    {z | (p, z) ∈ (T.affineSewingPatch hT b v).region} = (T.domain v).surface := by
  have hp : ∀ e, 0 ≤ p.1 e := fun e ↦ (hzero e).ge
  rw [affineSewingPatch_region_eq T hT v p hp, affineCutFamily_nodal_region T hT p hp hzero]

/-- Each fixed-fibre patch is the smooth injective restriction of its
actual composed disc automorphism, including at partially sewn parameters. -/
theorem affineSewingPatch_fibre_geometry (v : Fin (T.edges + 1))
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e) :
    let A := T.affineContract hT p hp
    let C := T.affineSewingPatch hT b v
    let R := {z | (p, z) ∈ C.region}
    ContDiffOn ℝ ∞ (C.embed p) R ∧ InjOn (C.embed p) R ∧ R ⊆ (C.componentDomain p).surface ∧
      MapsTo (C.embed p) R (A.contraction.tree.domain (A.contraction.vertex v)).surface := by
  dsimp only
  rw [affineSewingPatch_region_eq T hT v p hp, affineSewingPatch_embed_eq T hT v p hp]
  let A := T.affineContract hT p hp
  let C := T.affineCutFamily hT p hp
  refine ⟨(A.gauge v).contDiffOn_closedDisc.mono ?_, C.injOn_region v, C.region_subset_surface v, C.mapsTo v⟩
  exact fun z hz ↦ (C.region_subset_surface v hz).1

private theorem affinePositiveVertex_eq_zero (p : SewingParameters T.edges b) (hpos : SewingPositive p)
    (w : Fin ((T.affineContract hT p (fun e ↦ (hpos e).le)).contraction.tree.edges + 1)) :
    w = 0 := by
  apply Fin.ext
  have hEdges := affineContract_positive_edges T hT p hpos
  have h := w.isLt
  change w.val = 0
  omega

/-- On the whole positive stratum the target of each patch is the common
fully sewn polygon. -/
theorem affineSewingPatch_positive_geometry (v : Fin (T.edges + 1))
    (p : SewingParameters T.edges b) (hpos : SewingPositive p) :
    let C := T.affineSewingPatch hT b v
    let R := {z | (p, z) ∈ C.region}
    ContDiffOn ℝ ∞ (C.embed p) R ∧ InjOn (C.embed p) R ∧ R ⊆ (C.componentDomain p).surface ∧
      MapsTo (C.embed p) R (C.parentDomain p).surface := by
  have h := affineSewingPatch_fibre_geometry T hT v p (fun e ↦ (hpos e).le)
  dsimp only at h ⊢
  rw [affineSewingPatch_parentDomain_positive T hT v p hpos, affineParentDomain_surface T hT p hpos]
  let A := T.affineContract hT p (fun e ↦ (hpos e).le)
  have hv := affinePositiveVertex_eq_zero T hT p hpos (A.contraction.vertex v)
  have hSurface := congrArg (fun w ↦ (A.contraction.tree.domain w).surface) hv
  exact ⟨h.1, h.2.1, h.2.2.1, fun _ hz ↦ hSurface ▸ h.2.2.2 hz⟩

/-- Image of the patch in the specified fibre. -/
def affineSewingPatchImage (v : Fin (T.edges + 1)) (p : SewingParameters T.edges b) : Set ℂ :=
  (T.affineSewingPatch hT b v).embed p '' {z | (p, z) ∈ (T.affineSewingPatch hT b v).region}

theorem affineSewingPatchImage_eq (v : Fin (T.edges + 1))
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e) :
    T.affineSewingPatchImage hT v p = (T.affineCutFamily hT p hp).image v := by
  rw [affineSewingPatchImage, affineSewingPatch_embed_eq T hT v p hp, affineSewingPatch_region_eq T hT v p hp]
  rfl

/-- Coverage of every actual punctured surface at every nonnegative
parameter, with the original components assigned by the tracked contraction. -/
theorem affineSewingPatch_fibre_cover (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e)
    (w : Fin ((T.affineContract hT p hp).contraction.tree.edges + 1)) :
    (⋃ v : {v // (T.affineContract hT p hp).contraction.vertex v = w}, T.affineSewingPatchImage hT v.val p) =
      ((T.affineContract hT p hp).contraction.tree.domain w).surface := by
  simpa only [affineSewingPatchImage_eq T hT _ p hp] using (T.affineCutFamily hT p hp).fibre_cover w

/-- The whole positive parent is covered by the original component patches. -/
theorem affineSewingPatch_positive_cover (p : SewingParameters T.edges b) (hpos : SewingPositive p) :
    (⋃ v, T.affineSewingPatchImage hT v p) = ((T.affineSewingPatch hT b 0).parentDomain p).surface := by
  let hp : ∀ e, 0 ≤ p.1 e := fun e ↦ (hpos e).le
  let A := T.affineContract hT p hp
  rw [affineSewingPatch_parentDomain_positive T hT 0 p hpos, affineParentDomain_surface T hT p hpos,
    ← affineSewingPatch_fibre_cover T hT p hp 0]
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨v, hz⟩
    exact ⟨⟨v, affinePositiveVertex_eq_zero T hT p hpos (A.contraction.vertex v)⟩, hz⟩
  · rintro ⟨v, hz⟩
    exact ⟨v.val, hz⟩

/-- Any overlap of distinct original patches in one actual contracted
fibre lies in the thin set of each patch. -/
theorem affineSewingPatch_overlap_thin (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e)
    {v w : Fin (T.edges + 1)} (hne : v ≠ w)
    (hfibre : (T.affineContract hT p hp).contraction.vertex v = (T.affineContract hT p hp).contraction.vertex w)
    {x y : ℂ} (hx : (p, x) ∈ (T.affineSewingPatch hT b v).region)
    (hy : (p, y) ∈ (T.affineSewingPatch hT b w).region)
    (he : (T.affineSewingPatch hT b v).embed p x = (T.affineSewingPatch hT b w).embed p y) :
    (p, x) ∈ (T.affineSewingPatch hT b v).thin ∧ (p, y) ∈ (T.affineSewingPatch hT b w).thin := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨_, hy⟩ := hy
  rw [affineSewingPatch_embed_eq T hT v p hp, affineSewingPatch_embed_eq T hT w p hp] at he
  obtain ⟨h₁, h₂⟩ := (T.affineCutFamily hT p hp).overlap_thin hne hfibre hx hy he
  exact ⟨⟨hp, h₁⟩, ⟨hp, h₂⟩⟩

end JainFirst.NativeInterface.V2.DomainTree
