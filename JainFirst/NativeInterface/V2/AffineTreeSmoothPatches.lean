module

public import JainFirst.NativeInterface.V2.AffineTreePatches
public import JainFirst.NativeInterface.V2.AffineTreePath
import all JainFirst.NativeInterface.V2.AffineTreePatches
import all JainFirst.NativeInterface.V2.AffineTreePath
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Polygon

/-!
Extend the absolute embedding of each affine tree patch smoothly to zero
gluing coordinates. The cut regions and thin overlaps are those of the
constructed fibre patches. On a partial face, use the relative fibre maps
of `affineSewingPatch` to cover the actual contracted component there.
-/

open Function Set
open scoped ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

set_option backward.isDefEq.respectTransparency false

variable {O : Type} (T : DomainTree O) (hT : T.Valid) {b : ℕ}

/-- The actual cut patch with the jointly smooth extension of its
positive-parent embedding. -/
def affineSmoothSewingPatch (b : ℕ) (v : Fin (T.edges + 1)) :
    SewingPatch O T.edges b T.sewnArity (T.arity v) :=
  { T.affineSewingPatch hT b v with embed := T.affinePathEmbed hT v }

theorem affineSmoothSewingPatch_representsVertex (v : Fin (T.edges + 1)) :
    RepresentsVertex (T.affineSmoothSewingPatch hT b v) T v :=
  T.affineSewingPatch_representsVertex hT v

theorem affineSmoothSewingPatch_eqOn_positive (v : Fin (T.edges + 1))
    (p : SewingParameters T.edges b) (hp : SewingPositive p) :
    EqOn ((T.affineSmoothSewingPatch hT b v).embed p) ((T.affineSewingPatch hT b v).embed p)
      {z | (p, z) ∈ (T.affineSmoothSewingPatch hT b v).region} := by
  intro z hz
  have hnn : ∀ e, 0 ≤ p.1 e := fun e ↦ (hp e).le
  rw [affineSewingPatch_embed_eq T hT v p hnn]
  exact T.affinePathEmbed_eq_actual hT p hp v (T.affineSewingPatch_region_subset_surface hT v p hz)

theorem affineSmoothSewingPatch_eq_actual (v : Fin (T.edges + 1))
    (p : SewingParameters T.edges b) (hp : SewingPositive p) :
    EqOn ((T.affineSmoothSewingPatch hT b v).embed p)
      ((T.affineContract hT p (fun e ↦ (hp e).le)).gauge v).toFun
      {z | (p, z) ∈ (T.affineSmoothSewingPatch hT b v).region} :=
  fun _ hz ↦ T.affinePathEmbed_eq_actual hT p hp v (T.affineSewingPatch_region_subset_surface hT v p hz)

/-- Joint smoothness of the total map at every point of the cut patch,
including every nonnegative partial corner. -/
theorem affineSmoothSewingPatch_contDiffOn (v : Fin (T.edges + 1)) :
    ContDiffOn ℝ ∞ (fun q : SewingParameters T.edges b × ℂ ↦ (T.affineSmoothSewingPatch hT b v).embed q.1 q.2)
      (T.affineSmoothSewingPatch hT b v).region := by
  rintro ⟨p, z⟩ hz
  obtain ⟨hp, hzR⟩ := hz
  have hzS := (T.affineCutFamily hT p hp).region_subset_surface v hzR
  exact (T.affinePathEmbed_contDiffAt hT v p hp hzS).contDiffWithinAt

theorem affineSmoothSewingPatch_component_angles (v : Fin (T.edges + 1)) (i : Fin (T.arity v + 1)) :
    ContDiff ℝ ∞ (fun p : SewingParameters T.edges b ↦ ((T.affineSmoothSewingPatch hT b v).componentDomain p).angle i) := by
  change ContDiff ℝ ∞ (fun _ : SewingParameters T.edges b ↦ (T.domain v).angle i)
  exact contDiff_const

theorem affineSmoothSewingPatch_positive_geometry (v : Fin (T.edges + 1))
    (p : SewingParameters T.edges b) (hp : SewingPositive p) :
    let C := T.affineSmoothSewingPatch hT b v
    let R := {z | (p, z) ∈ C.region}
    ContDiffOn ℝ ∞ (C.embed p) R ∧ InjOn (C.embed p) R ∧ R ⊆ (C.componentDomain p).surface ∧
      MapsTo (C.embed p) R (C.parentDomain p).surface := by
  dsimp only
  have h := T.affineSewingPatch_positive_geometry hT v p hp
  dsimp only at h
  have he := T.affineSmoothSewingPatch_eqOn_positive hT v p hp
  refine ⟨h.1.congr he, ?_, h.2.2.1, ?_⟩
  · intro x hx y hy hxy
    apply h.2.1 hx hy
    rwa [← he hx, ← he hy]
  · intro z hz
    rw [he hz]
    exact h.2.2.2 hz

private theorem affineSmoothSewingPatch_image_eq (v : Fin (T.edges + 1))
    (p : SewingParameters T.edges b) (hp : SewingPositive p) :
    let C := T.affineSmoothSewingPatch hT b v
    C.embed p '' {z | (p, z) ∈ C.region} = T.affineSewingPatchImage hT v p := by
  dsimp only
  have he := T.affineSmoothSewingPatch_eqOn_positive hT v p hp
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw, (he hw).symm⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw, he hw⟩

/-- The smoothly extended patches retain exact coverage on every positive
parent surface. -/
theorem affineSmoothSewingPatch_positive_cover (p : SewingParameters T.edges b) (hp : SewingPositive p) :
    (⋃ v, (T.affineSmoothSewingPatch hT b v).embed p '' {z | (p, z) ∈ (T.affineSmoothSewingPatch hT b v).region}) =
      ((T.affineSmoothSewingPatch hT b 0).parentDomain p).surface := by
  change _ = ((T.affineSewingPatch hT b 0).parentDomain p).surface
  simpa only [affineSmoothSewingPatch_image_eq T hT _ p hp] using T.affineSewingPatch_positive_cover hT p hp

end JainFirst.NativeInterface.V2.DomainTree
