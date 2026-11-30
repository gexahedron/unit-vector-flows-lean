module

public import JainFirst.NativeInterface.V2.AffineTreeFibreEnds
public import JainFirst.NativeInterface.V2.AffineTreeSmoothPatches
public import JainFirst.NativeInterface.V2.AffineTreeCutTopology
import all JainFirst.NativeInterface.V2.AffineTreeFibreEnds
import all JainFirst.NativeInterface.V2.AffineTreeSmoothPatches
import all JainFirst.NativeInterface.V2.AffineTreePatches
import all JainFirst.NativeInterface.V2.AffineTreePath
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence

/-!
The thin set of a cut patch contains the finite neck overlaps and the
inherited infinite half-strip images of its actual contracted fibres.
-/

open Function Set
open scoped ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer

set_option backward.isDefEq.respectTransparency false

variable {O : Type} (T : DomainTree O) (hT : T.Valid) {b : ℕ}

/-- The source half-strip images assigned to the original vertex in its
actual fibre. -/
def affineEndImages (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e)
    (v : Fin (T.edges + 1)) : Set ℂ :=
  let A := T.affineContract hT p hp
  {z | ∃ (w : Fin (A.contraction.tree.edges + 1)) (j : Fin (A.contraction.tree.arity w + 1)),
    let E := T.affineFibreEnd hT p hp w j
    E.vertex = v ∧ z ∈ E.sourceChart.toFun '' endHalfStrip (decide (E.index = 0))}

theorem affineEndImages_subset_region (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e)
    (v : Fin (T.edges + 1)) : T.affineEndImages hT p hp v ⊆ (T.affineCutFamily hT p hp).region v := by
  rintro _ ⟨w, j, hv, q, hq, rfl⟩
  rw [← hv]
  exact (T.affineFibreEnd hT p hp w j).source_in_cut hq

/-- The smoothly extended cut patch with its finite and infinite thin
regions. The infinite pieces use actual inherited charts in each fibre. -/
def affineThinSewingPatch (b : ℕ) (v : Fin (T.edges + 1)) :
    SewingPatch O T.edges b T.sewnArity (T.arity v) :=
  { T.affineSmoothSewingPatch hT b v with
    thin := (T.affineSmoothSewingPatch hT b v).thin ∪
      {q | ∃ hp : ∀ e, 0 ≤ q.1.1 e, q.2 ∈ T.affineEndImages hT q.1 hp v} }

theorem affineThinSewingPatch_representsVertex (v : Fin (T.edges + 1)) :
    RepresentsVertex (T.affineThinSewingPatch hT b v) T v :=
  T.affineSmoothSewingPatch_representsVertex hT v

theorem affineThinSewingPatch_openSlice (p : SewingParameters T.edges b) (v : Fin (T.edges + 1)) :
    IsOpen {z : (T.domain v).surface | (p, z.val) ∈ (T.affineThinSewingPatch hT b v).region} :=
  T.affineSewingPatch_openSlice hT p v

theorem affineThinSewingPatch_thin_subset_region (v : Fin (T.edges + 1)) :
    (T.affineThinSewingPatch hT b v).thin ⊆ (T.affineThinSewingPatch hT b v).region := by
  rintro ⟨p, z⟩ (h | ⟨hp, h⟩)
  · exact T.affineSewingPatch_thin_subset_region hT v h
  · exact ⟨hp, T.affineEndImages_subset_region hT p hp v h⟩

theorem affineThinSewingPatch_contDiffOn (v : Fin (T.edges + 1)) :
    ContDiffOn ℝ ∞ (fun q : SewingParameters T.edges b × ℂ ↦ (T.affineThinSewingPatch hT b v).embed q.1 q.2)
      (T.affineThinSewingPatch hT b v).region :=
  T.affineSmoothSewingPatch_contDiffOn hT v

theorem affineThinSewingPatch_positive_cover (p : SewingParameters T.edges b) (hp : SewingPositive p) :
    (⋃ v, (T.affineThinSewingPatch hT b v).embed p '' {z | (p, z) ∈ (T.affineThinSewingPatch hT b v).region}) =
      ((T.affineThinSewingPatch hT b 0).parentDomain p).surface :=
  T.affineSmoothSewingPatch_positive_cover hT p hp

/-- Every positive overlap of distinct original charts lies in their
thin parts, with the common parent embedding. -/
theorem affineThinSewingPatch_positive_overlap_thin (p : SewingParameters T.edges b) (hp : SewingPositive p)
    {v w : Fin (T.edges + 1)} (hne : v ≠ w) {x y : ℂ}
    (hx : (p, x) ∈ (T.affineThinSewingPatch hT b v).region)
    (hy : (p, y) ∈ (T.affineThinSewingPatch hT b w).region)
    (he : (T.affineThinSewingPatch hT b v).embed p x = (T.affineThinSewingPatch hT b w).embed p y) :
    (p, x) ∈ (T.affineThinSewingPatch hT b v).thin ∧ (p, y) ∈ (T.affineThinSewingPatch hT b w).thin := by
  let hnn : ∀ e, 0 ≤ p.1 e := fun e ↦ (hp e).le
  let A := T.affineContract hT p hnn
  have hv0 : A.contraction.vertex v = 0 := affinePositiveVertex_eq_zero T hT p hp (A.contraction.vertex v)
  have hw0 : A.contraction.vertex w = 0 := affinePositiveVertex_eq_zero T hT p hp (A.contraction.vertex w)
  change (T.affineSmoothSewingPatch hT b v).embed p x = (T.affineSmoothSewingPatch hT b w).embed p y at he
  rw [T.affineSmoothSewingPatch_eqOn_positive hT v p hp hx,
    T.affineSmoothSewingPatch_eqOn_positive hT w p hp hy] at he
  obtain ⟨h₁, h₂⟩ := T.affineSewingPatch_overlap_thin hT p hnn hne (hv0.trans hw0.symm) hx hy he
  exact ⟨Or.inl h₁, Or.inl h₂⟩

/-- Each chosen infinite half-strip is literally part of the thin set. -/
theorem affineFibreEnd_mem_thin (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e)
    (w : Fin ((T.affineContract hT p hp).contraction.tree.edges + 1))
    (j : Fin ((T.affineContract hT p hp).contraction.tree.arity w + 1)) :
    let E := T.affineFibreEnd hT p hp w j
    ∀ q ∈ endHalfStrip (decide (E.index = 0)),
      (p, E.sourceChart.toFun q) ∈ (T.affineThinSewingPatch hT b E.vertex).thin := by
  dsimp only
  intro q hq
  exact Or.inr ⟨hp, w, j, rfl, q, hq, rfl⟩

end JainFirst.NativeInterface.V2.DomainTree
