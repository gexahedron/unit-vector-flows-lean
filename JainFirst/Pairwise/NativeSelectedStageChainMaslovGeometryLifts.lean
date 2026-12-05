module

public import JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometrySections

/-!
# Labelled square lifts coherent on arbitrary paired chord faces

The prescribed labelled sections and an actual extending line frame construct
an actual map into the Thom pair. Equal extending frames on any paired full
chord faces imply equal completed lifts there. This includes adjacent members
of a broken strip chain whose other ends are different.
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory TauCeti
open scoped unitInterval

namespace JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "Square" => I × I
local notation "Q" => squareBoundaryPair

variable {X : TopCat.{0}} {ι κ : Type} (C : VectorBundleCore ℂ X ℂ κ)
  (L : ι → Set X) (sec : ι → ∀ x : X, C.Fiber x)
  (hsec : ∀ j, Continuous fun x ↦ (⟨x, sec j x⟩ : C.TotalSpace))
  (hnonzero : ∀ j, ∀ x : L j, sec j x.val ≠ 0)

/-- The literal labelled section along a horizontal side. -/
def horizontalLabelledSection (j : ι) (U : C(Square, X)) (t : I) : C(I, C.TotalSpace) :=
  ⟨fun s ↦ ⟨U (s, t), sec j (U (s, t))⟩,
    (hsec j).comp (U.continuous.comp (continuous_id.prodMk continuous_const))⟩

/-- A canonical actual Thom lift for one supplied framed square. -/
def labelledSquareLift (a b : ι) (U : C(Square, X))
    (hU₀ : ∀ s, U (s, 0) ∈ L a) (hU₁ : ∀ s, U (s, 1) ∈ L b)
    (v : C(Square, C.TotalSpace)) (hv : ∀ q, (v q).2 ≠ 0)
    (hpv : ∀ q, (v q).proj = U q) : Q ⟶ thomPair ℂ C.Fiber :=
  completedSquarePairMap C v hv
    (horizontalLabelledSection C sec hsec a U 0)
    (horizontalLabelledSection C sec hsec b U 1)
    (fun s ↦ hnonzero a ⟨U (s, 0), hU₀ s⟩)
    (fun s ↦ hnonzero b ⟨U (s, 1), hU₁ s⟩)
    (fun s ↦ (hpv (s, 0)).symm) (fun s ↦ (hpv (s, 1)).symm)

theorem labelledSquareLift_proj (a b : ι) (U : C(Square, X))
    (hU₀ : ∀ s, U (s, 0) ∈ L a) (hU₁ : ∀ s, U (s, 1) ∈ L b)
    (v : C(Square, C.TotalSpace)) (hv : ∀ q, (v q).2 ≠ 0)
    (hpv : ∀ q, (v q).proj = U q) (q : Square) :
    (TopPair.Hom.fst (labelledSquareLift C L sec hsec hnonzero a b U hU₀ hU₁ v hv hpv) q).proj = U q :=
  (completedSquarePairMap_proj C v hv _ _ _ _ _ _ q).trans (hpv q)

theorem labelledSquareLift_bottom (a b : ι) (U : C(Square, X))
    (hU₀ : ∀ s, U (s, 0) ∈ L a) (hU₁ : ∀ s, U (s, 1) ∈ L b)
    (v : C(Square, C.TotalSpace)) (hv : ∀ q, (v q).2 ≠ 0)
    (hpv : ∀ q, (v q).proj = U q) (s : I) :
    TopPair.Hom.fst (labelledSquareLift C L sec hsec hnonzero a b U hU₀ hU₁ v hv hpv) (s, 0) =
      (⟨U (s, 0), sec a (U (s, 0))⟩ : C.TotalSpace) :=
  completedSquarePairMap_bottom C v hv _ _ _ _ _ _ s

theorem labelledSquareLift_top (a b : ι) (U : C(Square, X))
    (hU₀ : ∀ s, U (s, 0) ∈ L a) (hU₁ : ∀ s, U (s, 1) ∈ L b)
    (v : C(Square, C.TotalSpace)) (hv : ∀ q, (v q).2 ≠ 0)
    (hpv : ∀ q, (v q).proj = U q) (s : I) :
    TopPair.Hom.fst (labelledSquareLift C L sec hsec hnonzero a b U hU₀ hU₁ v hv hpv) (s, 1) =
      (⟨U (s, 1), sec b (U (s, 1))⟩ : C.TotalSpace) :=
  completedSquarePairMap_top C v hv _ _ _ _ _ _ s

/-- Matching actual full chord frames is enough to match the actual full
Thom lifts. No choice of a second matching section is required. -/
theorem labelledSquareLift_end_eq (a b : ι) (U V : C(Square, X))
    (hU₀ : ∀ s, U (s, 0) ∈ L a) (hU₁ : ∀ s, U (s, 1) ∈ L b)
    (hV₀ : ∀ s, V (s, 0) ∈ L a) (hV₁ : ∀ s, V (s, 1) ∈ L b)
    (v w : C(Square, C.TotalSpace))
    (hv : ∀ q, (v q).2 ≠ 0) (hw : ∀ q, (w q).2 ≠ 0)
    (hpv : ∀ q, (v q).proj = U q) (hpw : ∀ q, (w q).proj = V q)
    (d e : Bool) (hframe : ∀ t, v (if d then 1 else 0, t) = w (if e then 1 else 0, t)) (t : I) :
    TopPair.Hom.fst (labelledSquareLift C L sec hsec hnonzero a b U hU₀ hU₁ v hv hpv)
        (if d then 1 else 0, t) =
      TopPair.Hom.fst (labelledSquareLift C L sec hsec hnonzero a b V hV₀ hV₁ w hw hpw)
        (if e then 1 else 0, t) := by
  have hbase (r : I) : U (if d then 1 else 0, r) = V (if e then 1 else 0, r) :=
    (hpv _).symm.trans ((congrArg (fun z : C.TotalSpace ↦ z.proj) (hframe r)).trans (hpw _))
  apply completedSquarePairMap_end_eq C v w hv hw _ _ _ _ _ _ _ _ _ _ _ _ d e hframe
  · exact congrArg (fun x : X ↦ (⟨x, sec a x⟩ : C.TotalSpace)) (hbase 0)
  · exact congrArg (fun x : X ↦ (⟨x, sec b x⟩ : C.TotalSpace)) (hbase 1)

end JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry
