module

public import JainFirst.SquareBoundaryWinding
public import JainFirst.ClosedLabelledThomWinding
public import JainFirst.Floer.SignedSquareRepeatedLabel
public import Mathlib.Analysis.Convex.Contractible
import all JainFirst.RelativeLineWinding
import all JainFirst.Floer.StripClassCore
import all JainFirst.RelativeEvaluationCore

/-!
# Thom evaluation of actual labelled square differences

The canonical labelled Thom map is evaluated on the literal difference of
two square representatives. An extending nonzero line frame converts each
square's Thom pairing into scalar winding on the full boundary.
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory HomologicalComplex TauCeti
open JainFirst.Floer
open scoped unitInterval

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cᵣ" P => TopPair.singularChainComplex P Zₘ
local notation "Square" => I × I
local notation "Q" => squareBoundaryPair

/-- The ambient square is contractible, independently of its full boundary. -/
theorem contractibleSpace_squareBoundaryPair : ContractibleSpace (Q).fst := by
  let : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  change ContractibleSpace (I × I)
  infer_instance

variable {X : TopCat.{0}} {ι κ : Type} (L : ι → Set X)

/-- The closed labelled class of two actual squares with the same end maps. -/
def closedSignedSquareDifference (a b : ι) (F G : C(Square, X))
    (hF₀ : ∀ s, F (s, 0) ∈ L a) (hF₁ : ∀ s, F (s, 1) ∈ L b)
    (hG₀ : ∀ s, G (s, 0) ∈ L a) (hG₁ : ∀ s, G (s, 1) ∈ L b)
    (hl : ∀ t, F (0, t) = G (0, t)) (hr : ∀ t, F (1, t) = G (1, t)) :
    (PolygonClass.boundary L).ker :=
  ⟨signedSquareClass L a b F hF₀ hF₁ - signedSquareClass L a b G hG₀ hG₁, by
    change PolygonClass.boundary L
      (signedSquareClass L a b F hF₀ hF₁ - signedSquareClass L a b G hG₀ hG₁) = 0
    rw [map_sub, signedSquareClass_boundary_eq_of_ends L a b F G hF₀ hF₁ hG₀ hG₁ hl hr,
      sub_self]⟩

variable (C : VectorBundleCore ℂ X ℂ κ)
  (sec : ι → ∀ x : X, C.Fiber x)
  (hsec : ∀ j, Continuous fun x ↦ (⟨x, sec j x⟩ : C.TotalSpace))
  (hnonzero : ∀ j, ∀ x : L j, sec j x.val ≠ 0)

local notation "T" => thomPair ℂ C.Fiber

/-- The canonical labelled-to-Thom image is the difference of the two
actual square homology classes. The hypotheses specify only actual maps,
projections, and boundary values. -/
theorem labelledThom_signedSquare_difference_homology (a b : ι) (F G : C(Square, X))
    (hF₀ : ∀ s, F (s, 0) ∈ L a) (hF₁ : ∀ s, F (s, 1) ∈ L b)
    (hG₀ : ∀ s, G (s, 0) ∈ L a) (hG₁ : ∀ s, G (s, 1) ∈ L b)
    (hleft : ∀ t, F (0, t) = G (0, t)) (hright : ∀ t, F (1, t) = G (1, t))
    (f g : Q ⟶ T)
    (hpf : ∀ q, (TopPair.Hom.fst f q).proj = F q)
    (hpg : ∀ q, (TopPair.Hom.fst g q).proj = G q)
    (hf₀ : ∀ s, TopPair.Hom.fst f (s, 0) = (⟨F (s, 0), sec a (F (s, 0))⟩ : C.TotalSpace))
    (hf₁ : ∀ s, TopPair.Hom.fst f (s, 1) = (⟨F (s, 1), sec b (F (s, 1))⟩ : C.TotalSpace))
    (hg₀ : ∀ s, TopPair.Hom.fst g (s, 0) = (⟨G (s, 0), sec a (G (s, 0))⟩ : C.TotalSpace))
    (hg₁ : ∀ s, TopPair.Hom.fst g (s, 1) = (⟨G (s, 1), sec b (G (s, 1))⟩ : C.TotalSpace))
    (hl : ∀ t, TopPair.Hom.fst f (0, t) = TopPair.Hom.fst g (0, t))
    (hr : ∀ t, TopPair.Hom.fst f (1, t) = TopPair.Hom.fst g (1, t)) :
    homologyMap (labelledThomChainMap L C sec hsec hnonzero) 2
        (closedLabelledHomologyLift L
          (closedSignedSquareDifference L a b F G hF₀ hF₁ hG₀ hG₁ hleft hright)) =
      TopPair.singularHomologyMap f Zₘ 2 orientedSquareRelativeClass -
        TopPair.singularHomologyMap g Zₘ 2 orientedSquareRelativeClass := by
  apply (ModuleCat.mono_iff_injective ((Cᵣ T).homologyι 2)).mp inferInstance
  rw [← ModuleCat.comp_apply, homologyι_naturality, ModuleCat.comp_apply,
    closedLabelledHomologyLift_class]
  rw [map_sub, map_orientedSquareRelativeClass_rep, map_orientedSquareRelativeClass_rep,
    ← map_sub, ← map_sub]
  exact labelledThom_signedSquare_difference C L sec hsec hnonzero a b F G
    hF₀ hF₁ hG₀ hG₁ (TopPair.Hom.fst f).hom (TopPair.Hom.fst g).hom
    hpf hpg hf₀ hf₁ hg₀ hg₁ hl hr

/-- Evaluation of the canonical closed labelled integer on two actual
full-boundary square maps into the line bundle. -/
theorem closedLabelledThomWinding_signedSquare_difference (a b : ι) (F G : C(Square, X))
    (hF₀ : ∀ s, F (s, 0) ∈ L a) (hF₁ : ∀ s, F (s, 1) ∈ L b)
    (hG₀ : ∀ s, G (s, 0) ∈ L a) (hG₁ : ∀ s, G (s, 1) ∈ L b)
    (hleft : ∀ t, F (0, t) = G (0, t)) (hright : ∀ t, F (1, t) = G (1, t))
    (f g : Q ⟶ T)
    (hpf : ∀ q, (TopPair.Hom.fst f q).proj = F q)
    (hpg : ∀ q, (TopPair.Hom.fst g q).proj = G q)
    (hf₀ : ∀ s, TopPair.Hom.fst f (s, 0) = (⟨F (s, 0), sec a (F (s, 0))⟩ : C.TotalSpace))
    (hf₁ : ∀ s, TopPair.Hom.fst f (s, 1) = (⟨F (s, 1), sec b (F (s, 1))⟩ : C.TotalSpace))
    (hg₀ : ∀ s, TopPair.Hom.fst g (s, 0) = (⟨G (s, 0), sec a (G (s, 0))⟩ : C.TotalSpace))
    (hg₁ : ∀ s, TopPair.Hom.fst g (s, 1) = (⟨G (s, 1), sec b (G (s, 1))⟩ : C.TotalSpace))
    (hl : ∀ t, TopPair.Hom.fst f (0, t) = TopPair.Hom.fst g (0, t))
    (hr : ∀ t, TopPair.Hom.fst f (1, t) = TopPair.Hom.fst g (1, t)) :
    closedLabelledThomWinding L C sec hsec hnonzero
        (closedSignedSquareDifference L a b F G hF₀ hF₁ hG₀ hG₁ hleft hright) =
      complexLineSectionWinding f orientedSquareRelativeClass -
        complexLineSectionWinding g orientedSquareRelativeClass := by
  rw [closedLabelledThomWinding_eq,
    labelledThom_signedSquare_difference_homology L C sec hsec hnonzero a b F G
      hF₀ hF₁ hG₀ hG₁ hleft hright f g hpf hpg hf₀ hf₁ hg₀ hg₁ hl hr, map_sub]
  rfl

omit L sec hsec hnonzero in
/-- The Thom pairing of an actual square written in a nonzero extending
line frame is the scalar winding of that square. -/
theorem complexLineSectionWinding_scaledSquare (f : Q ⟶ complexPuncturedPair)
    (v : C(Square, C.TotalSpace)) (hv : ∀ q, (v q).2 ≠ 0) :
    complexLineSectionWinding (scaleFramePairMap f v hv) orientedSquareRelativeClass =
      complexRelativeWinding (TopPair.singularHomologyMap f Zₘ 2 orientedSquareRelativeClass) := by
  let := contractibleSpace_squareBoundaryPair
  exact ConcreteCategory.congr_hom (complexLineSectionWinding_scaleFramePairMap f v hv)
    orientedSquareRelativeClass

omit L sec hsec hnonzero in
/-- Two actual framed Thom squares have relative winding equal to the full
integer degree of the four horizontal scalar phases. -/
theorem complexLineSectionWinding_scaledSquare_difference (f g : Q ⟶ complexPuncturedPair)
    (v w : C(Square, C.TotalSpace)) (hv : ∀ q, (v q).2 ≠ 0) (hw : ∀ q, (w q).2 ≠ 0)
    (hl : ∀ t, TopPair.Hom.fst f (0, t) = TopPair.Hom.fst g (0, t))
    (hr : ∀ t, TopPair.Hom.fst f (1, t) = TopPair.Hom.fst g (1, t)) :
    complexLineSectionWinding (scaleFramePairMap f v hv) orientedSquareRelativeClass -
      complexLineSectionWinding (scaleFramePairMap g w hw) orientedSquareRelativeClass =
      Circle.degree (scalarSquareRelativeLoop f g hl hr) := by
  rw [complexLineSectionWinding_scaledSquare, complexLineSectionWinding_scaledSquare]
  exact complexRelativeWinding_square_difference f g hl hr

end JainFirst
