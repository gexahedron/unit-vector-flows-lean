module

public import JainFirst.SquareThomWinding
public import JainFirst.SquareDeterminantSection
public import JainFirst.DeterminantSquareFrame
import all JainFirst.DiscBoundaryWinding
import all JainFirst.RelativeLineWinding

/-!
# Reading actual square sections in extending frames

An actual relative section and an actual nonzero frame determine their
complex coordinate map. The factorization into coordinate times frame is
proved pointwise. The canonical labelled winding can consequently be read
from the four actual horizontal coordinate phases.
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory HomologicalComplex TauCeti
open JainFirst.Floer
open scoped unitInterval

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Square" => I × I
local notation "Q" => squareBoundaryPair

variable {X : TopCat.{0}} {κ : Type} (C : VectorBundleCore ℂ X ℂ κ)

local notation "T" => thomPair ℂ C.Fiber

/-- The literal complex coordinate of an actual relative line section in
an extending nonzero frame, as a map into the complex Thom pair. -/
def lineFrameCoefficientPairMap {P : TopPair.{0}} (f : P ⟶ T)
    (v : C(P.fst, C.TotalSpace)) (hv : ∀ q, (v q).2 ≠ 0)
    (hproj : ∀ q, (TopPair.Hom.fst f q).proj = (v q).proj) :
    P ⟶ complexPuncturedPair := by
  let a := lineFrameCoefficient C (TopPair.Hom.fst f).hom v hv hproj
  have hb (q : P.snd) : a (P.map q) ≠ 0 := by
    have hg : TopPair.Hom.fst f (P.map q) ∈ zeroSectionCompl ℂ C.Fiber := by
      rw [← TopPair.Hom.w_apply f q]
      exact (TopPair.Hom.snd f q).property
    exact div_ne_zero (mem_zeroSectionCompl.mp hg) (hv _)
  exact TopPair.ofHom (TopCat.ofHom a) (TopCat.ofHom
    ⟨fun q ↦ ⟨a (P.map q), hb q⟩, (a.continuous.comp P.map.hom.continuous).subtype_mk _⟩)
    (TopCat.ext fun _ ↦ rfl)

theorem lineFrameCoefficientPairMap_fst_apply {P : TopPair.{0}} (f : P ⟶ T)
    (v : C(P.fst, C.TotalSpace)) (hv : ∀ q, (v q).2 ≠ 0)
    (hproj : ∀ q, (TopPair.Hom.fst f q).proj = (v q).proj) (q : P.fst) :
    TopPair.Hom.fst (lineFrameCoefficientPairMap C f v hv hproj) q =
      @Div.div ℂ inferInstance (TopPair.Hom.fst f q).2 (v q).2 := rfl

/-- The actual section is its actual scalar coordinate times the supplied
frame; this is a proved equality of maps of pairs. -/
theorem scaleFramePairMap_lineFrameCoefficientPairMap {P : TopPair.{0}} (f : P ⟶ T)
    (v : C(P.fst, C.TotalSpace)) (hv : ∀ q, (v q).2 ≠ 0)
    (hproj : ∀ q, (TopPair.Hom.fst f q).proj = (v q).proj) :
    scaleFramePairMap (lineFrameCoefficientPairMap C f v hv hproj) v hv = f := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro q
  rw [scaleFramePairMap_fst_apply]
  exact lineFrameCoefficient_smul C (TopPair.Hom.fst f).hom v hv hproj q

/-- Matching actual sections and frames give matching scalar coordinates
along the whole specified end face. -/
theorem lineFrameCoefficientPairMap_end (f g : Q ⟶ T)
    (v w : C(Square, C.TotalSpace)) (hv : ∀ q, (v q).2 ≠ 0) (hw : ∀ q, (w q).2 ≠ 0)
    (hpf : ∀ q, (TopPair.Hom.fst f q).proj = (v q).proj)
    (hpg : ∀ q, (TopPair.Hom.fst g q).proj = (w q).proj)
    (s : I) (hf : ∀ t, TopPair.Hom.fst f (s, t) = TopPair.Hom.fst g (s, t))
    (hframe : ∀ t, v (s, t) = w (s, t)) (t : I) :
    TopPair.Hom.fst (lineFrameCoefficientPairMap C f v hv hpf) (s, t) =
      TopPair.Hom.fst (lineFrameCoefficientPairMap C g w hw hpg) (s, t) :=
  congrArg₂ (fun p q : C.TotalSpace ↦ @Div.div ℂ inferInstance p.2 q.2) (hf t) (hframe t)

/-- The actual relative four-path quotient read from the two line frames. -/
def framedSquareRelativeLoop (f g : Q ⟶ T)
    (v w : C(Square, C.TotalSpace)) (hv : ∀ q, (v q).2 ≠ 0) (hw : ∀ q, (w q).2 ≠ 0)
    (hpf : ∀ q, (TopPair.Hom.fst f q).proj = (v q).proj)
    (hpg : ∀ q, (TopPair.Hom.fst g q).proj = (w q).proj)
    (hl : ∀ t, TopPair.Hom.fst f (0, t) = TopPair.Hom.fst g (0, t))
    (hr : ∀ t, TopPair.Hom.fst f (1, t) = TopPair.Hom.fst g (1, t))
    (hvl : ∀ t, v (0, t) = w (0, t)) (hvr : ∀ t, v (1, t) = w (1, t)) :
    Path (1 : Circle) 1 :=
  scalarSquareRelativeLoop (lineFrameCoefficientPairMap C f v hv hpf)
    (lineFrameCoefficientPairMap C g w hw hpg)
    (lineFrameCoefficientPairMap_end C f g v w hv hw hpf hpg 0 hl hvl)
    (lineFrameCoefficientPairMap_end C f g v w hv hw hpf hpg 1 hr hvr)

/-- Pointwise the loop is the quotient of the actual four horizontal
coordinate phases, in the orientation of the square difference. -/
theorem framedSquareRelativeLoop_apply (f g : Q ⟶ T)
    (v w : C(Square, C.TotalSpace)) (hv : ∀ q, (v q).2 ≠ 0) (hw : ∀ q, (w q).2 ≠ 0)
    (hpf : ∀ q, (TopPair.Hom.fst f q).proj = (v q).proj)
    (hpg : ∀ q, (TopPair.Hom.fst g q).proj = (w q).proj)
    (hl : ∀ t, TopPair.Hom.fst f (0, t) = TopPair.Hom.fst g (0, t))
    (hr : ∀ t, TopPair.Hom.fst f (1, t) = TopPair.Hom.fst g (1, t))
    (hvl : ∀ t, v (0, t) = w (0, t)) (hvr : ∀ t, v (1, t) = w (1, t)) (s : I) :
    framedSquareRelativeLoop C f g v w hv hw hpf hpg hl hr hvl hvr s =
      scalarSquareBoundaryPhase (lineFrameCoefficientPairMap C f v hv hpf)
          (squareBoundaryHorizontal 0 (Or.inl rfl) s) /
        scalarSquareBoundaryPhase (lineFrameCoefficientPairMap C f v hv hpf)
          (squareBoundaryHorizontal 1 (Or.inr rfl) s) /
        scalarSquareBoundaryPhase (lineFrameCoefficientPairMap C g w hw hpg)
          (squareBoundaryHorizontal 0 (Or.inl rfl) s) *
        scalarSquareBoundaryPhase (lineFrameCoefficientPairMap C g w hw hpg)
          (squareBoundaryHorizontal 1 (Or.inr rfl) s) := rfl

/-- The relative Thom winding of two actual sections is the degree of
their actual four boundary coordinates in matching extending frames. -/
theorem complexLineSectionWinding_framedSquare_difference (f g : Q ⟶ T)
    (v w : C(Square, C.TotalSpace)) (hv : ∀ q, (v q).2 ≠ 0) (hw : ∀ q, (w q).2 ≠ 0)
    (hpf : ∀ q, (TopPair.Hom.fst f q).proj = (v q).proj)
    (hpg : ∀ q, (TopPair.Hom.fst g q).proj = (w q).proj)
    (hl : ∀ t, TopPair.Hom.fst f (0, t) = TopPair.Hom.fst g (0, t))
    (hr : ∀ t, TopPair.Hom.fst f (1, t) = TopPair.Hom.fst g (1, t))
    (hvl : ∀ t, v (0, t) = w (0, t)) (hvr : ∀ t, v (1, t) = w (1, t)) :
    complexLineSectionWinding f orientedSquareRelativeClass -
      complexLineSectionWinding g orientedSquareRelativeClass =
      Circle.degree (framedSquareRelativeLoop C f g v w hv hw hpf hpg hl hr hvl hvr) := by
  have he := complexLineSectionWinding_scaledSquare_difference C
    (lineFrameCoefficientPairMap C f v hv hpf)
    (lineFrameCoefficientPairMap C g w hw hpg) v w hv hw
    (lineFrameCoefficientPairMap_end C f g v w hv hw hpf hpg 0 hl hvl)
    (lineFrameCoefficientPairMap_end C f g v w hv hw hpf hpg 1 hr hvr)
  rw [scaleFramePairMap_lineFrameCoefficientPairMap,
    scaleFramePairMap_lineFrameCoefficientPairMap] at he
  exact he

variable {ι : Type} (L : ι → Set X)
  (sec : ι → ∀ x : X, C.Fiber x)
  (hsec : ∀ j, Continuous fun x ↦ (⟨x, sec j x⟩ : C.TotalSpace))
  (hnonzero : ∀ j, ∀ x : L j, sec j x.val ≠ 0)

/-- The canonical closed labelled integer equals the degree read from the
actual square sections and actual extending line frames. No factorization,
class evaluation, or winding identity is assumed. -/
theorem closedLabelledThomWinding_framedSquare_difference (a b : ι) (F G : C(Square, X))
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
    (hr : ∀ t, TopPair.Hom.fst f (1, t) = TopPair.Hom.fst g (1, t))
    (v w : C(Square, C.TotalSpace)) (hv : ∀ q, (v q).2 ≠ 0) (hw : ∀ q, (w q).2 ≠ 0)
    (hpv : ∀ q, (v q).proj = F q) (hpw : ∀ q, (w q).proj = G q)
    (hvl : ∀ t, v (0, t) = w (0, t)) (hvr : ∀ t, v (1, t) = w (1, t)) :
    closedLabelledThomWinding L C sec hsec hnonzero
        (closedSignedSquareDifference L a b F G hF₀ hF₁ hG₀ hG₁ hleft hright) =
      Circle.degree (framedSquareRelativeLoop C f g v w hv hw
        (fun q ↦ (hpf q).trans (hpv q).symm) (fun q ↦ (hpg q).trans (hpw q).symm)
        hl hr hvl hvr) := by
  rw [closedLabelledThomWinding_signedSquare_difference L C sec hsec hnonzero a b F G
    hF₀ hF₁ hG₀ hG₁ hleft hright f g hpf hpg hf₀ hf₁ hg₀ hg₁ hl hr]
  exact complexLineSectionWinding_framedSquare_difference C f g v w hv hw _ _
    hl hr hvl hvr

end JainFirst
