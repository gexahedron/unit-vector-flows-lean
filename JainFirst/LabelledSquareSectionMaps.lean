module

public import JainFirst.FramedSquareThomWinding

/-!
# Actual relative square sections from labelled boundary data

Matching nonzero line frames on two squares and prescribed nonzero labelled
boundary sections determine actual maps into the line Thom pair. The scalar
extension supplies their common nonzero vertical traces.
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory TauCeti
open scoped unitInterval

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

local notation "Square" => I × I
local notation "Q" => squareBoundaryPair

variable {X : TopCat.{0}} {ι κ : Type} (C : VectorBundleCore ℂ X ℂ κ)

/-- A square section nonzero along its full boundary defines an actual map
of pairs into the line Thom pair. -/
def lineSquarePairMap (f : C(Square, C.TotalSpace))
    (hf : ∀ q ∈ unitSquareBoundary, (f q).2 ≠ 0) : Q ⟶ thomPair ℂ C.Fiber :=
  TopPair.ofSubsetMap (TopCat.ofHom f) (fun q hq ↦ mem_zeroSectionCompl.mpr (hf q hq))

theorem lineSquarePairMap_fst_apply (f : C(Square, C.TotalSpace))
    (hf : ∀ q ∈ unitSquareBoundary, (f q).2 ≠ 0) (q : Square) :
    TopPair.Hom.fst (lineSquarePairMap C f hf) q = f q := by
  rw [lineSquarePairMap, TopPair.ofSubsetMap_fst_apply]
  rfl

variable (L : ι → Set X) (sec : ι → ∀ x : X, C.Fiber x)
  (hsec : ∀ j, Continuous fun x ↦ (⟨x, sec j x⟩ : C.TotalSpace))
  (hnonzero : ∀ j, ∀ x : L j, sec j x.val ≠ 0)

include hsec hnonzero in
/-- The actual maps of pairs used in the canonical winding formula exist
from the prescribed labelled sections and common end frames alone. -/
theorem exists_labelledSquarePairMaps (a b : ι) (F G : C(Square, X))
    (hF₀ : ∀ s, F (s, 0) ∈ L a) (hF₁ : ∀ s, F (s, 1) ∈ L b)
    (hG₀ : ∀ s, G (s, 0) ∈ L a) (hG₁ : ∀ s, G (s, 1) ∈ L b)
    (v w : C(Square, C.TotalSpace)) (hv : ∀ q, (v q).2 ≠ 0) (hw : ∀ q, (w q).2 ≠ 0)
    (hpv : ∀ q, (v q).proj = F q) (hpw : ∀ q, (w q).proj = G q)
    (hvl : ∀ t, v (0, t) = w (0, t)) (hvr : ∀ t, v (1, t) = w (1, t)) :
    ∃ f g : Q ⟶ thomPair ℂ C.Fiber,
      (∀ q, (TopPair.Hom.fst f q).proj = F q) ∧
      (∀ q, (TopPair.Hom.fst g q).proj = G q) ∧
      (∀ s, TopPair.Hom.fst f (s, 0) = (⟨F (s, 0), sec a (F (s, 0))⟩ : C.TotalSpace)) ∧
      (∀ s, TopPair.Hom.fst f (s, 1) = (⟨F (s, 1), sec b (F (s, 1))⟩ : C.TotalSpace)) ∧
      (∀ s, TopPair.Hom.fst g (s, 0) = (⟨G (s, 0), sec a (G (s, 0))⟩ : C.TotalSpace)) ∧
      (∀ s, TopPair.Hom.fst g (s, 1) = (⟨G (s, 1), sec b (G (s, 1))⟩ : C.TotalSpace)) ∧
      (∀ t, TopPair.Hom.fst f (0, t) = TopPair.Hom.fst g (0, t)) ∧
      (∀ t, TopPair.Hom.fst f (1, t) = TopPair.Hom.fst g (1, t)) := by
  let sideSection (j : ι) (U : C(Square, X)) (t : I) : C(I, C.TotalSpace) :=
    ⟨fun s ↦ ⟨U (s, t), sec j (U (s, t))⟩,
      (hsec j).comp (U.continuous.comp (continuous_id.prodMk continuous_const))⟩
  have hl (t : I) : F (0, t) = G (0, t) :=
    (hpv _).symm.trans ((congrArg (fun q : C.TotalSpace ↦ q.proj) (hvl t)).trans (hpw _))
  have hr (t : I) : F (1, t) = G (1, t) :=
    (hpv _).symm.trans ((congrArg (fun q : C.TotalSpace ↦ q.proj) (hvr t)).trans (hpw _))
  obtain ⟨f, g, hpf, hpg, hf₀, hf₁, hg₀, hg₁, hfl, hfr, hn⟩ :=
    exists_commonEndFramedSquareSections C v w hv hw
      (sideSection a F 0) (sideSection b F 1) (sideSection a G 0) (sideSection b G 1)
      (fun s ↦ hnonzero a ⟨F (s, 0), hF₀ s⟩)
      (fun s ↦ hnonzero b ⟨F (s, 1), hF₁ s⟩)
      (fun s ↦ hnonzero a ⟨G (s, 0), hG₀ s⟩)
      (fun s ↦ hnonzero b ⟨G (s, 1), hG₁ s⟩)
      (fun s ↦ (hpv (s, 0)).symm) (fun s ↦ (hpv (s, 1)).symm)
      (fun s ↦ (hpw (s, 0)).symm) (fun s ↦ (hpw (s, 1)).symm) hvl hvr
      ⟨congrArg (fun x : X ↦ (⟨x, sec a x⟩ : C.TotalSpace)) (hl 0),
        congrArg (fun x : X ↦ (⟨x, sec b x⟩ : C.TotalSpace)) (hl 1)⟩
      ⟨congrArg (fun x : X ↦ (⟨x, sec a x⟩ : C.TotalSpace)) (hr 0),
        congrArg (fun x : X ↦ (⟨x, sec b x⟩ : C.TotalSpace)) (hr 1)⟩
  refine ⟨lineSquarePairMap C f (fun q hq ↦ (hn q hq).1),
    lineSquarePairMap C g (fun q hq ↦ (hn q hq).2), ?_⟩
  simp only [lineSquarePairMap_fst_apply]
  exact ⟨fun q ↦ (hpf q).trans (hpv q), fun q ↦ (hpg q).trans (hpw q),
    hf₀, hf₁, hg₀, hg₁, hfl, hfr⟩

end JainFirst
