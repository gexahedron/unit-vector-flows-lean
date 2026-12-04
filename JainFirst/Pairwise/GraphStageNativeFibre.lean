module

public import JainFirst.Pairwise.GraphStageNativeMaslov
public import JainFirst.Floer.GraphStageDiscFibre
import all JainFirst.Floer.GraphStageDiscFibre

/-!
# The entire original actual-Maslov-two stage evaluation fibre

The carrier is the existing `MaslovTwoEvaluationFiber`, with the original
squared tangent determinant winding. Actual full relative classes and
the original marked conformal quotient remain unchanged. The proved native
calibration gives a finite enumeration by inactive physical darts and their
hemispheres. Classwise evaluation is the original evaluation map.
-/

public noncomputable section

open CategoryTheory Function Set TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise.NativeGraphStage

open Floer Floer.V4 GraphCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- Enumerate the entire original actual-Maslov-two fibre. The transition
through total degree one retains each original class and quotient element. -/
def maslovTwoFibreEquiv (s : Finset E) (p : edgeStage s) :
    MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (mixedStageDiscMaslov G φ (some s)) p ≃ (StageEquatorDart s × Bool) :=
  (graphStageMaslovTwoFibreEquiv_of_calibration s (mixedStageDiscMaslov G φ (some s))
    (maslov_two_iff_degree_one G φ s) p).trans (graphStageDegreeOneFibreEquiv s p)

/-- The complete original actual-Maslov-two fibre is finite; finiteness
is a conclusion of the literal full-class classification. -/
instance maslovTwoFibre_finite (s : Finset E) (p : edgeStage s) :
    Finite (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (mixedStageDiscMaslov G φ (some s)) p) :=
  Finite.of_equiv (StageEquatorDart s × Bool) (maslovTwoFibreEquiv G φ s p).symm

/-- Read back the entire original integral class of each actual fibre
element from its physical dart and hemisphere. -/
theorem maslovTwoFibreEquiv_class (s : Finset E) (p : edgeStage s)
    (u : MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (mixedStageDiscMaslov G φ (some s)) p) :
    u.1.val = graphStageDiscClass s
      (maslovTwoFibreEquiv G φ s p u).1.val.1
      (maslovTwoFibreEquiv G φ s p u).1.property
      (maslovTwoFibreEquiv G φ s p u).1.val.2
      (maslovTwoFibreEquiv G φ s p u).2 p :=
  graphStageDegreeOneFibreEquiv_class s p
    (graphStageMaslovTwoFibreEquiv_of_calibration s (mixedStageDiscMaslov G φ (some s))
      (maslov_two_iff_degree_one G φ s) p u)

/-- Actual Maslov-two marked discs occur twice at each inactive physical
dart and nowhere else in the original full-class fibre. -/
theorem maslovTwoFibre_card (s : Finset E) (p : edgeStage s) :
    Nat.card (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (mixedStageDiscMaslov G φ (some s)) p) =
      Fintype.card (StageEquatorDart s) * 2 := by
  rw [Nat.card_congr (maslovTwoFibreEquiv G φ s p), Nat.card_eq_fintype_card]
  simp

omit [Fintype V] G φ in
/-- Literal splitting of an inactive dart into its original edge and side. -/
def inactiveDartEquiv (s : Finset E) :
    StageEquatorDart s ≃ ({e : E // e ∉ s} × Bool) where
  toFun d := (⟨d.val.1, d.property⟩, d.val.2)
  invFun a := ⟨(a.1.val, a.2), a.1.property⟩
  left_inv d := by cases d; rfl
  right_inv a := by cases a; rfl

/-- The complete actual-Maslov-two evaluation fibre has exactly four
elements per unreplaced edge of the original graph. -/
theorem maslovTwoFibre_card_edges (s : Finset E) (p : edgeStage s) :
    Nat.card (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (mixedStageDiscMaslov G φ (some s)) p) =
      (Fintype.card E - s.card) * 4 := by
  rw [maslovTwoFibre_card, Fintype.card_congr (inactiveDartEquiv s)]
  simp only [Fintype.card_prod, Fintype.card_bool,
    Fintype.card_subtype_compl (fun e : E ↦ e ∈ s), Fintype.card_coe]
  omega

/-- A round actual-Maslov-two disc through any original stage point
exists exactly when an unreplaced graph edge exists. -/
theorem maslovTwoFibre_nonempty_iff (s : Finset E) (p : edgeStage s) :
    Nonempty (MaslovTwoEvaluationFiber (potentialProductStructure (Dart E))
      (mixedStageDiscMaslov G φ (some s)) p) ↔ ∃ e : E, e ∉ s := by
  constructor
  · rintro ⟨u⟩
    exact ⟨(maslovTwoFibreEquiv G φ s p u).1.val.1,
      (maslovTwoFibreEquiv G φ s p u).1.property⟩
  · rintro ⟨e, he⟩
    exact ⟨(maslovTwoFibreEquiv G φ s p).symm (⟨(e, false), he⟩, false)⟩

/-- Among all full relative classes of actual determinant Maslov two,
precisely the literal hemisphere insertion classes admit round discs. -/
theorem maslovTwoClass_has_disc_iff (s : Finset E) (B : DiscClass (edgeStage s))
    (hμ : mixedStageDiscMaslov G φ (some s) B = 2) (p : edgeStage s) :
    Nonempty (DiscModuli (potentialProductStructure (Dart E)) 1 B) ↔
      ∃ (e : E) (he : e ∉ s) (b k : Bool), B = graphStageDiscClass s e he b k p := by
  constructor
  · rintro ⟨q⟩
    obtain ⟨r, _⟩ := Quotient.exists_rep q
    have hr : mixedStageDiscMaslov G φ (some s) r.map.val.relClass = 2 := by
      rw [r.class_eq]
      exact hμ
    obtain ⟨e, he, b, k, hk⟩ := maslov_two_disc_class G φ s r.map hr p
    exact ⟨e, he, b, k, r.class_eq.symm.trans hk⟩
  · rintro ⟨e, he, b, k, rfl⟩
    exact ⟨(graphStageClassEvaluationHomeomorph s e he b k p).symm p⟩

/-- In every realized actual-Maslov-two full class, the original marked
conformal quotient evaluates homeomorphically to the original graph stage. -/
theorem maslovTwoClass_evaluation_homeomorph (s : Finset E)
    (B : DiscClass (edgeStage s)) (hμ : mixedStageDiscMaslov G φ (some s) B = 2)
    (q : DiscModuli (potentialProductStructure (Dart E)) 1 B) :
    ∃ h : DiscModuli (potentialProductStructure (Dart E)) 1 B ≃ₜ edgeStage s,
      ∀ u, h u = DiscModuli.eval 0 u := by
  obtain ⟨p⟩ : Nonempty (edgeStage s) := ⟨DiscModuli.eval 0 q⟩
  obtain ⟨e, he, b, k, rfl⟩ := (maslovTwoClass_has_disc_iff G φ s B hμ p).1 ⟨q⟩
  exact ⟨graphStageClassEvaluationHomeomorph s e he b k p,
    graphStageClassEvaluationHomeomorph_apply s e he b k p⟩

/-- The classwise count in every realized actual-Maslov-two full class
is exactly one at each point of the original graph stage. -/
theorem maslovTwoClass_fibre_card (s : Finset E)
    (B : DiscClass (edgeStage s)) (hμ : mixedStageDiscMaslov G φ (some s) B = 2)
    (q : DiscModuli (potentialProductStructure (Dart E)) 1 B) (p : edgeStage s) :
    Nat.card (DiscEvaluationFiber (potentialProductStructure (Dart E)) B p) = 1 := by
  obtain ⟨e, he, b, k, rfl⟩ := (maslovTwoClass_has_disc_iff G φ s B hμ p).1 ⟨q⟩
  exact graphStageClassFibre_card s e he b k p p

end JainFirst.Pairwise.NativeGraphStage
