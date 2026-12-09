module

public import JainFirst.Pairwise.HamiltonianCoefficientGauge
public import JainFirst.Floer.SignedSquareClassCore
import all JainFirst.Floer.SignedSquareClassCore
import all JainFirst.RelativeEvaluationCore
import Mathlib.Tactic.Abel

/-!
# The actual endpoint boundary of a labelled square

The formal endpoint chain includes the full transverse chord and both
labelled endpoint vertices. Consequently a gauge on open square classes can
be chosen simultaneously for all actual generators, once their two
coefficient evaluations agree on closed classes.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory HomologicalComplex Set TauCeti
open HomologicalComplex.homotopyCofiber

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Q" => ChordInterval × ChordInterval

variable {X ι : Type} [TopologicalSpace X] (L : ι → Set X) (a b : ι)

/-- The actual endpoint chain determined by the full chord and the two
possibly distinct boundary labels. -/
def signedChordEndChain (f : C(ChordInterval, X)) (h₀ : f 0 ∈ L a) (h₁ : f 1 ∈ L b) :
    (polygonComplex (TopCat.of X) L).X 1 :=
  inrX (labelledInclusion (TopCat.of X) L) 1 (simplexChain (f.comp orientedEdge)) +
    inlX (labelledInclusion (TopCat.of X) L) 0 1 rfl
      (PolygonClass.side (X := TopCat.of X) L a 0
        (simplexChain (ContinuousMap.const _ (⟨f 0, h₀⟩ : L a))) -
       PolygonClass.side (X := TopCat.of X) L b 0
        (simplexChain (ContinuousMap.const _ (⟨f 1, h₁⟩ : L b))))

-- Keeping this elementary identity on abstract additive groups avoids
-- normalizing the large singular-chain objects during the algebra proof.
private theorem combineEndpointChains {A B₀ B₁ V W : Type}
    [AddCommGroup A] [AddCommGroup B₀] [AddCommGroup B₁] [AddCommGroup V] [AddCommGroup W]
    (edge : A →+ W) (vertex : V →+ W) (lower : B₀ →+ V) (upper : B₁ →+ V)
    (e₀ e₁ : A) (l₀ l₁ : B₀) (u₀ u₁ : B₁) :
    edge (e₁ - e₀) + vertex (lower (l₁ - l₀) - upper (u₁ - u₀)) =
      (edge e₁ + vertex (lower l₁ - upper u₁)) -
        (edge e₀ + vertex (lower l₀ - upper u₀)) := by
  simp only [map_sub]
  abel

/-- The boundary of an actual signed square is the difference of the two
actual chord-end chains. The positive-length input appears first. -/
theorem signedSquareClass_boundary_eq_endChain_sub (F : C(Q, X))
    (h₀ : ∀ s, F (s, 0) ∈ L a) (h₁ : ∀ s, F (s, 1) ∈ L b) :
    PolygonClass.boundary (X := TopCat.of X) L (signedSquareClass L a b F h₀ h₁) =
      signedChordEndChain L a b (signedSquareEnd F 1) (h₀ 1) (h₁ 1) -
      signedChordEndChain L a b (signedSquareEnd F 0) (h₀ 0) (h₁ 0) := by
  refine (signedSquareClass_boundary L a b F h₀ h₁).trans ?_
  exact combineEndpointChains
    (inrX (labelledInclusion (TopCat.of X) L) 1).hom.toAddMonoidHom
    (inlX (labelledInclusion (TopCat.of X) L) 0 1 rfl).hom.toAddMonoidHom
    (PolygonClass.side (X := TopCat.of X) L a 0).hom.toAddMonoidHom
    (PolygonClass.side (X := TopCat.of X) L b 0).hom.toAddMonoidHom
    (simplexChain ((signedSquareEnd F 0).comp orientedEdge))
    (simplexChain ((signedSquareEnd F 1).comp orientedEdge))
    (simplexChain (ContinuousMap.const _ (signedSquareSide L a F 0 h₀ 0)))
    (simplexChain (ContinuousMap.const _ (signedSquareSide L a F 0 h₀ 1)))
    (simplexChain (ContinuousMap.const _ (signedSquareSide L b F 1 h₁ 0)))
    (simplexChain (ContinuousMap.const _ (signedSquareSide L b F 1 h₁ 1)))

variable {C Γ : Type} [AddCommGroup C]

/-- Agreement on every closed labelled class gives one endpoint gauge for
all squares, even if some ordered pairs admit no squares. -/
theorem exists_signedSquare_endpoint_gauge
    (old new : PolygonClass (TopCat.of X) L →ₗ[ℤ] C)
    (hclosed : ∀ c : PolygonClass (TopCat.of X) L, PolygonClass.boundary (X := TopCat.of X) L c = 0 → new c = old c)
    (chord : Γ → C(ChordInterval, X)) (hL : ∀ x, chord x 0 ∈ L a)
    (hU : ∀ x, chord x 1 ∈ L b) :
    ∃ gauge : Γ → C, ∀ (input output : Γ) (F : C(Q, X))
      (h₀ : ∀ s, F (s, 0) ∈ L a) (h₁ : ∀ s, F (s, 1) ∈ L b),
      signedSquareEnd F 1 = chord input → signedSquareEnd F 0 = chord output →
        new (signedSquareClass L a b F h₀ h₁) -
          old (signedSquareClass L a b F h₀ h₁) = gauge input - gauge output := by
  obtain ⟨gauge, hg⟩ := Pairwise.exists_endpoint_gauge_of_agree_on_closed
    (A := ↥(PolygonClass (TopCat.of X) L))
    (B := ↥((polygonComplex (TopCat.of X) L).X 1)) (C := C) (Γ := Γ)
    (PolygonClass.boundary (X := TopCat.of X) L).toAddMonoidHom.toIntLinearMap
    old.toAddMonoidHom.toIntLinearMap new.toAddMonoidHom.toIntLinearMap
    (fun x ↦ signedChordEndChain L a b (chord x) (hL x) (hU x)) hclosed
  refine ⟨gauge, fun x y F h₀ h₁ hInput hOutput ↦ hg x y _ ?_⟩
  have he (f g : C(ChordInterval, X)) (hf : f = g)
      (hf₀ : f 0 ∈ L a) (hf₁ : f 1 ∈ L b) (hg₀ : g 0 ∈ L a) (hg₁ : g 1 ∈ L b) :
      signedChordEndChain L a b f hf₀ hf₁ = signedChordEndChain L a b g hg₀ hg₁ := by
    subst g
    rfl
  exact (signedSquareClass_boundary_eq_endChain_sub L a b F h₀ h₁).trans
    (congrArg₂ (· - ·) (he _ _ hInput _ _ _ _) (he _ _ hOutput _ _ _ _))

end JainFirst.Floer
