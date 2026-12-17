module

public import JainFirst.Floer.Cards.ClassInvariant2Map
public import JainFirst.Floer.PolygonFilling
public import JainFirst.StripRelativeClassSquare
import all JainFirst.Floer.PolygonFilling
import all JainFirst.Floer.StripClass
import all JainFirst.RelativeEvaluation
import all JainFirst.StripRelativeClassSquare

/-! In integral singular chains, a reversed path carries its own simplex.
The following two triangles convert that simplex to the signed forward one. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Convexity HomologicalComplex Set
open HomologicalComplex.homotopyCofiber
open scoped Simplicial

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of X)) Zₘ

variable {M N O V : Type} [TopologicalSpace M] [TopologicalSpace N]

/-- Read a chord in the direction opposite to its physical time. -/
def reverseChord (γ : C(ChordInterval, M)) : C(ChordInterval, M) :=
  γ.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩

theorem reverseChord_apply (γ : C(ChordInterval, M)) (t : ChordInterval) :
    reverseChord γ t = γ (unitInterval.symm t) := rfl

@[simp]
theorem reverseChord_start (γ : C(ChordInterval, M)) : reverseChord γ 0 = γ 1 := by
  change γ (unitInterval.symm 0) = γ 1
  rw [unitInterval.symm_zero]

@[simp]
theorem reverseChord_finish (γ : C(ChordInterval, M)) : reverseChord γ 1 = γ 0 := by
  change γ (unitInterval.symm 1) = γ 0
  rw [unitInterval.symm_one]

/-- The triangle with times `(0,1,0)` and the constant triangle at time zero. -/
def outputReversalChain (γ : C(ChordInterval, M)) : (Cₛ M).X 2 :=
  simplexChain (γ.comp (simplexWeight 1)) +
    simplexChain (ContinuousMap.const (StdSimplex ℝ (Fin 3)) (γ 0))

/-- The added constant simplex cancels the repeated-vertex face with its
literal sign in the unnormalized integral chain complex. -/
theorem outputReversalChain_boundary (γ : C(ChordInterval, M)) :
    (Cₛ M).d 2 1 (outputReversalChain γ) =
      simplexChain ((reverseChord γ).comp orientedEdge) + simplexChain (γ.comp orientedEdge) := by
  have h₀ : (γ.comp (simplexWeight 1)).comp (simplexFace 0) =
      (reverseChord γ).comp orientedEdge := by
    ext q
    apply congrArg γ
    apply Subtype.ext
    change (simplexFace 0 q).weights 1 = 1 - q.weights 1
    exact (StdSimplex.weights_map_succAbove_of_eq
      (show (0 : Fin 3).succAbove 0 = 1 from rfl) q).trans (by linarith [q.total_fin_two])
  have h₁ : (γ.comp (simplexWeight 1)).comp (simplexFace 1) =
      ContinuousMap.const (StdSimplex ℝ (Fin 2)) (γ 0) := by
    ext q
    apply congrArg γ
    apply Subtype.ext
    exact StdSimplex.weights_map_succAbove_self (1 : Fin 3) q
  have h₂ : (γ.comp (simplexWeight 1)).comp (simplexFace 2) = γ.comp orientedEdge := by
    ext q
    apply congrArg γ
    apply Subtype.ext
    exact StdSimplex.weights_map_succAbove_of_eq
      (show (2 : Fin 3).succAbove 1 = 1 from rfl) q
  rw [outputReversalChain, map_add]
  change (Cₛ M).d 2 1 (squareSimplexChain (X := TopCat.of M) (γ.comp (simplexWeight 1))) +
    (Cₛ M).d 2 1 (squareSimplexChain (X := TopCat.of M) (ContinuousMap.const _ (γ 0))) =
      squareSimplexChain (X := TopCat.of M) ((reverseChord γ).comp orientedEdge) +
        squareSimplexChain (X := TopCat.of M) (γ.comp orientedEdge)
  rw [d_squareSimplexChain_two, d_squareSimplexChain_two, h₀, h₁, h₂]
  simp only [ContinuousMap.const_comp]
  abel

/-- The output-orientation correction is purely ambient. -/
def outputReversalClass (L : O → Set M) (γ : C(ChordInterval, M)) :
    PolygonClass (TopCat.of M) L :=
  PolygonClass.ofChains (X := TopCat.of M) L (outputReversalChain γ) 0

/-- The correction contributes exactly the two opposite parametrizations
as singular edges. Its labelled endpoint component is zero. -/
theorem outputReversalClass_boundary (L : O → Set M) (γ : C(ChordInterval, M)) :
    PolygonClass.boundary (X := TopCat.of M) L (outputReversalClass L γ) =
      inrX (labelledInclusion (TopCat.of M) L) 1
        (simplexChain ((reverseChord γ).comp orientedEdge) + simplexChain (γ.comp orientedEdge)) := by
  rw [outputReversalClass, PolygonClass.boundary_ofChains, outputReversalChain_boundary]
  simp

/-- The correction is natural for the actual maps of ambient spaces and
labelled sides, including maps that identify two labels. -/
theorem outputReversalClass_map (L : O → Set M) (A : V → Set N)
    (f : TopCat.of M ⟶ TopCat.of N) (ρ : O → V)
    (hf : ∀ i, MapsTo f (L i) (A (ρ i))) (γ : C(ChordInterval, M)) :
    PolygonClass.map L A f ρ hf (outputReversalClass L γ) =
      outputReversalClass A (f.hom.comp γ) := by
  rw [outputReversalClass, outputReversalClass, PolygonClass.map_ofChains, map_zero]
  congr 1
  simp only [outputReversalChain, map_add]
  have h (g : C(StdSimplex ℝ (Fin 3), M)) :
      (SSet.chainComplexMap (TopCat.toSSet.map f) Zₘ).f 2 (simplexChain g) =
        simplexChain (f.hom.comp g) := chainComplexMap_squareSimplexChain f g
  rw [h, h]
  rfl

/-- A forward chord charge includes its starting point in the first
label and its terminal point with opposite sign in the second label. -/
def labelledChordEndChain (L : O → Set M) (a b : O) (γ : C(ChordInterval, M))
    (h₀ : γ 0 ∈ L a) (h₁ : γ 1 ∈ L b) :
    (polygonComplex (TopCat.of M) L).X 1 :=
  let labels := labelledInclusion (TopCat.of M) L
  inrX labels 1 (simplexChain (γ.comp orientedEdge)) +
    inlX labels 0 1 rfl
      (PolygonClass.side (X := TopCat.of M) L a 0
        (simplexChain (ContinuousMap.const _ (⟨γ 0, h₀⟩ : L a))) -
      PolygonClass.side (X := TopCat.of M) L b 0
        (simplexChain (ContinuousMap.const _ (⟨γ 1, h₁⟩ : L b))))

/-- A reversed output charge and a forward charge have opposite
labelled endpoint contributions, even when the two labels differ. -/
theorem labelledChordEndChain_reverse_add (L : O → Set M) (a b : O)
    (γ : C(ChordInterval, M)) (h₀ : γ 0 ∈ L a) (h₁ : γ 1 ∈ L b) :
    labelledChordEndChain L b a (reverseChord γ) (by simpa using h₁) (by simpa using h₀) +
      labelledChordEndChain L a b γ h₀ h₁ =
        PolygonClass.boundary (X := TopCat.of M) L (outputReversalClass L γ) := by
  rw [outputReversalClass_boundary]
  simp only [labelledChordEndChain, map_sub, map_add]
  have hstart : (⟨reverseChord γ 0, by simpa using h₁⟩ : L b) = ⟨γ 1, h₁⟩ :=
    Subtype.ext (reverseChord_start γ)
  have hfinish : (⟨reverseChord γ 1, by simpa using h₀⟩ : L a) = ⟨γ 0, h₀⟩ :=
    Subtype.ext (reverseChord_finish γ)
  rw [hstart, hfinish]
  abel

end JainFirst.Floer
