module

public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveFaceMultiplicityCore

/-! The weighted contribution of a single integral class of positive native
faces. This reindexes only that finite summand by its genuine ordered isolated
strip orbits. No stationary-disc count or boundary parity is used. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

open Floer NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- Evaluation of one labelled integral class by the supplied common character,
using the same unit-to-coefficient map as Floer weight specialization. -/
def nativeClassCoefficient {C R : Type} [AddMonoid C] [CommRing R]
    (w : C →+ Additive Rˣ) (c : C) : R :=
  (w c).toMul.val

theorem nativeClassCoefficient_add {C R : Type} [AddMonoid C] [CommRing R]
    (w : C →+ Additive Rˣ) (c₁ c₂ : C) :
    nativeClassCoefficient w (c₁ + c₂) =
      nativeClassCoefficient w c₁ * nativeClassCoefficient w c₂ := by
  exact map_mul ((Units.coeHom R).comp w.toMultiplicativeLeft)
    (Multiplicative.ofAdd c₁) (Multiplicative.ofAdd c₂)

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {μ : ∀ a, DiscClass (L a) → ℤ} {a b : O} {input output : D.Generators a b}
  {B : NativeInterface.RelativeClass L} {R : Type} [CommRing R]

local notation "Triples" => UnaryIsolatedOrbitTriples D a b input output
local notation "Pos" => PositiveFacesOfClass D J μ ![a,b] (unaryInputs D a b input) output B
local notation "ClassTriples" => {t : Triples // unaryIsolatedOrbitTripleClass t = B}

/-- One finite positive-face contribution in the fixed signed integral class,
before adding any stationary-disc terms. -/
def positiveNativeWeightedClassContribution [Finite Pos]
    (w : NativeInterface.RelativeClass L →+ Additive Rˣ) : R :=
  letI : Fintype Pos := Fintype.ofFinite Pos
  ∑ f : Pos, nativeClassCoefficient w
    (Floer.V2.stableEndClass D J μ ![a,b] (unaryInputs D a b input) output f.val.val)

/-- The same class contribution enumerating the actual input→middle→output
strip pairs, with no weight or representative assigned to the middle chord. -/
def orderedNativeWeightedClassContribution [Finite Pos]
    (w : NativeInterface.RelativeClass L →+ Additive Rˣ) (e : ClassTriples ≃ Pos) : R :=
  letI : Fintype Pos := Fintype.ofFinite Pos
  letI : Fintype ClassTriples := Fintype.ofEquiv Pos e.symm
  ∑ t : ClassTriples,
    nativeClassCoefficient w (nativeUnaryStripOrbitClass (D := D) (a := a) (b := b) t.val.2.2.val) *
    nativeClassCoefficient w (nativeUnaryStripOrbitClass (D := D) (a := a) (b := b) t.val.2.1.val)

/-- Reindex the native finite positive contribution on the literal original
orbit pairs; the two weights multiply because the *full* signed classes
add. Uses the fixed class on both sides, so no coalescing of distinct classes
or choice of a strip representative enters either sum. -/
theorem positiveNativeWeightedClassContribution_eq_ordered [Finite Pos]
    (w : NativeInterface.RelativeClass L →+ Additive Rˣ) (e : ClassTriples ≃ Pos) :
    positiveNativeWeightedClassContribution (D := D) (J := J) (μ := μ) (a := a) (b := b)
      (input := input) (output := output) (B := B) w = orderedNativeWeightedClassContribution w e := by
  let : Fintype Pos := Fintype.ofFinite Pos
  let : Fintype ClassTriples := Fintype.ofEquiv Pos e.symm
  let value (f : Pos) : R := nativeClassCoefficient w
    (Floer.V2.stableEndClass D J μ ![a,b] (unaryInputs D a b input) output f.val.val)
  change (∑ f : Pos, value f) = _
  calc
    _ = ∑ t : ClassTriples, value (e t) := (e.sum_comp value).symm
    _ = _ := by
      unfold orderedNativeWeightedClassContribution
      refine Finset.sum_congr rfl (fun t _ ↦ ?_)
      calc
        value (e t) = nativeClassCoefficient w B :=
          congrArg (nativeClassCoefficient w) (e t).val.property
        _ = nativeClassCoefficient w (unaryIsolatedOrbitTripleClass t.val) :=
          congrArg (nativeClassCoefficient w) t.property.symm
        _ = _ := nativeClassCoefficient_add w _ _

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.positiveNativeWeightedClassContribution_eq_ordered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.positiveNativeWeightedClassContribution_eq_ordered
