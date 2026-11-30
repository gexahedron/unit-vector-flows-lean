module

public import JainFirst.PaperFaithful.Pearl.SelfChordCapBookkeeping
public import JainFirst.NativeInterface.V2.Milestones
import all JainFirst.PaperFaithful.Pearl.SelfChordCapBookkeeping
import all JainFirst.PaperFaithful.Pearl.SelfChordReferenceCaps
import all JainFirst.Floer.StripClass
import all JainFirst.NativeInterface.V2.Milestones

/-! The cap calculation applies to the literal global unary class
used by native counts, with the native positive end as input. -/

public noncomputable section

open AlgebraicTopology CategoryTheory Convexity Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : Geometry (form := form) L) (a : O)

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Ambient" => TopCat.of M

/-- Independently choose an actual continuous cap of each original
self-chord once, so it can be used in every occurrence of that chord. -/
def nativeSelfChordReferenceCap [SimplyConnectedSpace M] [PathConnectedSpace (L a)]
    (g : D.Generators a a) :
    SelfChordReferenceCap (L a) g.val g.property.1 g.property.2.1 :=
  Classical.choice inferInstance

private theorem nativeLowerTriangle_eq : Floer.lowerTriangle = squareLowerTriangle := by
  apply ContinuousMap.ext
  intro t
  rfl

private theorem nativeUpperTriangle_eq : Floer.upperTriangle = squareUpperTriangle := by
  apply ContinuousMap.ext
  intro t
  rfl

private theorem nativeSimplexChain_eq {N : Type} [TopologicalSpace N] {n : ℕ}
    (f : C(StdSimplex ℝ (Fin (n+1)),N)) :
    Floer.simplexChain f = squareSimplexChain (X := TopCat.of N) f := rfl

/-- Identical square and labelled side chains on the actual native data. -/
theorem stripClassWithLabels_self_eq_selfBraneSquareClass {input output : D.Generators a a}
    (u : Strip input output) :
    stripClassWithLabels D a a u = selfBraneSquareClass L a u.map u.atLower u.atUpper := by
  unfold stripClassWithLabels selfBraneSquareClass selfSquareChain selfPathChain
  simp only [nativeSimplexChain_eq,nativeLowerTriangle_eq,nativeUpperTriangle_eq,map_sub]; rfl

/-- Exact signed open end data of the physical self-strip. The input
occurs on the positive longitudinal end. -/
theorem stripClassWithLabels_self_boundary {input output : D.Generators a a}
    (u : Strip input output) :
    PolygonClass.boundary (X := Ambient) L (stripClassWithLabels D a a u) =
      selfChordEndChain L a input.val input.property.1 input.property.2.1 -
      selfChordEndChain L a output.val output.property.1 output.property.2.1 := by
  rw [stripClassWithLabels_self_eq_selfBraneSquareClass]
  exact selfBraneSquareClass_boundary L a u.map u.atLower u.atUpper u.atOutput u.atInput
    output.property.1 output.property.2.1 input.property.1 input.property.2.1

/-- The closed class after adding the output cap and removing the input
cap is an ordinary relative class of the intended self pair. -/
theorem exists_stripClassWithLabels_self_cappedRelativeClass
    {input output : D.Generators a a} (u : Strip input output)
    (rOut : SelfChordReferenceCap (L a) output.val output.property.1 output.property.2.1)
    (rIn : SelfChordReferenceCap (L a) input.val input.property.1 input.property.2.1) :
    ∃ B : ↥((TopPair.ofSubset (X := Ambient) (L a)).singularHomology Zₘ 2),
      PolygonClass.disc (X := Ambient) L a B = closeSelfChordClass L a rOut rIn (stripClassWithLabels D a a u) := by
  rw [stripClassWithLabels_self_eq_selfBraneSquareClass]
  exact exists_selfBraneSquare_cappedRelativeClass L a u.map u.atLower u.atUpper rOut rIn
    u.atOutput u.atInput

/-- At exactly the fixed native datum, the literal open weight equals
the ordinary relative character of the capped surface in the chord gauge. -/
theorem exists_stripClassWithLabels_self_weight_of_caps
    {K : Type} [Field K] {χ : CohomologyTwo (ModuleCat.of ℤ (Additive Kˣ)) Ambient}
    (β : ∀ b, BackgroundBrane (TopPair.ofSubset (X := Ambient) (L b)) (ModuleCat.of ℤ (Additive Kˣ)) χ)
    {input output : D.Generators a a} (u : Strip input output)
    (rOut : SelfChordReferenceCap (L a) output.val output.property.1 output.property.2.1)
    (rIn : SelfChordReferenceCap (L a) input.val input.property.1 input.property.2.1) :
    ∃ B : ↥((TopPair.ofSubset (X := Ambient) (L a)).singularHomology Zₘ 2),
      PolygonClass.disc (X := Ambient) L a B = closeSelfChordClass L a rOut rIn (stripClassWithLabels D a a u) ∧
      (Additive.toMul (PolygonClass.evaluate (X := Ambient) L β (stripClassWithLabels D a a u)) : Kˣ) =
        (Additive.toMul ((β a).evaluate B) : Kˣ) *
          (Additive.toMul (PolygonClass.evaluate (X := Ambient) L β (rIn.polygonClass L a)) : Kˣ) *
          (Additive.toMul (PolygonClass.evaluate (X := Ambient) L β (rOut.polygonClass L a)) : Kˣ)⁻¹ := by
  obtain ⟨B,hB⟩ := exists_stripClassWithLabels_self_cappedRelativeClass D a u rOut rIn
  refine ⟨B,hB,?_⟩
  have h := selfChord_openWeight_eq L a rOut rIn
    (PolygonClass.evaluate (X := Ambient) L β).toAddMonoidHom (stripClassWithLabels D a a u)
  change (Additive.toMul _ : Kˣ) = (Additive.toMul (PolygonClass.evaluate (X := Ambient) L β
    (closeSelfChordClass L a rOut rIn (stripClassWithLabels D a a u))) : Kˣ) * _ * _ at h
  rw [← hB,PolygonClass.evaluate_disc] at h
  exact h

end JainFirst.NativeInterface.V2
