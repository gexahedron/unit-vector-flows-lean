module

public import JainFirst.Pairwise.MixedStageDiscClassDifference
public import JainFirst.Pairwise.ClosedCharacterRelabel
public import JainFirst.Pairwise.SignedSquareEndpointGauge
import all JainFirst.Floer.Cards.PolygonMapCore
import all JainFirst.Floer.StripClassCore
import all JainFirst.Pairwise.StripNativeLabelledClass

/-!
# The original closed class of a strip and a matched chain

The complete chord paths, including their labelled endpoint chains, telescope
along a finite matched chain.  The source minus that chain is therefore a
closed class in the original two-label complex.  Relabelling preserves that
closed class and gives the actual closed determinant-Maslov carrier for the
same vertex and stage.  No class-conservation, index or regularity premise is
used.  Stationary members of the chain are allowed.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory HomologicalComplex Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- Every actual labelled polygon pushforward preserves closedness.  This
uses the naturality of the differential on the original cone opcycles. -/
theorem PolygonClass.map_boundary_zero
    {ι κ : Type} {X Y : TopCat.{0}} (L : ι → Set X) (K : κ → Set Y)
    (f : X ⟶ Y) (label : ι → κ) (hf : ∀ i, MapsTo f (L i) (K (label i)))
    (a : PolygonClass X L) (ha : PolygonClass.boundary L a = 0) :
    PolygonClass.boundary K (PolygonClass.map L K f label hf a) = 0 := by
  let F := PolygonClass.mapComplex L K f label hf
  have h : opcyclesMap F 2 ≫ (polygonComplex Y K).fromOpcycles 2 1 =
      (polygonComplex X L).fromOpcycles 2 1 ≫ F.f 1 := by
    rw [← cancel_epi ((polygonComplex X L).pOpcycles 2),
      ← Category.assoc, p_opcyclesMap, Category.assoc, p_fromOpcycles,
      ← Category.assoc, p_fromOpcycles]
    exact F.comm 2 1
  have hs := ConcreteCategory.congr_hom h a
  change PolygonClass.boundary K (PolygonClass.map L K f label hf a) =
    F.f 1 (PolygonClass.boundary L a) at hs
  rw [ha, map_zero] at hs
  exact hs

namespace Pairwise.NativeSelectedStageChain

/-- Endpoint values telescope in their original order, output first. -/
theorem sum_endpoint_differences {A : Type} [AddCommGroup A] {N : ℕ}
    (a b : Fin (N + 1) → A)
    (hMatch : ∀ i : Fin N, a i.castSucc = b i.succ) :
    (∑ i, (a i - b i)) = a (Fin.last N) - b 0 := by
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc a, Fin.sum_univ_succ b]
  simp_rw [hMatch]
  abel

section Native

open Floer

variable {E₀ H M : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E₀ H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}

/-- Retain the entire original chord and the two distinct physical labels. -/
def chordEndChain (c : HamiltonianChord D L₀ L₁) :
    (polygonComplex (TopCat.of M) (stripLabels L₀ L₁)).X 1 :=
  signedChordEndChain (stripLabels L₀ L₁) false true
    c.val c.property.1 c.property.2.1

/-- The boundary of an actual native strip is its full input chain minus
its full output chain, with the original orientation. -/
theorem strip_boundary {input output : HamiltonianChord D L₀ L₁}
    (u : Strip D input output) :
    PolygonClass.boundary (X := TopCat.of M) (stripLabels L₀ L₁) u.polygonClass =
      chordEndChain input - chordEndChain output := by
  rw [u.polygonClass_eq_signedSquareClass, signedSquareClass_boundary_eq_endChain_sub]
  have hi : signedSquareEnd u.map 1 = input.val := ContinuousMap.ext u.atInput
  have ho : signedSquareEnd u.map 0 = output.val := ContinuousMap.ext u.atOutput
  simp only [hi, ho, chordEndChain]

/-- Every matched finite chain has exactly its two exterior chord chains
as boundary.  Nothing is asserted about the class in the interior. -/
theorem chain_boundary {N : ℕ}
    (input output : Fin (N + 1) → HamiltonianChord D L₀ L₁)
    (u : ∀ i, Strip D (input i) (output i))
    (hMatch : ∀ i : Fin N, input i.castSucc = output i.succ) :
    PolygonClass.boundary (X := TopCat.of M) (stripLabels L₀ L₁)
        (∑ i, (u i).polygonClass) =
      chordEndChain (input (Fin.last N)) - chordEndChain (output 0) := by
  rw [map_sum]
  calc
    _ = ∑ i, (chordEndChain (input i) - chordEndChain (output i)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact strip_boundary (u i)
    _ = _ := sum_endpoint_differences _ _ (fun i ↦ congrArg chordEndChain (hMatch i))

/-- The actual source-minus-chain class is closed solely from matching
the exterior and adjacent full chords. -/
theorem difference_boundary_zero
    {input output : HamiltonianChord D L₀ L₁} (source : Strip D input output) {N : ℕ}
    (inputs outputs : Fin (N + 1) → HamiltonianChord D L₀ L₁)
    (u : ∀ i, Strip D (inputs i) (outputs i))
    (hOut : output = outputs 0)
    (hMatch : ∀ i : Fin N, inputs i.castSucc = outputs i.succ)
    (hIn : inputs (Fin.last N) = input) :
    PolygonClass.boundary (X := TopCat.of M) (stripLabels L₀ L₁)
      (source.polygonClass - ∑ i, (u i).polygonClass) = 0 := by
  rw [map_sub, strip_boundary, chain_boundary inputs outputs u hMatch,
    hIn, ← hOut, sub_self]

/-- The same original closed difference in the two physical labels. -/
def closedDifference
    {input output : HamiltonianChord D L₀ L₁} (source : Strip D input output) {N : ℕ}
    (inputs outputs : Fin (N + 1) → HamiltonianChord D L₀ L₁)
    (u : ∀ i, Strip D (inputs i) (outputs i))
    (hOut : output = outputs 0)
    (hMatch : ∀ i : Fin N, inputs i.castSucc = outputs i.succ)
    (hIn : inputs (Fin.last N) = input) :
    (PolygonClass.boundary (X := TopCat.of M) (stripLabels L₀ L₁)).ker :=
  ⟨source.polygonClass - ∑ i, (u i).polygonClass,
    difference_boundary_zero source inputs outputs u hOut hMatch hIn⟩

/-- Reindexing the physical sides as `Fin 2` preserves closedness for
every original native class, before any choice of cap representatives. -/
theorem nativeClassUnrelabel_boundary_zero
    (a : PolygonClass (TopCat.of M) (stripLabels L₀ L₁))
    (ha : PolygonClass.boundary (X := TopCat.of M) (stripLabels L₀ L₁) a = 0) :
    PolygonClass.boundary (X := TopCat.of M) (nativeTwoLabels L₀ L₁)
      (nativeClassUnrelabel L₀ L₁ a) = 0 :=
  PolygonClass.map_boundary_zero _ _ _ _ _ a ha

end Native

open Floer Floer.V4

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

omit [Fintype V] [DecidableEq E] in
/-- Embedding the two original physical labels into the family of stages
does not change closedness or the original ambient class. -/
theorem stagePairClass_boundary_zero (stage : Finset E)
    (a : PolygonClass (TopCat.of (Dart E → UnitSphere))
      (stripLabels G.vertexConstraint (edgeStage stage)))
    (ha : PolygonClass.boundary (X := TopCat.of (Dart E → UnitSphere))
      (stripLabels G.vertexConstraint (edgeStage stage)) a = 0) :
    PolygonClass.boundary (X := TopCat.of (Dart E → UnitSphere))
      (mixedStageLabels G) (mixedStagePairClassMap G stage a) = 0 :=
  PolygonClass.map_boundary_zero _ _ _ _ _ a ha

/-- The genuine closed determinant-Maslov carrier of the same original
source-minus-chain class.  The lower label is `none` and the upper label
is the original stage; no stage or boundary is exchanged. -/
def stageClosedDifference
    {A : StripData (sphereProductForm (Dart E))} {stage : Finset E}
    {input output : mixedStageChord G A stage} (source : Strip A input output) {N : ℕ}
    (inputs outputs : Fin (N + 1) → mixedStageChord G A stage)
    (u : ∀ i, Strip A (inputs i) (outputs i))
    (hOut : output = outputs 0)
    (hMatch : ∀ i : Fin N, inputs i.castSucc = outputs i.succ)
    (hIn : inputs (Fin.last N) = input) :
    (PolygonClass.boundary (X := TopCat.of (Dart E → UnitSphere)) (mixedStageLabels G)).ker :=
  ⟨mixedStagePairClassMap G stage (source.polygonClass - ∑ i, (u i).polygonClass),
    stagePairClass_boundary_zero G stage _
      (difference_boundary_zero source inputs outputs u hOut hMatch hIn)⟩

end Pairwise.NativeSelectedStageChain
end JainFirst
