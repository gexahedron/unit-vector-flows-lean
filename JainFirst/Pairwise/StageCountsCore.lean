module

public import JainFirst.Pairwise.EdgeStageCore
public import JainFirst.Pairwise.VertexCounts
public import JainFirst.Floer.SphereProduct
public import JainFirst.Floer.IsolatedStripCore
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The existing weighted count on actual chords and isolated strip orbits. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators Classical
namespace JainFirst.Pairwise
open Floer Floer.SplitProduct

abbrev K := RatFunc (ZMod 2)

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)

/-- At each stage the cochain module is the function space on the actual chord set.
The exponent vector records the capped weight as a monomial in the edge circulation. -/
structure StageCounts (s : Finset E) where
  datum : StripData (sphereProductForm (Dart E))
  chords : Fintype (HamiltonianChord datum G.vertexConstraint (edgeStage s))
  rigid : ∀ x y : HamiltonianChord datum G.vertexConstraint (edgeStage s), Fintype (IsolatedStrip x y)
  exponent : ∀ {x y : HamiltonianChord datum G.vertexConstraint (edgeStage s)},
    IsolatedStrip x y → E → ℤ

namespace StageCounts

variable {G} {s : Finset E} (C : StageCounts G s)
abbrev Gen := HamiltonianChord C.datum G.vertexConstraint (edgeStage s)

attribute [instance] StageCounts.chords StageCounts.rigid

def matrix (f : E → Kˣ) : Matrix C.Gen C.Gen K := fun y x ↦
  ∑ u : IsolatedStrip x y, (stripWeight f (C.exponent u) : K)

def differential (f : E → Kˣ) : (C.Gen → K) →ₗ[K] (C.Gen → K) :=
  (C.matrix f).mulVecLin

end StageCounts

end JainFirst.Pairwise
