module

public import JainFirst.Pairwise.NativeGraphStrips
public import JainFirst.Pairwise.StageCountsCore
public import JainFirst.Floer.StripQuotientClass

/-! The common graph coefficient system evaluates actual translation orbits and
isolated strips. The existing stage count receives its exponent from this evaluation. -/

@[expose] public noncomputable section

open CategoryTheory Classical TauCeti
open scoped Manifold BigOperators

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.SplitProduct

variable {V E : Type} [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {s : Finset E} {D : StripData (sphereProductForm (Dart E))}
    {input output : HamiltonianChord D G.vertexConstraint (edgeStage s)}

/-- The actual graph exponent is invariant under longitudinal translation. -/
theorem stageStripExponent_translation (u v : Strip D input output)
    (a : ℝ) (ha : ∀ (r : ℝ) (t : ChordInterval),
      u.map (stripParameter r, t) = v.map (stripParameter (r+a), t)) :
    stageStripExponent G φ u = stageStripExponent G φ v := by
  unfold stageStripExponent
  rw [u.polygonClass_eq_of_translation v a ha]

/-- The same integer exponent, evaluated on an actual unparametrized graph strip. -/
def stageModuliExponent (q : StripModuli input output) : E → ℤ :=
  stageExponent G φ s q.polygonClass

/-- The exponent on a quotient point is the native evaluation of its representative. -/
@[simp] theorem stageModuliExponent_mk
    (u : {u : Strip D input output // u.Nonstationary}) :
    stageModuliExponent G φ (Quotient.mk (stripTranslation input output) u) =
      stageStripExponent G φ u.val := rfl

/-- Representative evaluation uniquely determines the exponent on every strip orbit. -/
theorem stageModuliExponent_unique (F : StripModuli input output → E → ℤ)
    (hF : ∀ u : {u : Strip D input output // u.Nonstationary},
      F (Quotient.mk (stripTranslation input output) u) = stageStripExponent G φ u.val) :
    F = stageModuliExponent G φ := by
  funext q
  induction q using Quotient.inductionOn with
  | h u => exact hF u

/-- Evaluate the actual common graph character on an isolated native strip orbit. -/
def stageIsolatedExponent (q : IsolatedStrip input output) : E → ℤ :=
  stageModuliExponent G φ q.val

/-- The isolated representative retains its actual integral exponent. -/
@[simp] theorem stageIsolatedExponent_mk
    (u : {u : Strip D input output // u.Nonstationary})
    (hu : IsOpen ({Quotient.mk (stripTranslation input output) u} : Set (StripModuli input output))) :
    stageIsolatedExponent G φ ⟨Quotient.mk (stripTranslation input output) u, hu⟩ =
      stageStripExponent G φ u.val := rfl

variable {F : Type} [Field F]

/-- Character weight on the actual translation quotient, chosen after the exponent. -/
def stageModuliWeight (f : E → Fˣ) (q : StripModuli input output) : Fˣ :=
  stripWeight f (stageModuliExponent G φ q)

@[simp] theorem stageModuliWeight_mk (f : E → Fˣ)
    (u : {u : Strip D input output // u.Nonstationary}) :
    stageModuliWeight G φ f (Quotient.mk (stripTranslation input output) u) =
      stageStripWeight G φ f u.val := rfl

/-- Given actual Floer data and the two required finite carriers, construct the stage
count with its geometric exponent. No exponent assignment or comparison is an input. -/
def canonicalStageCounts (s : Finset E) (D : StripData (sphereProductForm (Dart E)))
    (chords : Fintype (HamiltonianChord D G.vertexConstraint (edgeStage s)))
    (rigid : ∀ x y : HamiltonianChord D G.vertexConstraint (edgeStage s),
      Fintype (IsolatedStrip x y)) : StageCounts G s where
  datum := D
  chords := chords
  rigid := rigid
  exponent := stageIsolatedExponent G φ

@[simp] theorem canonicalStageCounts_exponent
    (chords : Fintype (HamiltonianChord D G.vertexConstraint (edgeStage s)))
    (rigid : ∀ x y : HamiltonianChord D G.vertexConstraint (edgeStage s),
      Fintype (IsolatedStrip x y)) (u : IsolatedStrip input output) :
    (canonicalStageCounts G φ s D chords rigid).exponent u =
      stageExponent G φ s u.val.polygonClass := rfl

/-- A representative of an isolated orbit receives its actual geometric exponent in
 the constructed stage count. -/
@[simp] theorem canonicalStageCounts_exponent_mk
    (chords : Fintype (HamiltonianChord D G.vertexConstraint (edgeStage s)))
    (rigid : ∀ x y : HamiltonianChord D G.vertexConstraint (edgeStage s),
      Fintype (IsolatedStrip x y))
    (u : {u : Strip D input output // u.Nonstationary})
    (hu : IsOpen ({Quotient.mk (stripTranslation input output) u} : Set (StripModuli input output))) :
    (canonicalStageCounts G φ s D chords rigid).exponent
        ⟨Quotient.mk (stripTranslation input output) u, hu⟩ =
      stageStripExponent G φ u.val := rfl

/-- The literal count matrix is a finite sum of evaluations of actual strip classes. -/
theorem canonicalStageCounts_matrix
    (chords : Fintype (HamiltonianChord D G.vertexConstraint (edgeStage s)))
    (rigid : ∀ x y : HamiltonianChord D G.vertexConstraint (edgeStage s),
      Fintype (IsolatedStrip x y)) (f : E → Kˣ) :
    let C := canonicalStageCounts G φ s D chords rigid
    C.matrix f output input =
      @Finset.sum (IsolatedStrip input output) K _
        (@Finset.univ _ (rigid input output))
        (fun u ↦ (stripWeight f (stageExponent G φ s u.val.polygonClass) : K)) := rfl

end JainFirst.Pairwise.GraphCoefficients
