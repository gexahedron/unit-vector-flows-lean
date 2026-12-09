module

public import JainFirst.Floer.GeometricCounts
public import JainFirst.Floer.UnperturbedChords
public import JainFirst.Floer.CompletedMirrorComparison
import all JainFirst.Floer.GeometricCounts
import all JainFirst.FloerCountData
import all JainFirst.CurvedAInfinity

/-!
# From a nonzero count cohomology group to intersection

When the Hamiltonian is zero the chord generators are the original
intersections, and an empty set of generators gives zero cohomology.
This applies to any choices of the higher polygon counts satisfying
the class-refined boundary and parity identities.
-/

public noncomputable section

open CategoryTheory TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.FloerGeometry

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)
  [∀ X Y, Fintype (D.Generators X Y)]
  [∀ n (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))), Finite (D.Rigid X x z)]
  {k : Type} [Field k] [CharP k 2]
  {χ : CohomologyTwo (ModuleCat.of ℤ (Additive kˣ)) (TopCat.of M)}
  (lift : ∀ j, BackgroundBrane
    (TopPair.ofSubset (X := TopCat.of M) (L j)) (ModuleCat.of ℤ (Additive kˣ)) χ)
  (hdegree : D.CountParity) (hboundary : D.CountBoundary)

local notation "C" => D.weightedCategory lift hdegree hboundary

/-- Existence of cohomological units in the curvature-zero count category of §3.
Smith §2.4 and Seidel, *Fukaya Categories and Picard–Lefschetz Theory*, §8. -/
def HasCohomologicalUnits : Prop := Nonempty ((C).curvatureZero.CohomologicalUnits)

/-- The even cohomology category of the weighted geometric counts, with a choice of units. -/
abbrev cohomologyCategory (units : (C).curvatureZero.CohomologicalUnits) :=
  (C).curvatureZero.CohomologyCategory units

/-- Nonzero Floer cohomology of the geometric count complex implies there is a chord. -/
theorem nonempty_chords_of_nontrivial (X Y : (C).CurvatureZeroObject)
    (h : Nontrivial (D.floerCohomology lift hdegree hboundary X Y)) :
    Nonempty (D.Generators X.val Y.val) := by
  by_contra hn
  let : IsEmpty (D.Generators X.val Y.val) := ⟨fun x ↦ hn ⟨x⟩⟩
  let hFree : Subsingleton (D.Generators X.val Y.val →₀ k) := inferInstance
  have hCycles : Subsingleton ((C).curvatureZero.Cycles X Y) := by
    refine ⟨fun a b ↦ Subtype.ext ?_⟩
    exact @Subsingleton.elim (D.Generators X.val Y.val →₀ k) hFree a.val b.val
  let := hCycles
  exact (not_subsingleton_iff_nontrivial.mpr h)
    (((C).curvatureZero.cohomologyClass_surjective X Y).subsingleton)

/-- The intersection deduction in Theorem 3.1 for a presentation with zero Hamiltonian.
In the disjointness argument one chooses such a presentation for the mixed pair. -/
theorem intersection_of_nontrivial (X Y : (C).CurvatureZeroObject)
    (hzero : ∀ t x, (D.pairData X.val Y.val).hamiltonian (t, x) = 0)
    (h : Nontrivial (D.floerCohomology lift hdegree hboundary X Y)) :
    (L X.val ∩ L Y.val).Nonempty :=
  (nonempty_chord_iff_of_zero_hamiltonian hzero).mp
    (D.nonempty_chords_of_nontrivial lift hdegree hboundary X Y h)

/-- The intersection part of Theorem 3.1 for the chosen count model. The
completed comparison is an open geometric input, and the mixed Hamiltonian
is chosen to vanish in the case of disjoint boundary conditions. -/
theorem intersection_of_completedMirror {ι : Type} [Fintype ι] (q : ι → k)
    (hMirror : HasCompletedMirrorComparison (C).curvatureZero q)
    (X Y : (C).CurvatureZeroObject)
    (hzero : ¬ (L X.val ∩ L Y.val).Nonempty →
      ∀ t x, (D.pairData X.val Y.val).hamiltonian (t, x) = 0)
    (hX : Nontrivial (D.floerCohomology lift hdegree hboundary X X))
    (hY : Nontrivial (D.floerCohomology lift hdegree hboundary Y Y)) :
    (L X.val ∩ L Y.val).Nonempty := by
  by_contra hd
  exact hd (D.intersection_of_nontrivial lift hdegree hboundary X Y (hzero hd)
    (mixedCohomology_of_completedMirror (C).curvatureZero q hMirror X Y hX hY))

end JainFirst.Floer.FloerGeometry
