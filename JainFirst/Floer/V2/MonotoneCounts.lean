module

public import JainFirst.Floer.GeometricCounts
public import JainFirst.Floer.GeometricIntersection
import all JainFirst.Floer.GeometricCounts
import all JainFirst.FloerCountData
import all JainFirst.CurvedAInfinity

/-!+# Positive-arity weighted counts

In the monotone category the nullary operation is omitted. The positive-arity operations
are the weighted counts of the chosen geometry. Their boundary identity is required only
after specialization of the weights; no classwise curved identity is assumed.

This file supplies the algebraic part of that construction. `WeightedBoundary` is an open
property of the actual counts, not a theorem asserting an identity for arbitrary tables.
-/

@[expose] public noncomputable section

open CategoryTheory Function Set TauCeti
open scoped BigOperators ContDiff Manifold

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V2

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)
  [∀ n (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))), Finite (D.Rigid X x z)]

/-- The class-refined positive-arity counts. Arity zero is absent by definition. -/
def positiveClassCounts :
    FloerCountData (AddMonoidAlgebra (ZMod 2) (PolygonClass (TopCat.of M) L)) O
      D.Generators where
  coeff n X x z := if n = 0 then 0 else D.counts.coeff n X x z

variable {k : Type} [Field k] [CharP k 2]
  (w : ↥(PolygonClass (TopCat.of M) L) →+ Additive kˣ)

/-- Specialize the actual positive-arity moduli counts using one common evaluation. -/
def monotoneCounts : FloerCountData k O D.Generators :=
  (positiveClassCounts D).map (FloerCountData.weightSpecialization w)

/-- The coefficient of every omitted nullary operation is zero. -/
@[simp] theorem monotoneCounts_zero (X : Fin 1 → O)
    (x : ∀ i : Fin 0, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last 0))) :
    (monotoneCounts D w).coeff 0 X x z = 0 := by
  simp [monotoneCounts, FloerCountData.map, positiveClassCounts]

/-- The positive-arity coefficients remain exactly the weighted geometric counts. -/
theorem monotoneCounts_succ (n : ℕ) (X : Fin (n + 1 + 1) → O)
    (x : ∀ i : Fin (n + 1), D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last (n + 1)))) :
    (monotoneCounts D w).coeff (n + 1) X x z =
      FloerCountData.weightSpecialization
        w
        (D.counts.coeff (n + 1) X x z) := by
  simp [monotoneCounts, FloerCountData.map, positiveClassCounts]

/-- The index constraint survives omission of arity zero and specialization of weights. -/
theorem monotoneCounts_parity (h : D.CountParity) :
    (monotoneCounts D w).RespectsParity D.degree := by
  apply FloerCountData.respectsParity_map
  intro n X x z hz
  by_cases hn : n = 0
  · exact (hz (by simp [positiveClassCounts, hn])).elim
  · exact h n X x z (by simpa [positiveClassCounts, hn] using hz)

variable [∀ X Y, Fintype (D.Generators X Y)]

/-- The uncurved count identity after weighting. Its geometric proof must include all
disc-bubble ends and cancel them using the equal endpoint potentials. -/
def WeightedBoundary : Prop := (monotoneCounts D w).BoundaryIdentity

/-- Weighted monotone counts with their boundary identity form an uncurved category.
No strict cochain unit or unweighted curved boundary relation is used. -/
def monotoneCategory (hdegree : D.CountParity) (hboundary : WeightedBoundary D w) :
    AInfinityCategory (FloerCountData.cochainQuiver (R := k) D.degree) where
  toCurvedAInfinityCategory := (monotoneCounts D w).toCurvedAInfinityCategory D.degree
    (monotoneCounts_parity D w hdegree) hboundary
  curvature_zero X := by
    classical
    change (monotoneCounts D w).operations D.degree 0 ![X] (fun i ↦ i.elim0) = 0
    rw [FloerCountData.operations_apply]
    have hz (x : ∀ i : Fin 0, D.Generators ((![X]) i.castSucc) ((![X]) i.succ)) :
        (monotoneCounts D w).generatorValue ![X] x = 0 := by
      ext z
      rw [FloerCountData.generatorValue_apply]
      exact monotoneCounts_zero D w ![X] x z
    simp only [hz, smul_zero, Finset.sum_const_zero]

/-- Cohomological units are sufficient; no identity is required on individual chords. -/
def CohomologicalUnitality (hdegree : D.CountParity) (hboundary : WeightedBoundary D w) :
    Prop := Nonempty ((monotoneCategory D w hdegree hboundary).CohomologicalUnits)

/-- Empty geometric generators force zero cohomology for the monotone count category. -/
theorem nonempty_chords_of_nontrivial (hdegree : D.CountParity)
    (hboundary : WeightedBoundary D w) (X Y : O)
    (h : Nontrivial ((monotoneCategory D w hdegree hboundary).HomCohomology X Y)) :
    Nonempty (D.Generators X Y) := by
  by_contra hn
  let : IsEmpty (D.Generators X Y) := ⟨fun x ↦ hn ⟨x⟩⟩
  let C := monotoneCategory D w hdegree hboundary
  let hFree : Subsingleton (D.Generators X Y →₀ k) := inferInstance
  have hCycles : Subsingleton (C.Cycles X Y) :=
    ⟨fun a b ↦ Subtype.ext
      (@Subsingleton.elim (D.Generators X Y →₀ k) hFree a.val b.val)⟩
  let := hCycles
  exact (not_subsingleton_iff_nontrivial.mpr h)
    ((C.cohomologyClass_surjective X Y).subsingleton)

/-- Nonzero cohomology detects intersection in a zero-Hamiltonian presentation. -/
theorem intersection_of_nontrivial (hdegree : D.CountParity)
    (hboundary : WeightedBoundary D w) (X Y : O)
    (hzero : ∀ t x, (D.pairData X Y).hamiltonian (t, x) = 0)
    (h : Nontrivial ((monotoneCategory D w hdegree hboundary).HomCohomology X Y)) :
    (L X ∩ L Y).Nonempty :=
  (nonempty_chord_iff_of_zero_hamiltonian hzero).mp
    (nonempty_chords_of_nontrivial D w hdegree hboundary X Y h)

end JainFirst.Floer.V2
