module

public import JainFirst.Floer.V2.Perturbations
public import JainFirst.Floer.GeometricIntersection
import all JainFirst.Floer.GeometricCounts
import all JainFirst.FloerCountData
import all JainFirst.CurvedAInfinity

/-!
# Positive counts without a nullary finiteness hypothesis

Only actual positive-arity rigid fibres are counted. The nullary coefficient is defined
as zero before any finiteness witness is requested. This removes the unused teardrop
finiteness premise of V2, rather than fabricating a finite instance at arity zero.
-/

public noncomputable section

open CategoryTheory TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V3

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)

/-- Finiteness of precisely the positive-arity rigid fibres used by the root. -/
def PositiveRigidFiniteness : Prop :=
  ∀ n (X : Fin (n + 2) → O)
    (x : ∀ i : Fin (n + 1), D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last (n + 1)))), Finite (D.Rigid X x z)

variable (fR : PositiveRigidFiniteness D)

/-- Class-refined counts, with no call to a nullary rigid-fibre instance. -/
def positiveClassCounts :
    FloerCountData (AddMonoidAlgebra (ZMod 2) (PolygonClass (TopCat.of M) L)) O
      D.Generators where
  coeff
    | 0, _, _, _ => 0
    | n + 1, X, x, z =>
      letI := fR n X x z
      modTwoClassCount (fun u : D.Rigid X x z ↦ D.moduliClass X x z u.val)

/-- The index-parity law for all positive counts, including the universal mixed sector. -/
def CountParity : Prop := (positiveClassCounts D fR).RespectsParity D.degree

variable {k : Type} [Field k] [CharP k 2]
  (w : PolygonClass (TopCat.of M) L →+ Additive kˣ)

/-- The common brane specialization of the positive counts. -/
def monotoneCounts : FloerCountData k O D.Generators :=
  (positiveClassCounts D fR).map (FloerCountData.weightSpecialization w)

variable [∀ X Y, Fintype (D.Generators X Y)]

/-- The positive weighted boundary identity; stationary bubbles must be cancelled first. -/
def WeightedBoundary : Prop := (monotoneCounts D fR w).BoundaryIdentity

/-- The actual positive counts give the source category once parity and boundary are proved. -/
def monotoneCategory (hdegree : CountParity D fR) (hboundary : WeightedBoundary D fR w) :
    AInfinityCategory (FloerCountData.cochainQuiver (R := k) D.degree) where
  toCurvedAInfinityCategory := (monotoneCounts D fR w).toCurvedAInfinityCategory D.degree
    (FloerCountData.respectsParity_map _ _ hdegree) hboundary
  curvature_zero X := by
    classical
    change (monotoneCounts D fR w).operations D.degree 0 ![X] (fun i ↦ i.elim0) = 0
    rw [FloerCountData.operations_apply]
    have hz (x : ∀ i : Fin 0, D.Generators ((![X]) i.castSucc) ((![X]) i.succ)) :
        (monotoneCounts D fR w).generatorValue ![X] x = 0 := by
      ext z
      rw [FloerCountData.generatorValue_apply]
      change FloerCountData.weightSpecialization w 0 = 0
      exact map_zero _
    simp only [hz, smul_zero, Finset.sum_const_zero]

/-- A nonzero mixed cohomology group has an actual chord generator. -/
theorem nonempty_chords_of_nontrivial (hdegree : CountParity D fR)
    (hboundary : WeightedBoundary D fR w) (X Y : O)
    (h : Nontrivial ((monotoneCategory D fR w hdegree hboundary).HomCohomology X Y)) :
    Nonempty (D.Generators X Y) := by
  by_contra hn
  let : IsEmpty (D.Generators X Y) := ⟨fun x ↦ hn ⟨x⟩⟩
  let C := monotoneCategory D fR w hdegree hboundary
  let hFree : Subsingleton (D.Generators X Y →₀ k) := inferInstance
  have hCycles : Subsingleton (C.Cycles X Y) :=
    ⟨fun a b ↦ Subtype.ext
      (@Subsingleton.elim (D.Generators X Y →₀ k) hFree a.val b.val)⟩
  let := hCycles
  exact (not_subsingleton_iff_nontrivial.mpr h)
    ((C.cohomologyClass_surjective X Y).subsingleton)

/-- Actual zero-Hamiltonian chords turn nonvanishing into geometric intersection. -/
theorem intersection_of_nontrivial (hdegree : CountParity D fR)
    (hboundary : WeightedBoundary D fR w) (X Y : O)
    (hzero : ∀ t x, (D.pairData X Y).hamiltonian (t, x) = 0)
    (h : Nontrivial ((monotoneCategory D fR w hdegree hboundary).HomCohomology X Y)) :
    (L X ∩ L Y).Nonempty :=
  (nonempty_chord_iff_of_zero_hamiltonian hzero).mp
    (nonempty_chords_of_nontrivial D fR w hdegree hboundary X Y h)

end JainFirst.Floer.V3
