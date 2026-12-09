module

public import JainFirst.Pairwise.TrineSpatialSectionHeightFredholm
public import JainFirst.Floer.StripClassCore
import all JainFirst.Floer.Strip

/-!
# The precise finite-chain integer-index identity

The proposition below states the remaining geometric index-additivity
identity for actual certified strip derivatives and original signed
polygon classes. It is not asserted unconditionally in this module.
An actual absolute class formula with a coherent chord correction implies
it by cancellation of the matched intermediate chords.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "P" => PolygonClass (TopCat.of TrineProduct) (stripLabels globalTrine globalEquators)

/-- Actual finite-chain additivity at one datum and one weight. Both the
source and component integers are indices of the original completed
spatial derivatives with certified transports. The class identity is on
the original signed polygon carrier, with all intermediate chords matched.
This proposition names a geometric condition; no instance or axiom is
provided that supplies it. -/
def TrineSpatialFiniteChainIndexAdditivity (D : StripData trineProductForm) (δ : ℝ) : Prop :=
  ∀ (input output : HamiltonianChord D globalTrine globalEquators)
    (u : Strip D input output)
    (T : StripProductTransport (trineSpatialIndexedMap u.map)) (m : ℤ),
    (∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix) →
    TrineSpatialSectionHasIndex u T δ m →
    ∀ (N : ℕ) (inputs outputs : Fin (N + 1) → HamiltonianChord D globalTrine globalEquators)
      (v : ∀ i, Strip D (inputs i) (outputs i))
      (S : ∀ i, StripProductTransport (trineSpatialIndexedMap (v i).map))
      (index : Fin (N + 1) → ℤ),
      (∀ i j, SphereStripCertifiedTails
        (stripSphereCoordinate (trineSpatialIndexedMap (v i).map) j) ((S i).coords j).matrix) →
      (∀ i, TrineSpatialSectionHasIndex (v i) (S i) δ (index i)) →
      output = outputs 0 →
      (∀ i : Fin N, inputs i.castSucc = outputs i.succ) →
      inputs (Fin.last N) = input →
      u.polygonClass = ∑ i, (v i).polygonClass → m = ∑ i, index i

/-- A coherent absolute formula for actual indices suffices for the
finite-chain identity. All geometric content remains in `hFormula`; the
proof here only uses additivity of the supplied class character and exact
matching of the original endpoint chords. -/
theorem trineSpatialFiniteChainIndexAdditivity_of_absolute_formula
    {D : StripData trineProductForm} {δ : ℝ}
    (μ : P →+ ℤ) (ρ : HamiltonianChord D globalTrine globalEquators → ℤ)
    (hFormula : ∀ (input output : HamiltonianChord D globalTrine globalEquators)
      (u : Strip D input output)
      (T : StripProductTransport (trineSpatialIndexedMap u.map)) (m : ℤ),
      (∀ i, SphereStripCertifiedTails
        (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix) →
      TrineSpatialSectionHasIndex u T δ m →
      m = μ u.polygonClass + ρ input - ρ output) :
    TrineSpatialFiniteChainIndexAdditivity D δ := by
  intro input output u T m hCert hIndex N inputs outputs v S index hCertS hIndices
    hOut hMatch hIn hClass
  have hMiddle : (∑ i : Fin N, ρ (inputs i.castSucc)) =
      ∑ i : Fin N, ρ (outputs i.succ) :=
    Finset.sum_congr rfl fun i _ ↦ congrArg ρ (hMatch i)
  have hEnds : (∑ i, ρ (inputs i)) - ∑ i, ρ (outputs i) = ρ input - ρ output := by
    rw [Fin.sum_univ_castSucc (fun i ↦ ρ (inputs i)),
      Fin.sum_univ_succ (fun i ↦ ρ (outputs i)), hMiddle, hIn, ← hOut]
    ring
  have hComponent (i : Fin (N + 1)) :
      index i = μ (v i).polygonClass + ρ (inputs i) - ρ (outputs i) :=
    hFormula (inputs i) (outputs i) (v i) (S i) (index i) (hCertS i) (hIndices i)
  calc
    m = μ u.polygonClass + ρ input - ρ output :=
      hFormula input output u T m hCert hIndex
    _ = (∑ i, μ (v i).polygonClass) + ((∑ i, ρ (inputs i)) - ∑ i, ρ (outputs i)) := by
      rw [hClass, map_sum, hEnds]
      ring
    _ = ∑ i, index i := by
      simp_rw [hComponent]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring

end JainFirst.Pairwise.TrineAmbient
