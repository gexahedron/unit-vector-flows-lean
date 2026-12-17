module

public import JainFirst.LocalFloerCohomology
public import JainFirst.ProjectiveTrine
public import Mathlib.Algebra.Homology.Homotopy

/-!
# Local pearl reductions for Lemmas 4.2 and 4.3

The class-refined pearl counts are the inputs to the existing Laurent
calculation. Its conclusions survive the periodic pearl-to-chord
comparison through the homotopy equivalence in each case.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory JainFirst.FloerCountData HomologicalComplex TauCeti
open scoped BigOperators LaurentPolynomial

namespace JainFirst.Floer

local notation "L△" => trinePair.snd
local notation "RP₃" => TopCat.of (RealProjectiveSpace 3)

variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]

/-- Integral dimension rule for the triangle pearl moduli in §4.2.
Biran–Cornea, *Lagrangian topology and enumerative geometry*, §§2.1 and 3.1. -/
def TrianglePearlIndex (counts : TrinePearlCounts) : Prop :=
  counts.ClassIndex trinePearlDegree trineRelativeMaslov.hom.toAddMonoidHom

/-- Class-refined boundary identity for the triangle pearl calculation in §4.2.
Biran–Cornea, *Quantum structures for Lagrangian submanifolds*, Theorem 2.3.1
and §3. -/
def TrianglePearlBoundary (counts : TrinePearlCounts) : Prop :=
  counts.BoundaryIdentity

/-- Curvature coefficient for §4.2 from the one-marked evaluation degrees.
Biran–Cornea, *Lagrangian topology and enumerative geometry*, §3.1. -/
def TrianglePearlCurvature (counts : TrinePearlCounts) (n : Fin 3 → ZMod 2) : Prop :=
  TrineCurvatureCount counts n

/-- The sweep of the second mark in §4.2, with the first mark fixed at the evaluation
point. Biran–Cornea, Proposition 3.3.1, equation (17), reduced modulo two. -/
def TriangleTwoMarkedCycles (n : Fin 3 → ZMod 2) (ev : Fin 3 → TrineModTwoH₁) : Prop :=
  ∀ i, ev i = n i • trineDiscBoundaryModTwo i

/-- The first differential on the degree-one generator in §4.2. Biran–Cornea,
Proposition 3.3.1 and equation (17). -/
def TrianglePearlFirstDifferential (counts : TrinePearlCounts)
    (a : SingularCohomologyOver (ZMod 2) L△ 1) (ev : Fin 3 → TrineModTwoH₁) : Prop :=
  TrineFirstDifferentialCount counts a ev

variable {q : Fin 3 → kˣ}
  (lift : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive kˣ)) (trineSphereBackground q))
  (counts : TrinePearlCounts)

/-- The zero-exponent differential in §4.2 is the differential of the perfect Morse
model of real projective three-space. Oh (1996), §2, and Biran–Cornea, §2.1. -/
def TriangleClassicalMorse : Prop :=
  ∀ i z, ((trinePearlLaurentCounts lift counts).singleCoeff ![i] z).coeff 0 = 0

/-- The zero-exponent product in §4.2 is the ordinary cup product.
Buhovsky, Theorems 4–5, and Biran–Cornea, §§2.1–2.2. -/
def TriangleClassicalCup
    (basis : ∀ i : Fin 4, k ≃ₗ[k] SingularCohomologyOver k L△ i.val) : Prop :=
  TrineClassicalProduct (trinePearlLaurentCounts lift counts) basis

/-- A comparison of two chosen geometric models by chain homotopy equivalence.
This is used for continuation (§3) and the pearl-to-chord comparison (§§4–5).
Biran–Cornea, *Quantum structures for Lagrangian submanifolds*, Theorem 2.3.1(iii). -/
def PeriodicComparison (C D : FloerTensor.PeriodicComplex k) : Prop :=
  Nonempty (HomotopyEquiv C D)

omit [CharP k 2] [IsAlgClosed k] in
/-- A chain homotopy comparison transports nonzero even cohomology. -/
theorem even_nontrivial_of_periodicComparison {C D : FloerTensor.PeriodicComplex k}
    (h : PeriodicComparison C D) (hD : Nontrivial (D.homology 0)) :
    Nontrivial (C.homology 0) := by
  let := hD
  obtain ⟨e⟩ := h
  exact (e.toHomologyIso 0).symm.toLinearEquiv.injective.nontrivial

/-- The self-cohomology conclusion of Lemma 4.2 after periodic comparison with
the triangle pearl model. The geometric count and comparison premises are explicit. -/
theorem triangle_selfCohomology_of_pearl
    (hq : ∑ i, ((q i : k)⁻¹) = 0)
    (hindex : TrianglePearlIndex counts) (hboundary : TrianglePearlBoundary counts)
    (n : Fin 3 → ZMod 2) (hn : ∀ i, n i = n 0)
    (hcurv : TrianglePearlCurvature counts n)
    (a : SingularCohomologyOver (ZMod 2) L△ 1) (ha : a ≠ 0)
    (ev : Fin 3 → TrineModTwoH₁) (hev : TriangleTwoMarkedCycles n ev)
    (hfirst : TrianglePearlFirstDifferential counts a ev)
    (hMorse : TriangleClassicalMorse lift counts)
    (basis : ∀ i : Fin 4, k ≃ₗ[k] SingularCohomologyOver k L△ i.val)
    (hCup : TriangleClassicalCup lift counts basis)
    (C : FloerTensor.PeriodicComplex k)
    (hcompare : PeriodicComparison C (trinePearlComplex lift hq counts hindex hboundary
      n hn hcurv)) :
    (∀ p, Nonempty (C.homology p ≃ₗ[k] SingularCohomologyInParity k RP₃ p)) ∧
      Nontrivial (C.homology 0) := by
  obtain ⟨_, hRP, _, hEven⟩ :=
    trinePearl_selfFloer lift hq counts hindex hboundary n hn hcurv a ha ev hev hfirst hMorse basis
      hCup
  refine ⟨fun p ↦ ?_, even_nontrivial_of_periodicComparison hcompare hEven⟩
  obtain ⟨e⟩ := hcompare
  obtain ⟨ep⟩ := hRP p
  exact ⟨(e.toHomologyIso p).toLinearEquiv.trans ep⟩

/-- Integral dimension rule for the antidiagonal pearl moduli in §4.3.
Biran–Cornea, *Lagrangian topology and enumerative geometry*, §§2.1 and 3.1. -/
def AntidiagonalPearlIndex (counts : AntidiagonalPearlCounts) : Prop :=
  counts.ClassIndex antidiagonalPearlDegree antidiagonalRelativeMaslov.hom.toAddMonoidHom

/-- Class-refined boundary identity for the antidiagonal pearl calculation in §4.3.
Biran–Cornea, *Quantum structures for Lagrangian submanifolds*, Theorem 2.3.1 and §3. -/
def AntidiagonalPearlBoundary (counts : AntidiagonalPearlCounts) : Prop :=
  counts.BoundaryIdentity

/-- The self-cohomology conclusion of Lemma 4.3 after periodic comparison
with the antidiagonal pearl model. The count and comparison premises are explicit. -/
theorem antidiagonal_selfCohomology_of_pearl {weight : kˣ}
    (lift : BackgroundBrane antidiagonalPair (ModuleCat.of ℤ (Additive kˣ))
      (antidiagonalSphereBackground weight)) (counts : AntidiagonalPearlCounts)
    (hindex : AntidiagonalPearlIndex counts) (hboundary : AntidiagonalPearlBoundary counts)
    (C : FloerTensor.PeriodicComplex k)
    (hcompare : PeriodicComparison C (antidiagonalPearlComplex lift counts hindex hboundary)) :
    (∀ p, Nonempty (C.homology p ≃ₗ[k] SingularCohomologyInParity k (TopCat.sphere 2) p)) ∧
      Nontrivial (C.homology 0) := by
  obtain ⟨_, hS, _, hEven⟩ := antidiagonalPearl_selfFloer lift counts hindex hboundary
  refine ⟨fun p ↦ ?_, even_nontrivial_of_periodicComparison hcompare hEven⟩
  obtain ⟨e⟩ := hcompare
  obtain ⟨ep⟩ := hS p
  exact ⟨(e.toHomologyIso p).toLinearEquiv.trans ep⟩

end JainFirst.Floer
