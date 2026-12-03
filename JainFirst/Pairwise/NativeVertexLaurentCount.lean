module

public import JainFirst.Pairwise.NativeVertexCompletedCharacter
public import JainFirst.Floer.StripOrbitEnergy
public import JainFirst.Floer.IsolatedStripCore
public import JainFirst.StripCompactnessEnergy

/-!
# Complete local counts from the actual native integer character

The carrier is the entire isolated native translation quotient. Its degree
and coefficient come from the same integer labelled evaluation. Endpoint
comparison with the earlier native character takes place in the Laurent field
itself, so it controls the complete terms without an extra degree hypothesis.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise.NativeTorusWeights

open Floer Floer.SplitProduct DiscreteLaurentCounts

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D : StripData trineProductForm}
  {input output : HamiltonianChord D (nativeLabels false) (nativeLabels true)}

/-- The native integer degree on every isolated orbit, before coefficients. -/
def nativeIsolatedDegree (q : IsolatedStrip input output) : ℤ :=
  nativePolygonTotalDegree q.val.polygonClass

/-- The native coefficient on exactly the same complete isolated carrier. -/
def nativeIsolatedCoefficient (lambda : Fin 3 → Kˣ) (q : IsolatedStrip input output) : Kˣ :=
  nativeDegreeWeight lambda q.val.polygonClass

/-- Fixed complete chord ends give equal native boundary chains, on the
actual quotient rather than a selected set of representatives. -/
theorem nativeModuli_boundary_eq (q r : StripModuli input output) :
    PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels q.polygonClass =
      PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels r.polygonClass := by
  induction q using Quotient.inductionOn with
  | h u =>
    induction r using Quotient.inductionOn with
    | h v => exact u.val.boundary_polygonClass_eq v.val

/-- The actual local completed count family. No finite type of all strips
is assumed or introduced. -/
def nativeLaurentFamily (lambda : Fin 3 → Kˣ)
    (hbelow : BddBelow (range (nativeIsolatedDegree (input := input) (output := output))))
    (hfinite : ∀ n : ℤ, {q : IsolatedStrip input output | nativeIsolatedDegree q = n}.Finite) :
    HahnSeries.SummableFamily ℤ K (IsolatedStrip input output) :=
  monomialFamily nativeIsolatedDegree (fun q ↦ (nativeIsolatedCoefficient lambda q : K))
    hbelow hfinite

/-- The family term is literally the completed unit character of the actual class. -/
theorem nativeLaurentFamily_apply (lambda : Fin 3 → Kˣ)
    (hbelow : BddBelow (range (nativeIsolatedDegree (input := input) (output := output))))
    (hfinite : ∀ n : ℤ, {q : IsolatedStrip input output | nativeIsolatedDegree q = n}.Finite)
    (q : IsolatedStrip input output) :
    nativeLaurentFamily lambda hbelow hfinite q =
      (nativeCompletedWeight lambda q.val.polygonClass : LaurentSeries K) := by
  rw [nativeCompletedWeight_eq_monomial]
  rfl

/-- Complete local counts with all native isolated orbits retained. -/
def nativeLaurentCount (lambda : Fin 3 → Kˣ)
    (hbelow : BddBelow (range (nativeIsolatedDegree (input := input) (output := output))))
    (hfinite : ∀ n : ℤ, {q : IsolatedStrip input output | nativeIsolatedDegree q = n}.Finite) :
    LaurentSeries K := (nativeLaurentFamily lambda hbelow hfinite).hsum

/-- Nonnegative native energy and bounded-energy finiteness provide precisely
the two support conditions for these actual local counts. -/
theorem nativeIsolatedDegree_support
    (hfinite : ∀ B : ℝ, {q : IsolatedStrip input output | q.val.energy ≤ B}.Finite)
    (C : ℝ) (hbound : ∀ q : IsolatedStrip input output,
      q.val.energy ≤ (2 * Real.pi) * (nativeIsolatedDegree q : ℝ) + C) :
    BddBelow (range (nativeIsolatedDegree (input := input) (output := output))) ∧
      ∀ n : ℤ, {q : IsolatedStrip input output | nativeIsolatedDegree q = n}.Finite := by
  apply degree_support_of_energy _ (fun q ↦ q.val.energy) (2 * Real.pi) C
    (by positivity) _ hbound hfinite
  intro q
  obtain ⟨u, hu⟩ := Quotient.exists_rep q.val
  rw [← hu, StripModuli.energy_mk]
  exact u.val.energy_nonneg

/-- One actual endpoint unit compares the complete monomial weights with
the existing field-valued native evaluation at completed degree units. -/
theorem exists_nativeCompletedWeight_nativeModuli_scalar (lambda : Fin 3 → Kˣ) :
    ∃ c : (LaurentSeries K)ˣ, ∀ q : IsolatedStrip input output,
      nativeCompletedWeight lambda q.val.polygonClass =
        c * nativeModuliWeight (fun i ↦ nativeCompletedUnit (lambda i)) q.val := by
  classical
  cases isEmpty_or_nonempty (IsolatedStrip input output) with
  | inl he =>
    let := he
    exact ⟨1, fun q ↦ isEmptyElim q⟩
  | inr hn =>
    let q₀ : IsolatedStrip input output := Classical.choice hn
    refine ⟨nativeCompletedWeight lambda q₀.val.polygonClass /
      nativeModuliWeight (fun i ↦ nativeCompletedUnit (lambda i)) q₀.val, ?_⟩
    intro q
    exact div_eq_iff_eq_mul.mp (nativeCompletedWeight_ratio_same_boundary lambda
      q.val.polygonClass q₀.val.polygonClass (nativeModuli_boundary_eq q.val q₀.val))

end JainFirst.Pairwise.NativeTorusWeights
