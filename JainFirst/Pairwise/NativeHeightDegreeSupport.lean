module

public import JainFirst.Pairwise.NativeVertexDegreeArea
public import JainFirst.Pairwise.NativeVertexLaurentCount
public import JainFirst.Pairwise.TrineHeightChords
import all JainFirst.Floer.StripClassCore

/-!
# Geometric Laurent support for the prescribed height

Every fixed-ended fibre has an exact affine energy formula in the canonical
native integer degree. The formula applies to the whole native translation
quotient and needs neither regularity nor an index formula. Its degree is
bounded below. Finiteness in bounded-energy windows is the remaining
geometric hypothesis for the complete Laurent count.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators Manifold

namespace JainFirst.Pairwise.NativeTorusWeights

open Floer Floer.SplitProduct TrineAmbient NativeTrineWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable (ε : ℝ) (D : StripData trineProductForm)
  (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
  (hε : 0 < ε) (hπ : ε < Real.pi)

include hH hε hπ

/-- Every full native chord of the prescribed height is constant, by the
actual four-chord classification. -/
theorem nativeHeightChord_constant
    (x : HamiltonianChord D (nativeLabels false) (nativeLabels true)) :
    ∃ p : TrineProduct, ∀ t, x.val t = p := by
  obtain ⟨a, b, hab⟩ := firstSphereHeight_fourChord_classification D ε hH hε hπ
    (nativeLabelChordEquiv.symm x)
  exact ⟨globalArcEndPoint a b, hab⟩

variable {input output : HamiltonianChord D (nativeLabels false) (nativeLabels true)}

/-- The actual prescribed-height energy difference is exactly twice pi
times the difference of the chosen native degrees. -/
theorem nativeHeightStrip_energy_sub_eq_degree_sub (u v : Strip D input output) :
    u.energy - v.energy =
      (2 * Real.pi) *
        ((nativePolygonTotalDegree u.polygonClass - nativePolygonTotalDegree v.polygonClass : ℤ) : ℝ) := by
  obtain ⟨p, hp⟩ := nativeHeightChord_constant ε D hH hε hπ output
  obtain ⟨q, hq⟩ := nativeHeightChord_constant ε D hH hε hπ input
  exact nativeStrip_energy_sub_eq_degree_sub u v hp hq

/-- The same identity holds directly on the entire native translation
quotient, without a selected set of representatives or an index filter. -/
theorem nativeHeightModuli_energy_sub_eq_degree_sub (q r : StripModuli input output) :
    q.energy - r.energy =
      (2 * Real.pi) *
        ((nativePolygonTotalDegree q.polygonClass - nativePolygonTotalDegree r.polygonClass : ℤ) : ℝ) := by
  induction q using Quotient.inductionOn with
  | h u =>
    induction r using Quotient.inductionOn with
    | h v => exact nativeHeightStrip_energy_sub_eq_degree_sub ε D hH hε hπ u.val v.val

/-- One endpoint constant works for every nonstationary orbit with these
fixed ends. The empty fibre also has such a constant. -/
theorem exists_nativeHeightModuli_energy_eq_degree :
    ∃ C : ℝ, ∀ q : StripModuli input output,
      q.energy = (2 * Real.pi) * (nativePolygonTotalDegree q.polygonClass : ℝ) + C := by
  classical
  cases isEmpty_or_nonempty (StripModuli input output) with
  | inl he =>
    let := he
    exact ⟨0, fun q ↦ isEmptyElim q⟩
  | inr hn =>
    let q₀ : StripModuli input output := Classical.choice hn
    refine ⟨q₀.energy - (2 * Real.pi) * (nativePolygonTotalDegree q₀.polygonClass : ℝ), fun q ↦ ?_⟩
    have h := nativeHeightModuli_energy_sub_eq_degree_sub ε D hH hε hπ q q₀
    rw [Int.cast_sub] at h
    linarith

/-- The affine formula applies to all isolated points of the original
quotient, regardless of how isolation is established. -/
theorem exists_nativeHeightIsolated_energy_eq_degree :
    ∃ C : ℝ, ∀ q : IsolatedStrip input output,
      q.val.energy = (2 * Real.pi) * (nativeIsolatedDegree q : ℝ) + C := by
  obtain ⟨C, hC⟩ := exists_nativeHeightModuli_energy_eq_degree ε D hH hε hπ
    (input := input) (output := output)
  exact ⟨C, fun q ↦ hC q.val⟩

/-- Nonnegative physical energy bounds the actual native degree below,
with no compactness, regularity, or finiteness hypothesis. -/
theorem nativeHeightIsolatedDegree_bddBelow :
    BddBelow (range (nativeIsolatedDegree (input := input) (output := output))) := by
  obtain ⟨C, hC⟩ := exists_nativeHeightIsolated_energy_eq_degree ε D hH hε hπ
    (input := input) (output := output)
  refine ⟨⌊-C / (2 * Real.pi)⌋, ?_⟩
  rintro n ⟨q, rfl⟩
  have hnonneg : 0 ≤ q.val.energy := by
    obtain ⟨u, hu⟩ := Quotient.exists_rep q.val
    rw [← hu, StripModuli.energy_mk]
    exact u.val.energy_nonneg
  have hdegree : -C / (2 * Real.pi) ≤ (nativeIsolatedDegree q : ℝ) :=
    (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).2 (by linarith [hC q])
  exact_mod_cast (Int.floor_le (-C / (2 * Real.pi))).trans hdegree

/-- Bounded-energy finiteness is the sole remaining support input for the
complete isolated count of the prescribed height. The area and energy
comparison are conclusions of the preceding geometric constructions. -/
theorem nativeHeightIsolatedDegree_support
    (hfinite : ∀ B : ℝ, {q : IsolatedStrip input output | q.val.energy ≤ B}.Finite) :
    BddBelow (range (nativeIsolatedDegree (input := input) (output := output))) ∧
      ∀ n : ℤ, {q : IsolatedStrip input output | nativeIsolatedDegree q = n}.Finite := by
  obtain ⟨C, hC⟩ := exists_nativeHeightIsolated_energy_eq_degree ε D hH hε hπ
    (input := input) (output := output)
  exact nativeIsolatedDegree_support hfinite C (fun q ↦ (hC q).le)

end JainFirst.Pairwise.NativeTorusWeights
