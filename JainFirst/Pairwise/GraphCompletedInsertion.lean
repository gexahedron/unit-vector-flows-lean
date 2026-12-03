module

public import JainFirst.Pairwise.GraphInsertedCoefficients
public import JainFirst.Pairwise.NativeVertexLaurentCount
public import JainFirst.Pairwise.NativeLaurentCounts

/-!
# Complete local counts and their literal graph insertions

The previous graph-to-factor coefficient comparison is valid over every field.
Apply it to the edge units `f T⁻¹` in the same Laurent field. It then compares
the entire completed weights, including their exponents. The resulting
summable family uses all native isolated orbits, with no total-finiteness
assumption and no separate graph-to-factor integer-shift theorem.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.SplitProduct NativeTorusWeights DiscreteLaurentCounts

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {D : V → StripData trineProductForm}
    {x y : ∀ v, HamiltonianChord (D v) (nativeLabels false) (nativeLabels true)}
    (v : V) (h : ∀ w, w ≠ v → x w = y w)
    {K : Type} [Field K]

/-- The existing native insertion ratio is uniform on the entire isolated
carrier, independently of any total-finiteness hypothesis. -/
theorem exists_insertedIsolatedWeight_scalar (f : E → Kˣ) :
    ∃ c : Kˣ, ∀ q : IsolatedStrip (x v) (y v),
      insertedModuliWeight G φ v h f q.val =
        c * nativeModuliWeight (fun i ↦ (f (φ v i).val.1)⁻¹) q.val := by
  classical
  cases isEmpty_or_nonempty (IsolatedStrip (x v) (y v)) with
  | inl he =>
    let := he
    exact ⟨1, fun q ↦ isEmptyElim q⟩
  | inr hn =>
    let q₀ : IsolatedStrip (x v) (y v) := Classical.choice hn
    refine ⟨insertedModuliWeight G φ v h f q₀.val /
      nativeModuliWeight (fun i ↦ (f (φ v i).val.1)⁻¹) q₀.val, ?_⟩
    intro q
    exact div_eq_iff_eq_mul.mp (insertedModuliWeight_ratio G φ v h f q.val q₀.val)

/-- Evaluate the existing coefficient theorem at the completed edge units.
One endpoint scalar compares the full graph and local Laurent weights. -/
theorem exists_insertedCompletedWeight_scalar (f : E → Kˣ) :
    ∃ c : (LaurentSeries K)ˣ, ∀ q : IsolatedStrip (x v) (y v),
      insertedModuliWeight G φ v h (fun e ↦ completedEdgeUnit (f e)) q.val =
        c * nativeCompletedWeight (fun i ↦ (f (φ v i).val.1)⁻¹) q.val.polygonClass := by
  obtain ⟨a, ha⟩ := exists_insertedIsolatedWeight_scalar G φ v h
    (fun e ↦ completedEdgeUnit (f e))
  obtain ⟨b, hb⟩ := exists_nativeCompletedWeight_nativeModuli_scalar
    (input := x v) (output := y v) (fun i ↦ (f (φ v i).val.1)⁻¹)
  refine ⟨a / b, fun q ↦ ?_⟩
  rw [ha q, hb q]
  have hunit : (fun i ↦ (completedEdgeUnit (f (φ v i).val.1))⁻¹) =
      (fun i ↦ nativeCompletedUnit ((f (φ v i).val.1)⁻¹)) := by
    funext i
    exact completedEdgeUnit_inv _
  rw [hunit]
  simp [div_eq_mul_inv, mul_assoc]

/-- A summable family with the actual graph-inserted terms is constructed
from the complete local family. Its sum is the same endpoint scalar times
the complete local count. -/
theorem exists_insertedLaurentFamily (f : E → Kˣ)
    (hbelow : BddBelow (range (nativeIsolatedDegree (input := x v) (output := y v))))
    (hfinite : ∀ n : ℤ, {q : IsolatedStrip (x v) (y v) | nativeIsolatedDegree q = n}.Finite) :
    ∃ (s : HahnSeries.SummableFamily ℤ K (IsolatedStrip (x v) (y v)))
      (c : (LaurentSeries K)ˣ),
      (∀ q, s q = (insertedModuliWeight G φ v h
        (fun e ↦ completedEdgeUnit (f e)) q.val : LaurentSeries K)) ∧
      s.hsum = (c : LaurentSeries K) *
        nativeLaurentCount (fun i ↦ (f (φ v i).val.1)⁻¹) hbelow hfinite := by
  obtain ⟨c, hc⟩ := exists_insertedCompletedWeight_scalar G φ v h f
  let t := nativeLaurentFamily (fun i ↦ (f (φ v i).val.1)⁻¹) hbelow hfinite
  refine ⟨(c : LaurentSeries K) • t, c, ?_, ?_⟩
  · intro q
    rw [HahnSeries.SummableFamily.smul_apply, HahnSeries.of_symm_smul_of_eq_mul,
      hc q, Units.val_mul]
    congr 1
    exact nativeLaurentFamily_apply _ _ _ q
  · exact HahnSeries.SummableFamily.hsum_smul

/-- Vanishing of a complete local count survives literal insertion with
the common graph coefficients. The carrier is unchanged. -/
theorem insertedLaurentFamily_zero_of_local (f : E → Kˣ)
    (hbelow : BddBelow (range (nativeIsolatedDegree (input := x v) (output := y v))))
    (hfinite : ∀ n : ℤ, {q : IsolatedStrip (x v) (y v) | nativeIsolatedDegree q = n}.Finite)
    (s : HahnSeries.SummableFamily ℤ K (IsolatedStrip (x v) (y v)))
    (hs : ∀ q, s q = (insertedModuliWeight G φ v h
      (fun e ↦ completedEdgeUnit (f e)) q.val : LaurentSeries K))
    (hz : nativeLaurentCount (fun i ↦ (f (φ v i).val.1)⁻¹) hbelow hfinite = 0) :
    s.hsum = 0 := by
  obtain ⟨t, c, ht, hsum⟩ := exists_insertedLaurentFamily G φ v h f hbelow hfinite
  have he : s = t := HahnSeries.SummableFamily.ext fun q ↦ (hs q).trans (ht q).symm
  rw [he, hsum, hz, mul_zero]

/-- For an actual graph strip whose square is assembled from native strips,
its completed term is exactly the existing assembled character at `f T⁻¹`.
No finite count or independently prescribed degree is used. -/
theorem stageStripCompletedWeight_eq_assembled (f : E → Kˣ)
    {P : StripData (sphereProductForm (Dart E))}
    {a b : HamiltonianChord P G.vertexConstraint (edgeStage (∅ : Finset E))}
    (u : Strip P a b) (w : ∀ z, Strip (D z) (x z) (y z))
    (hmap : u.map = assembledVertexSquare G φ (fun z ↦ (w z).map)) :
    monomialUnit (-∑ e, stageStripExponent G φ u e) (stageStripWeight G φ f u) =
      assembledStripWeight G φ (fun e ↦ completedEdgeUnit (f e)) w := by
  change monomialUnit (-∑ e, stageStripExponent G φ u e)
    (stripWeight f (stageStripExponent G φ u)) = _
  rw [← stripWeight_completedEdgeUnit]
  exact stageStripWeight_eq_assembled G φ (fun e ↦ completedEdgeUnit (f e)) u w hmap

end JainFirst.Pairwise.GraphCoefficients
