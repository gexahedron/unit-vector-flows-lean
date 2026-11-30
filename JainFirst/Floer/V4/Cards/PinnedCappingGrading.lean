module

public import JainFirst.Floer.V4.Cards.PinnedFredholm
public import JainFirst.PolygonMaslovParity
import all JainFirst.PolygonFredholmCapping
import all JainFirst.DiscSobolev
import all JainFirst.DiscSplit
import all JainFirst.Floer.GeometricCounts

/-!
# Frame and cap normalizations for the pinned grading

Closed normalized determinant frames prove the evenness needed by the capping formula.
Split cap comparisons compute the cap contribution by disc Riemann--Roch rather than
assuming a polygon index. The numerical comparison with the prescribed chord degrees
is still required: `FloerGeometry.degree` is an arbitrary assignment in the frozen data.
The same degree difference is invariant under brane parity shifts.
-/

public noncomputable section

open Module Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold NNReal

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M} (D : FloerGeometry (form := form) L)

private theorem sum_adjacent_sub {G : Type*} [AddCommGroup G] {n : ℕ}
    (b : Fin (n + 1) → G) :
    (∑ i : Fin n, (b i.castSucc - b i.succ)) = b 0 - b (Fin.last n) := by
  rw [Finset.sum_sub_distrib]
  exact sub_eq_sub_iff_add_eq_add.mpr
    ((Fin.sum_univ_castSucc b).symm.trans (Fin.sum_univ_succ b))

/-- Changing every chord degree by the difference of its two brane shifts preserves
the entire input-minus-output degree, in every arity. -/
theorem polygonDegree_braneshift {n : ℕ} (X : Fin (n + 1) → O)
    (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
    (z : D.Generators (X 0) (X (Fin.last n))) (shift : O → ZMod 2) :
    (∑ i, (D.degree (X i.castSucc) (X i.succ) (x i) +
      (shift (X i.castSucc) - shift (X i.succ)))) -
        (D.degree (X 0) (X (Fin.last n)) z + (shift (X 0) - shift (X (Fin.last n)))) =
      (∑ i, D.degree (X i.castSucc) (X i.succ) (x i)) -
        D.degree (X 0) (X (Fin.last n)) z := by
  have hsum := sum_adjacent_sub (shift ∘ X)
  simp only [Function.comp_def] at hsum
  rw [Finset.sum_add_distrib, hsum]
  abel

/-- Normalized determinant frames supply the even Maslov input to the pinned
grading theorem. Cap additivity and the actual chord normalizations remain explicit. -/
theorem pinnedCappingGrading_of_normalized_frames (A : AnalyticDataPinned D)
    (C : PinnedCappingData D A)
    (inputIndex outputIndex : ∀ X Y, D.Generators X Y → ℤ)
    (hinput : ∀ X Y g, (inputIndex X Y g : ZMod 2) = D.degree X Y g)
    (houtput : ∀ n X x z u,
      (outputIndex (X 0) (X (Fin.last (n + 1))) z : ZMod 2) =
        D.degree (X 0) (X (Fin.last (n + 1))) z + (C n X x z u).rank)
    (hcap : ∀ n X x z u, (C n X x z u).capOperator.index =
      outputIndex (X 0) (X (Fin.last (n + 1))) z +
        ∑ j, inputIndex (X j.castSucc) (X j.succ) (x j))
    (hframes : ∀ n X x z u,
      let V := Fin (C n X x z u).rank → ℂ
      ∃ (L₀ : Submodule ℝ V) (F : unitInterval → V ≃L[ℂ] V),
        Continuous (fun t ↦ (F t : V →L[ℂ] V)) ∧
        (∀ t, (C n X x z u).boundaryLoop t =
          L₀.map ((F t).toLinearEquiv.toLinearMap.restrictScalars ℝ)) ∧
        (F 0).normalizedDet = (F 1).normalizedDet) :
    PinnedCappingGrading D A C := by
  apply pinnedCappingGrading_of_chord_caps D A C inputIndex outputIndex hinput houtput hcap
  intro n X x z u
  obtain ⟨L₀, F, hF, hplanes, hdet⟩ := hframes n X x z u
  exact PolygonFredholm.maslovIndex_mod_two_of_normalized_frame
    (C n X x z u).boundaryLoop F hF hplanes hdet

/-- A bounded comparison of the cap operator with a split rotating disc model
computes its integer index. Only the model's explicit integer is normalized to the
input and output chord indices; no index formula for a polygon is a premise. -/
theorem pinnedCappingGrading_of_split_cap_models (A : AnalyticDataPinned D)
    (C : PinnedCappingData D A)
    (inputIndex outputIndex : ∀ X Y, D.Generators X Y → ℤ)
    (hinput : ∀ X Y g, (inputIndex X Y g : ZMod 2) = D.degree X Y g)
    (houtput : ∀ n X x z u,
      (outputIndex (X 0) (X (Fin.last (n + 1))) z : ZMod 2) =
        D.degree (X 0) (X (Fin.last (n + 1))) z + (C n X x z u).rank)
    (hmodels : ∀ n X x z u, ∃ (r : ℕ) (k : Fin r → ℤ)
      (e : (C n X x z u).capSource ≃L[ℝ] DiscSobolev.boundarySubmodule
        (q := 4) (by norm_num) id (DiscSobolev.splitRotatingPlanes k))
      (f : (C n X x z u).capTarget ≃L[ℝ]
        DiscSobolev.DiscLp (Fin r → ℂ) ((4 : ℝ≥0) : ℝ≥0∞)),
      IsCompactOperator (f.toContinuousLinearMap.comp (C n X x z u).capOperator -
        (DiscSobolev.splitBoundaryDbarL (p := 4) (by norm_num) k).comp
          e.toContinuousLinearMap) ∧
      (r : ℤ) + ∑ j, k j = outputIndex (X 0) (X (Fin.last (n + 1))) z +
        ∑ j, inputIndex (X j.castSucc) (X j.succ) (x j))
    (hframes : ∀ n X x z u,
      let V := Fin (C n X x z u).rank → ℂ
      ∃ (L₀ : Submodule ℝ V) (F : unitInterval → V ≃L[ℂ] V),
        Continuous (fun t ↦ (F t : V →L[ℂ] V)) ∧
        (∀ t, (C n X x z u).boundaryLoop t =
          L₀.map ((F t).toLinearEquiv.toLinearMap.restrictScalars ℝ)) ∧
        (F 0).normalizedDet = (F 1).normalizedDet) :
    PinnedCappingGrading D A C := by
  apply pinnedCappingGrading_of_normalized_frames D A C inputIndex outputIndex
    hinput houtput _ hframes
  intro n X x z u
  obtain ⟨r, k, e, f, herror, hindex⟩ := hmodels n X x z u
  obtain ⟨hFred, hi⟩ := DiscSobolev.splitBoundaryDbarL_isFredholm_index (p := 4)
    (by norm_num) k
  obtain ⟨-, hcap⟩ := PolygonFredholm.fredholm_index_of_compact_comparison
    (C n X x z u).capOperator (DiscSobolev.splitBoundaryDbarL (p := 4) (by norm_num) k)
      e f hFred herror
  rw [hcap, hi]
  simpa only [Fintype.card_fin] using hindex

end JainFirst.Floer.V4
