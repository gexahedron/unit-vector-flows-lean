module

public import JainFirst.Floer.V4.Cards.PinnedCappingGrading
public import JainFirst.ChordCapDiscGrading
import all JainFirst.Floer.V4.Cards.PinnedFredholm
import all JainFirst.PolygonFredholmCapping
import all JainFirst.DiscSobolev
import all JainFirst.DiscSplit
import all JainFirst.Floer.GeometricCounts

/-!
# Pinned grading from the dual split chord-cap model

The output rank correction and the finite sum of all cap contributions are computed
from the concrete dual twist model. Neither a cap index formula nor a polygon index
formula is assumed. The remaining premises are the actual bounded compact comparison,
the geometric normalization of the prescribed chord degree, the bundle rank, and a
normalized determinant frame of the actual capped boundary loop.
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

/-- Actual split comparisons give the pinned grading once the prescribed chord degrees
are normalized geometrically. The output duality and all model index arithmetic are proved. -/
theorem pinnedCappingGrading_of_dual_split_models (A : AnalyticDataPinned D)
    (C : PinnedCappingData D A) (r : ℕ)
    (k : ∀ X Y, D.Generators X Y → Fin r → ℤ)
    (hdegree : ∀ X Y g, ChordCap.splitCapDegree (k X Y g) = D.degree X Y g)
    (hrank : ∀ n X x z u, (C n X x z u).rank = r)
    (hmodels : ∀ n X x z u,
      let twist := ChordCap.polygonCapTwist
        (fun j ↦ k (X j.castSucc) (X j.succ) (x j))
        (k (X 0) (X (Fin.last (n + 1))) z)
      ∃ (e : (C n X x z u).capSource ≃L[ℝ] DiscSobolev.boundarySubmodule
          (q := 4) (by norm_num) id (DiscSobolev.splitRotatingPlanes twist))
        (f : (C n X x z u).capTarget ≃L[ℝ]
          DiscSobolev.DiscLp ((Fin (n + 2) × Fin r) → ℂ) ((4 : ℝ≥0) : ℝ≥0∞)),
        IsCompactOperator (f.toContinuousLinearMap.comp (C n X x z u).capOperator -
          (DiscSobolev.splitBoundaryDbarL (p := 4) (by norm_num) twist).comp
            e.toContinuousLinearMap))
    (hframes : ∀ n X x z u,
      let V := Fin (C n X x z u).rank → ℂ
      ∃ (L₀ : Submodule ℝ V) (F : unitInterval → V ≃L[ℂ] V),
        Continuous (fun t ↦ (F t : V →L[ℂ] V)) ∧
        (∀ t, (C n X x z u).boundaryLoop t =
          L₀.map ((F t).toLinearEquiv.toLinearMap.restrictScalars ℝ)) ∧
        (F 0).normalizedDet = (F 1).normalizedDet) :
    PinnedCappingGrading D A C := by
  intro n X x z u
  obtain ⟨e, f, herror⟩ := hmodels n X x z u
  have hcap := ChordCap.index_mod_two_of_split_comparison (p := 4) (by norm_num)
    (C n X x z u).capOperator
    (ChordCap.polygonCapTwist (fun j ↦ k (X j.castSucc) (X j.succ) (x j))
      (k (X 0) (X (Fin.last (n + 1))) z)) e f herror
  obtain ⟨L₀, F, hF, hplanes, hdet⟩ := hframes n X x z u
  have hμ := PolygonFredholm.maslovIndex_mod_two_of_normalized_frame
    (C n X x z u).boundaryLoop F hF hplanes hdet
  simp only [PolygonFredholm.CappingData.viterboIndex, Int.cast_sub, Int.cast_add,
    Int.cast_natCast, hμ, add_zero]
  rw [hcap.2, ChordCap.splitCapDegree_polygonCapTwist, Fintype.card_fin, hrank]
  simp_rw [hdegree]
  simp only [sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
  ring_nf
  simp only [show (2 : ZMod 2) = 0 from by decide, mul_zero, zero_add]

end JainFirst.Floer.V4
