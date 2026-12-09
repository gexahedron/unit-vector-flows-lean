module

public import JainFirst.Floer.StablePerturbationDescent
import all JainFirst.Floer.StableMarkedRigidity
import all JainFirst.Floer.StablePerturbationDescent
import all JainFirst.NativeInterface.V2.StableNormalization
import all JainFirst.NativeInterface.V2.TriangleGauge

/-! Stable descent is pointwise the identity on the physical data of its normalized representatives. -/

public noncomputable section

open Complex Function Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer

private theorem frame_puncture_of_normalized {n : ℕ} (hn : 2 ≤ n) (d : NormalizedDomain n) (i : Fin 3) :
    d.val.puncture (frameIndex hn i) = normalizedTriangle.puncture i := by
  apply congrArg (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I))
  fin_cases i
  · change d.val.angle 0 = normalizedTriangle.angle 0
    exact d.property.1.trans normalizedTriangle_mem.1.symm
  · change d.val.angle (firstInput hn) = normalizedTriangle.angle 1
    exact (d.property.2.2 (firstInput hn) rfl).trans (normalizedTriangle_mem.2.2 1 rfl).symm
  · change d.val.angle (Fin.last n) = normalizedTriangle.angle (Fin.last 2)
    exact d.property.2.1.trans normalizedTriangle_mem.2.1.symm

/-- Normalizing an already normalized stable disc fixes its entire closed disc. -/
theorem stableNormalizer_normalized_eqOn_id {n : ℕ} (hn : 2 ≤ n) (d : NormalizedDomain n) :
    EqOn (stableNormalizer hn d.val).toFun id closedDisc := by
  apply DiscAutomorphism.eqOn_id_of_fixed_triangle _ normalizedTriangle
  intro i
  calc
    (stableNormalizer hn d.val).toFun (normalizedTriangle.puncture i) =
        (stableNormalizer hn d.val).toFun (d.val.puncture (frameIndex hn i)) :=
      congrArg _ (frame_puncture_of_normalized hn d i).symm
    _ = (stableNormalizedDomain hn d.val).val.puncture (frameIndex hn i) := stableNormalizer_puncture _ _ _
    _ = normalizedTriangle.puncture i := normalized_frame_puncture _ _ _

theorem stableNormalizedDomain_of_normalized {n : ℕ} (hn : 2 ≤ n) (d : NormalizedDomain n) :
    stableNormalizedDomain hn d.val = d := by
  apply Subtype.ext
  apply domain_eq_of_punctures
  intro i
  rw [← stableNormalizer_puncture]
  exact stableNormalizer_normalized_eqOn_id hn d (sphere_subset_closedBall (d.val.puncture_mem_discBoundary i))

private theorem stableNormalizer_normalized_fderivWithin {n : ℕ} (hn : 2 ≤ n) (d : NormalizedDomain n)
    {z : ℂ} (hz : z ∈ closedDisc) :
    fderivWithin ℝ (stableNormalizer hn d.val).toFun closedDisc z = ContinuousLinearMap.id ℝ ℂ := by
  have hUnique : UniqueDiffOn ℝ closedDisc := by
    apply uniqueDiffOn_convex (convex_closedBall (0 : ℂ) (1 : ℝ))
    rw [interior_closedBall _ one_ne_zero]
    exact ⟨0, mem_ball_self one_pos⟩
  rw [fderivWithin_congr' (stableNormalizer_normalized_eqOn_id hn d) hz]
  exact (hasFDerivAt_id z).hasFDerivWithinAt.fderivWithin (hUnique _ hz)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ}

theorem descendStablePolygonData_normalized_form (hn : 2 ≤ n)
    (P : ∀ d : NormalizedDomain n, PolygonData d.val form) (d : NormalizedDomain n) {z : ℂ}
    (hz : z ∈ closedDisc) (x : M) (v : ℂ) :
    (descendStablePolygonData hn P d.val).hamiltonianForm z x v =
      (P d).hamiltonianForm z x v := by
  unfold descendStablePolygonData
  rw [PolygonData.pullback_form_apply, stableNormalizer_normalized_eqOn_id hn d hz,
    stableNormalizer_normalized_fderivWithin hn d hz, ContinuousLinearMap.id_apply]
  exact congrArg (fun e : NormalizedDomain n ↦ (P e).hamiltonianForm z x v) (stableNormalizedDomain_of_normalized hn d)

theorem descendStablePolygonData_normalized_structure (hn : 2 ≤ n)
    (P : ∀ d : NormalizedDomain n, PolygonData d.val form) (d : NormalizedDomain n) {z : ℂ}
    (hz : z ∈ closedDisc) :
    (descendStablePolygonData hn P d.val).complexStructure z = (P d).complexStructure z := by
  unfold descendStablePolygonData
  rw [PolygonData.pullback_complexStructure]
  rw [stableNormalizer_normalized_eqOn_id hn d hz]
  exact congrArg (fun e : NormalizedDomain n ↦ (P e).complexStructure z) (stableNormalizedDomain_of_normalized hn d)

theorem descendStablePolygonData_normalized_chart (hn : 2 ≤ n)
    (P : ∀ d : NormalizedDomain n, PolygonData d.val form) (d : NormalizedDomain n) (i : Fin (n + 1)) :
    EqOn ((descendStablePolygonData hn P d.val).endChart i).toFun ((P d).endChart i).toFun
      (endHalfStrip (decide (i = 0))) := by
  intro q hq
  let g := stableNormalizer hn d.val
  let e := stableNormalizedDomain hn d.val
  let z := ((P e).endChart i).toFun q
  have hz : z ∈ closedDisc := (((P e).endChart i).mapsTo_surface hq).1
  have hg : g.invFun z = z := by
    have h := congrArg g.invFun (stableNormalizer_normalized_eqOn_id hn d hz)
    rw [g.inverse.1 hz] at h
    exact h.symm
  unfold descendStablePolygonData
  rw [PolygonData.pullback_endChart_apply]
  change g.invFun z = _
  rw [hg]
  exact congrArg (fun e : NormalizedDomain n ↦ ((P e).endChart i).toFun q) (stableNormalizedDomain_of_normalized hn d)

end JainFirst.NativeInterface.V2
