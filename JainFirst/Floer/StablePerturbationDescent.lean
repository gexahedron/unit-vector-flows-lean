module

public import JainFirst.Floer.PolygonDataTransport
public import JainFirst.Floer.StableMarkedRigidity
import JainFirst.NativeInterface.V2.ComponentLabels

/-!
# Descent from normalized stable marked domains

The chosen perturbation on a normalized representative pulls back to each
marked disc. The normalizer relation identifies the actual one-forms, target
structures and selected end charts under each marked change of coordinates.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

open Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ}

/-- Pull the chosen normalized perturbation back to the original marked disc. -/
def descendStablePolygonData (hn : 2 ≤ n) (P : ∀ a : NormalizedDomain n, PolygonData a.val form)
    (d : Domain n) : PolygonData d form :=
  (P (stableNormalizedDomain hn d)).pullback (stableNormalizer hn d) (stableNormalizer_puncture hn d)

/-- Exact naturality of the descended Hamiltonian form and target structure on the closed disc. -/
theorem descendStablePolygonData_equivariant (hn : 2 ≤ n)
    (P : ∀ a : NormalizedDomain n, PolygonData a.val form) (d e : Domain n)
    (f : DiscAutomorphism) (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i)
    {z : ℂ} (hz : z ∈ closedDisc) (x : M) :
    (∀ v : ℂ, (descendStablePolygonData hn P e).hamiltonianForm (f.toFun z) x
      (fderivWithin ℝ f.toFun closedDisc z v) =
        (descendStablePolygonData hn P d).hamiltonianForm z x v) ∧
    (descendStablePolygonData hn P e).complexStructure (f.toFun z) =
      (descendStablePolygonData hn P d).complexStructure z := by
  obtain ⟨hnormal, hcomp⟩ := stableNormalization_equivariant hn d e f hf
  let a := stableNormalizer hn d
  let b := stableNormalizer hn e
  have hw : b.toFun (f.toFun z) = a.toFun z := hcomp hz
  have hDf := fderivWithin_congr' (𝕜 := ℝ) hcomp hz
  rw [f.fderivWithin_closedDisc_comp b hz] at hDf
  have hV (v : ℂ) : fderivWithin ℝ b.toFun closedDisc (f.toFun z)
      (fderivWithin ℝ f.toFun closedDisc z v) = fderivWithin ℝ a.toFun closedDisc z v :=
    congrArg (fun A : ℂ →L[ℝ] ℂ ↦ A v) hDf
  refine ⟨fun v ↦ ?_, ?_⟩
  · simp only [descendStablePolygonData, PolygonData.pullback_form_apply]
    rw [← hnormal, show (stableNormalizer hn e).toFun (f.toFun z) =
      (stableNormalizer hn d).toFun z from hw, hV v]
  · simp only [descendStablePolygonData, PolygonData.pullback_complexStructure]
    rw [← hnormal, show (stableNormalizer hn e).toFun (f.toFun z) =
      (stableNormalizer hn d).toFun z from hw]

/-- Interior naturality with the derivative used in `V2.PositiveAutEquivariance`. -/
theorem descendStablePolygonData_equivariant_interior (hn : 2 ≤ n)
    (P : ∀ a : NormalizedDomain n, PolygonData a.val form) (d e : Domain n)
    (f : DiscAutomorphism) (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i)
    {z : ℂ} (hz : z ∈ openDisc) (x : M) :
    (∀ v : ℂ,
      let w := fderiv ℝ f.toFun z v
      w.re * (descendStablePolygonData hn P e).hamiltonianReal (f.toFun z) x +
        w.im * (descendStablePolygonData hn P e).hamiltonianImag (f.toFun z) x =
      v.re * (descendStablePolygonData hn P d).hamiltonianReal z x +
        v.im * (descendStablePolygonData hn P d).hamiltonianImag z x) ∧
    ((descendStablePolygonData hn P e).complexStructure (f.toFun z)).toEndomorphism x =
      ((descendStablePolygonData hn P d).complexStructure z).toEndomorphism x := by
  have hclosed : closedDisc ∈ 𝓝 z :=
    mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
  obtain ⟨hH, hJ⟩ := descendStablePolygonData_equivariant hn P d e f hf
    (ball_subset_closedBall hz) x
  refine ⟨?_, congrArg (fun J : SmoothAlmostComplexStructure I M ↦ J.toEndomorphism x) hJ⟩
  simpa only [PolygonData.hamiltonianForm_apply, fderivWithin_of_mem_nhds hclosed] using hH

/-- The transported end charts are exactly equivariant on their closed half-strips. -/
theorem descendStablePolygonData_endChart_equivariant (hn : 2 ≤ n)
    (P : ∀ a : NormalizedDomain n, PolygonData a.val form) (d e : Domain n)
    (f : DiscAutomorphism) (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i)
    (i : Fin (n + 1)) {p : ℝ × ℝ} (hp : p ∈ endHalfStrip (decide (i = 0))) :
    f.toFun (((descendStablePolygonData hn P d).endChart i).toFun p) =
      ((descendStablePolygonData hn P e).endChart i).toFun p := by
  obtain ⟨hnormal, hcomp⟩ := stableNormalization_equivariant hn d e f hf
  let a := stableNormalizer hn d
  let b := stableNormalizer hn e
  let c := (P (stableNormalizedDomain hn d)).endChart i
  have hw : c.toFun p ∈ closedDisc := (c.mapsTo_surface hp).1
  have hx : a.invFun (c.toFun p) ∈ closedDisc := a.mapsTo_closed_inv hw
  have heq : b.toFun (f.toFun (a.invFun (c.toFun p))) = c.toFun p :=
    (hcomp hx).trans (a.inverse.2 hw)
  have hconj := congrArg b.invFun heq
  rw [b.inverse.1 (f.mapsTo_closed hx)] at hconj
  simp only [descendStablePolygonData, PolygonData.pullback_endChart_apply]
  rw [← hnormal]
  exact hconj

/-- Descent preserves both prescribed quantities in the selected end coordinates. -/
theorem descendStablePolygonData_endChart_data (hn : 2 ≤ n)
    (P : ∀ a : NormalizedDomain n, PolygonData a.val form) (d : Domain n)
    (i : Fin (n + 1)) {p : ℝ × ℝ} (hp : p ∈ endHalfStrip (decide (i = 0))) (x : M) :
    let Q := descendStablePolygonData hn P d
    let N := P (stableNormalizedDomain hn d)
    let U := endHalfStrip (decide (i = 0))
    (∀ v : ℝ × ℝ, Q.hamiltonianForm ((Q.endChart i).toFun p) x
      (fderivWithin ℝ (Q.endChart i).toFun U p v) =
      N.hamiltonianForm ((N.endChart i).toFun p) x (fderivWithin ℝ (N.endChart i).toFun U p v)) ∧
    Q.complexStructure ((Q.endChart i).toFun p) = N.complexStructure ((N.endChart i).toFun p) := by
  unfold descendStablePolygonData
  exact ⟨fun v ↦ PolygonData.pullback_endChart_form _ _ (stableNormalizer_puncture hn d) i hp v x,
    PolygonData.pullback_endChart_structure _ _ (stableNormalizer_puncture hn d) i hp⟩

/-- Descent preserves the zero tangential Hamiltonian restriction on the labelled sides. -/
theorem descendStablePolygonData_zeroBoundary (hn : 2 ≤ n)
    (P : ∀ a : NormalizedDomain n, PolygonData a.val form)
    (hP : ∀ (a : NormalizedDomain n) (i : Fin (n + 1)) (w : ℂ), w ∈ a.val.side i →
      ∀ x : M, (P a).hamiltonianForm w x (Complex.I * w) = 0)
    (d : Domain n) (i : Fin (n + 1)) {z : ℂ} (hz : z ∈ d.side i) (x : M) :
    (Complex.I * z).re * (descendStablePolygonData hn P d).hamiltonianReal z x +
      (Complex.I * z).im * (descendStablePolygonData hn P d).hamiltonianImag z x = 0 := by
  rw [← PolygonData.hamiltonianForm_apply]
  unfold descendStablePolygonData
  refine PolygonData.pullback_zeroBoundary _ _ (stableNormalizer_puncture hn d)
    ?_ (hP (stableNormalizedDomain hn d)) i hz x
  intro j w hw
  rw [← stableNormalizer_image_side hn d j]
  exact ⟨w, hw, rfl⟩

end JainFirst.NativeInterface.V2
