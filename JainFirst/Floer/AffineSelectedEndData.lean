module

public import JainFirst.Floer.AffineHamiltonianPlateaus
public import JainFirst.Floer.AffineStructurePlateaus
import all JainFirst.Floer.AffinePreparedHamiltonians
import all JainFirst.Floer.AffinePreparedPairStructures
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.Floer.UnaryStripPerturbations

/-! Actual full end data for arbitrary fields with the selected affine plateaus. -/

open Complex Set TauCeti
open scoped ContDiff Manifold

public noncomputable section

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii

open Floer Floer.UnaryStrip

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : Domain n} {hn : 1 ≤ n}
  (R : AffineEndRadii d hn) (D : PolygonData d form)

/-- Select the actual full charts of the prescribed radii on the polygon. -/
def selectEndCharts : PolygonData d form :=
  { D with endChart := R.chart, separatedEnds := R.chart_separated }

@[simp] theorem selectEndCharts_chart (i : Fin (n+1)) : (R.selectEndCharts D).endChart i = R.chart i := by
  unfold selectEndCharts
  rfl

@[simp] theorem selectEndCharts_structure (z : ℂ) : (R.selectEndCharts D).complexStructure z = D.complexStructure z := by
  unfold selectEndCharts
  rfl

@[simp] theorem selectEndCharts_form (z : ℂ) (x : M) : (R.selectEndCharts D).hamiltonianForm z x = D.hamiltonianForm z x := by
  ext v
  rw [PolygonData.hamiltonianForm_apply, PolygonData.hamiltonianForm_apply]
  unfold selectEndCharts
  rfl

/-- The prescribed structure on a full plateau is the exact pair path in strip time. -/
theorem structurePlateaus_matches_chart (P : Fin (n+1) → StripData form) (hD : R.StructurePlateaus D P)
    (i : Fin (n+1)) {p : ℝ × ℝ} (hp : p ∈ endHalfStrip (decide (i = 0))) :
    D.complexStructure ((R.chart i).toFun p) = (P i).complexStructure.freezeSmooth p.2 := by
  have hSurf := (R.chart i).mapsTo_surface hp
  have hTime := R.time_on_chart i hp.2
  cases i using Fin.cases with
  | zero =>
    change affineNeckTime d ⟨0,hn⟩ ((R.chart 0).toFun p) = p.2 at hTime
    have hEx : R.output ≤ ‖outputHalfPlaneCoordinate d ((R.chart 0).toFun p) - (affineOutputAnchor d hn : ℂ)‖ := by
      rw [R.chart_apply 0 hp.2]
      exact R.output_displacement hp
    rw [hD.output hSurf hEx, hTime]
  | succ i =>
    change affineNeckTime d i ((R.chart i.succ).toFun p) = p.2 at hTime
    have hCap : ‖outputHalfPlaneCoordinate d ((R.chart i.succ).toFun p) - (finiteCoordinate d i : ℂ)‖ ≤ R.input i := by
      rw [R.chart_apply i.succ hp.2]
      exact R.input_displacement i (by simpa only [i.succ_ne_zero,decide_false] using hp)
    rw [hD.input i hSurf hCap, hTime]

/-- The reselected polygon satisfies both literal pair end equations on the entire closed half-strip. -/
theorem selectEndCharts_matchesEnds (P : Fin (n+1) → StripData form)
    (hH : R.HamiltonianPlateaus D P) (hJ : R.StructurePlateaus D P)
    (i : Fin (n+1)) {p : ℝ × ℝ} (hp : p ∈ endHalfStrip (decide (i = 0))) (x : M) :
    let F := R.selectEndCharts D
    let A := F.endChart i
    let S := endHalfStrip (decide (i = 0))
    (∀ v : ℝ × ℝ, F.hamiltonianForm (A.toFun p) x (fderivWithin ℝ A.toFun S p v) =
      v.2 * (P i).hamiltonian (p.2,x)) ∧
    (F.complexStructure (A.toFun p)).toEndomorphism x = (P i).complexStructure.tangentEndomorphism (p.2,x) := by
  dsimp only
  simp only [selectEndCharts_chart,selectEndCharts_structure,selectEndCharts_form]
  refine ⟨fun v ↦ R.hamiltonianPlateaus_matches_chart D P hH i hp x v, ?_⟩
  rw [R.structurePlateaus_matches_chart D P hJ i hp, freezeSmooth_endomorphism]

end JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii

