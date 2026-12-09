module

public import JainFirst.Unconditional.Extraction.EnergyArea.CappedEndCoordinates
public import JainFirst.Unconditional.Polygon.Spec.SelectedPair
public import JainFirst.Floer.V4.PolygonCharts.AffineEndInverse
public import JainFirst.Floer.UnaryStripFullChart
public import JainFirst.Floer.ConsecutiveBlockMarkedReadback
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Floer.UnaryStripPerturbations

/-! Closed strip coordinates at the ends of the selected polygons. -/

public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.Extraction.EnergyArea

open Floer NativeInterface.V2 NativeInterface.V2.MarkedAffineSplice

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private def unaryClosedEndCoordinates (d : PolygonDomain 1) (i : Fin 2) :
    ClosedEndCoordinates (UnaryStrip.unaryEndChart d i) where
  toFun w := ((UnaryStrip.unaryStripCoordinate d w).1 - UnaryStrip.endOffset i,
    (UnaryStrip.unaryStripCoordinate d w).2)
  smooth w hw := (((UnaryStrip.unaryStripCoordinate_contDiffAt d hw).fst).sub
    contDiffAt_const).prodMk ((UnaryStrip.unaryStripCoordinate_contDiffAt d hw).snd)
  mem_closedStrip w hw := UnaryStrip.unaryStripCoordinate_mem d hw
  toFun_chart q hq := by
    rw [UnaryStrip.unaryEndChart_apply, UnaryStrip.canonicalEndChart_apply]
    change ((UnaryStrip.unaryStripCoordinate d
      (UnaryStrip.unaryFullStripChart d (q.1 + UnaryStrip.endOffset i, q.2))).1 -
        UnaryStrip.endOffset i, (UnaryStrip.unaryStripCoordinate d
          (UnaryStrip.unaryFullStripChart d (q.1 + UnaryStrip.endOffset i, q.2))).2) = q
    rw [UnaryStrip.unaryStripCoordinate_chart d (show (q.1 + UnaryStrip.endOffset i, q.2) ∈
      closedStrip from hq.2)]
    exact Prod.ext (add_sub_cancel_right _ _) rfl
  chart_toFun w hw _ := by
    rw [UnaryStrip.unaryEndChart_apply, UnaryStrip.canonicalEndChart_apply]
    change UnaryStrip.unaryFullStripChart d
      ((UnaryStrip.unaryStripCoordinate d w).1 - UnaryStrip.endOffset i +
        UnaryStrip.endOffset i, (UnaryStrip.unaryStripCoordinate d w).2) = w
    rw [sub_add_cancel]
    exact UnaryStrip.unaryStripChart_coordinate d hw

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option Floer.V2.Label
local notation "D" => Polygon.selectedGeometry G φ

/-- At arity one the selected perturbation reads the corresponding full strip datum. -/
theorem selectedPolygonData_unary (a : Λ) (X : Fin 2 → Label) (d : PolygonDomain 1) :
    (D a).polygonData 1 X d = UnaryStrip.polygonData (Polygon.selectedPair G φ (X 0) (X 1)) d := by
  rw [Polygon.selectedGeometry_eq, blockSeedParameterGeometry]
  change (blockSeedFamilyFloerGeometry _ _ _).polygonData 1 X d = _
  rw [blockSeedFamilyFloerGeometry_small _ _ _ (by decide : 1 < 2)]
  exact blockFloerGeometry_unary _ _ _ _ X d

/-- The selected charts are the transported full strip in arity one and the harmonic affine
charts in every stable arity. Their actual inverses are smooth up to both boundary sides. -/
def selectedClosedEndCoordinates (a : Λ) {n : ℕ} (hn : 0 < n) (X : Fin (n + 1) → Label)
    (d : PolygonDomain n) (i : Fin (n + 1)) :
    ClosedEndCoordinates (((D a).polygonData n X d).endChart i) := by
  by_cases hu : n = 1
  · subst n
    rw [selectedPolygonData_unary G φ a X d]
    exact unaryClosedEndCoordinates d i
  · have hs : 2 ≤ n := by omega
    let R := harmonicAffineEndRadii d hs
    have hchart {q : ℝ × ℝ} (hq : q ∈ closedStrip) :
        (((D a).polygonData n X d).endChart i).toFun q = (R.chart i).toFun q := by
      rw [Polygon.selectedGeometry_eq, blockSeedParameterGeometry, blockSeedFamilyFloerGeometry_chart]
      exact blockFloerGeometry_chart d hs _ X _ _ _ i hq
    exact
      { toFun := R.chartCoordinate i
        smooth := fun _ hw ↦ R.chartCoordinate_contDiffAt i hw
        mem_closedStrip := fun _ hw ↦ R.chartCoordinate_mem_closedStrip i hw
        toFun_chart := fun q hq ↦ (congrArg (R.chartCoordinate i) (hchart hq.2)).trans
          (R.chartCoordinate_chart i hq.2)
        chart_toFun := fun _ hw hq ↦ (hchart hq.2).trans (R.chart_chartCoordinate i hw) }

end JainFirst.Unconditional.Extraction.EnergyArea
