module

public import JainFirst.Floer.ConsecutiveBlockFloerGeometry
public import JainFirst.Floer.AffineHarmonicNormalization
import all JainFirst.Floer.ConsecutiveBlockFloerGeometry
import all JainFirst.Floer.ConsecutiveBlockPolygonData
import all JainFirst.Floer.AffineHarmonicNormalization
import all JainFirst.Floer.AffineMarkedHamiltonianProfiles
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.Floer.PolygonDataTransport
import all JainFirst.Floer.StablePerturbationDescent

/-! The selected block geometry reads back as the direct fields in each actual representative. -/

public noncomputable section

open Complex Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M}

variable {n : ℕ} (d : PolygonDomain n) (hn : 2 ≤ n)
  (P : O → O → StripData form) (X : Fin (n+1) → O)
  (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)

local notation "F" => blockStablePolygonData P J hJ hn X d
local notation "R" => harmonicAffineEndRadii d hn

theorem blockStablePolygonData_form {z : ℂ} (hz : z ∈ d.surface) (x : M) :
    (F).hamiltonianForm z x = blockHamiltonianForm P X d z x := by
  ext v
  rw [blockStablePolygonData,descendStablePolygonData,PolygonData.pullback_form_apply,
    blockNormalizedPolygonData,blockPolygonData_form]
  exact congrArg (fun K : ℂ →L[ℝ] ℝ ↦ K v) (blockHamiltonianForm_stableNormalizer_pullback P X d hn hz x)

theorem blockStablePolygonData_structure {z : ℂ} (hz : z ∈ d.surface) :
    (F).complexStructure z = blockStructure P X hJ d z := by
  rw [blockStablePolygonData,descendStablePolygonData,PolygonData.pullback_complexStructure,
    blockNormalizedPolygonData,blockPolygonData_structure]
  exact blockStructure_stableNormalizer P X hJ d hn hz

theorem blockStablePolygonData_chart (i : Fin (n+1)) {q : ℝ × ℝ} (hq : q ∈ closedStrip) :
    ((F).endChart i).toFun q = ((R).chart i).toFun q := by
  rw [blockStablePolygonData,descendStablePolygonData,PolygonData.pullback_endChart_apply,
    blockNormalizedPolygonData,blockPolygonData_chart,← stableNormalizer_harmonicChart d hn i hq]
  apply (stableNormalizer hn d).inverse.1
  rw [(R).chart_apply i hq]
  exact (outputFrame d).mapsTo_closed_inv (CayleyEnds.centeredStrip_closed_ne_one _ ((R).radius_pos i) hq).1

theorem blockStablePolygonData_hamiltonianPlateaus : (R).HamiltonianPlateaus (F) (pathStripData P X) where
  input i {z} hz hCap x := (blockStablePolygonData_form d hn P X J hJ hz x).trans
    ((blockPolygonData_form P X hJ d hn z x).symm.trans
      ((blockPolygonData_hamiltonianPlateaus P X hJ d hn).input i hz hCap x))
  output {z} hz hExterior x := (blockStablePolygonData_form d hn P X J hJ hz x).trans
    ((blockPolygonData_form P X hJ d hn z x).symm.trans
      ((blockPolygonData_hamiltonianPlateaus P X hJ d hn).output hz hExterior x))

theorem blockStablePolygonData_structurePlateaus : (R).StructurePlateaus (F) (pathStripData P X) where
  input i {z} hz hCap := (blockStablePolygonData_structure d hn P X J hJ (z := z) hz).trans
    ((blockPolygonData_structurePlateaus P X hJ d hn).input i hz hCap)
  output {z} hz hExterior := (blockStablePolygonData_structure d hn P X J hJ (z := z) hz).trans
    ((blockPolygonData_structurePlateaus P X hJ d hn).output hz hExterior)

variable (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2)

local notation "DGeom" => blockFloerGeometry P J hJ degree

include hn in
theorem blockFloerGeometry_form {z : ℂ} (hz : z ∈ d.surface) (x : M) :
    ((DGeom).polygonData n X d).hamiltonianForm z x = blockHamiltonianForm P X d z x := by
  rw [blockFloerGeometry_stable P J hJ degree hn]
  exact blockStablePolygonData_form d hn P X J hJ hz x

include hn in
theorem blockFloerGeometry_structure {z : ℂ} (hz : z ∈ d.surface) :
    ((DGeom).polygonData n X d).complexStructure z = blockStructure P X hJ d z := by
  rw [blockFloerGeometry_stable P J hJ degree hn]
  exact blockStablePolygonData_structure d hn P X J hJ hz

theorem blockFloerGeometry_chart (i : Fin (n+1)) {q : ℝ × ℝ} (hq : q ∈ closedStrip) :
    (((DGeom).polygonData n X d).endChart i).toFun q = ((R).chart i).toFun q := by
  rw [blockFloerGeometry_stable P J hJ degree hn]
  exact blockStablePolygonData_chart d hn P X J hJ i hq

end JainFirst.NativeInterface.V2
