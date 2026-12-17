module

public import JainFirst.Floer.UnaryStripFullChart
public import JainFirst.Floer.UnaryStripBoundaryLabels
public import JainFirst.NativeInterface.V2.AffineDomainTransportCoordinates
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.Floer.UnaryStripTransport
import all JainFirst.Floer.UnaryStripCharts
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.Floer.StableStripEdges
import all JainFirst.NativeInterface.V2.AffineRealMarkSides
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts

/-! The original unary chart sends its two finite edges to the original
ordered marked sides. -/

public noncomputable section

open Complex Function Set TauCeti

namespace JainFirst.Floer.UnaryStrip

open NativeInterface.V2 NativeInterface.V2.MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

private theorem unary_outputHalfPlane_eq (d : PolygonDomain 1) (z : ℂ) :
    outputHalfPlaneCoordinate d z = fromDisc (z / d.puncture 0) := by
  rw [outputHalfPlaneCoordinate, DomainTree.outputFrame_toFun_eq,
    div_eq_mul_inv, mul_comm (d.puncture 0)⁻¹]
  rfl

private theorem unary_mark_coordinate (d : PolygonDomain 1) :
    fromDisc (normalizedInput d) = (finiteCoordinate d 0 : ℂ) := by
  have h := AffineEndRadii.framed_finite_mark (d := d) (0 : Fin 1)
  rw [unary_outputHalfPlane_eq] at h
  exact h

private theorem unaryFullStripChart_outputHalfPlane (d : PolygonDomain 1)
    {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    outputHalfPlaneCoordinate d (unaryFullStripChart d p) =
      stripExp p.1 p.2 + (finiteCoordinate d 0 : ℂ) := by
  have h := unaryUpperCoordinate_chart d hp
  rw [unary_outputHalfPlane_eq, ← unary_mark_coordinate d]
  exact sub_eq_iff_eq_add.mp h

private theorem mem_side_of_outputHalfPlane_coordinate (d : PolygonDomain 1)
    {z : ℂ} (hz : z ∈ d.surface) {i : Fin 2} {r : ℝ}
    (h : outputHalfPlaneCoordinate d z = (r : ℂ)) (hr : r ∈ (realBoundaryMarks d).interval i) :
    z ∈ d.side i := by
  have hm : (r : ℂ) ∈ outputHalfPlaneCoordinate d '' d.side i := by
    rw [outputHalfPlane_image_side]
    exact mem_image_of_mem _ hr
  obtain ⟨w, hw, he⟩ := hm
  have hwz : w = z := (outputHalfPlane_bijOn d).injOn (d.side_subset_surface i hw) hz
    (he.trans h.symm)
  rwa [← hwz]

/-- The lower edge precedes the input and the upper edge precedes the output. -/
theorem unaryFullStripChart_sides (d : PolygonDomain 1) (s : ℝ) :
    unaryFullStripChart d (s, 0) ∈ d.side 1 ∧ unaryFullStripChart d (s, 1) ∈ d.side 0 := by
  let r := finiteCoordinate d 0
  let ρ := Real.exp (-Real.pi * s)
  have hρ : 0 < ρ := Real.exp_pos _
  have hp₀ : (s, (0 : ℝ)) ∈ closedStrip := ⟨le_rfl, zero_le_one⟩
  have hp₁ : (s, (1 : ℝ)) ∈ closedStrip := ⟨zero_le_one, le_rfl⟩
  have h₀ := unaryFullStripChart_outputHalfPlane d hp₀
  have h₁ := unaryFullStripChart_outputHalfPlane d hp₁
  rw [StableStrip.stripExp_edge_zero] at h₀
  rw [StableStrip.stripExp_edge_one] at h₁
  constructor
  · apply mem_side_of_outputHalfPlane_coordinate d
      ((unaryFullStripChart_bijOn d).mapsTo hp₀) (r := r - ρ)
    · simpa only [r, ρ, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_neg,
        sub_eq_add_neg, add_comm] using h₀
    · change r - ρ < r
      linarith
  · apply mem_side_of_outputHalfPlane_coordinate d
      ((unaryFullStripChart_bijOn d).mapsTo hp₁) (r := r + ρ)
    · simpa only [r, ρ, Complex.ofReal_add, add_comm] using h₁
    · change r < r + ρ
      linarith

end JainFirst.Floer.UnaryStrip
