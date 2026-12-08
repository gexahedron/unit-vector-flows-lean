module

public import JainFirst.Pairwise.NativeOrdinarySliceClosenessExteriorWeighted
import all JainFirst.Pairwise.OrdinaryStagePreglueEquation
import all JainFirst.NativeInterface.V2.Sobolev

/-! The exterior jet bound reads the unchanged original centre. This is
an equality of actual first jets on the open exterior, not merely an
equality of their values. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

open Floer Floer.V4 NativeInterface.V2 OrdinaryStagePreglue
open Unconditional.OrdinaryStage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => (ℝ × ℝ)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- An open-piece physical equality identifies the full closed-strip
weighted first jet, including both genuine boundary directions. -/
theorem stripJet_eq_of_eqOn_open_piece
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : ℝ) {f g : Point → E} {Ω : Set Point} (hΩ : IsOpen Ω)
    (hEq : EqOn f g (Floer.closedStrip ∩ Ω)) {z : Point}
    (hz : z ∈ Floer.closedStrip ∩ Ω) : stripJet β f z = stripJet β g z := by
  have hD : fderivWithin ℝ f Floer.closedStrip z = fderivWithin ℝ g Floer.closedStrip z := by
    calc
      _ = fderivWithin ℝ f (Floer.closedStrip ∩ Ω) z :=
        (fderivWithin_inter (hΩ.mem_nhds hz.2)).symm
      _ = fderivWithin ℝ g (Floer.closedStrip ∩ Ω) z := fderivWithin_congr' hEq hz
      _ = _ := fderivWithin_inter (hΩ.mem_nhds hz.2)
  simp only [stripJet,hEq hz,hD]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL}
  {stage : Finset E} {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  {R δ : ℝ}

local notation "ι" => sphereProductInclusion (Dart E)

/-- The left physical exterior displacement is exactly the original
restored-centre displacement in the original weighted first-jet norm. -/
theorem restored_left_difference_stripJet
    (B : RestoredPreglue G φ P u v R δ) (w : Strip (P.data stage) input output)
    {Ω : Set Point} (hΩ : IsOpen Ω) (hBand : ∀ z ∈ Ω, z.1 ≤ -1)
    (β : ℝ) {z : Point} (hz : z ∈ Floer.closedStrip ∩ Ω) :
    stripJet β (fun y ↦ ι (stripMap w.map y) - ι (stripMap B.map y)) z =
      stripJet β (fun y ↦ ι (stripMap w.map y) - ι (stripMap u.map (y+(R,0)))) z := by
  apply stripJet_eq_of_eqOn_open_piece β hΩ ?_ hz
  intro y hy
  dsimp only
  rw [(B.construction.physical G φ P).2.2.2.2.2.1 y hy.1 (hBand y hy.2)]

/-- The same exact weighted first-jet identity holds on the right
physical exterior of the retained preglue. -/
theorem restored_right_difference_stripJet
    (B : RestoredPreglue G φ P u v R δ) (w : Strip (P.data stage) input output)
    {Ω : Set Point} (hΩ : IsOpen Ω) (hBand : ∀ z ∈ Ω, 1 ≤ z.1)
    (β : ℝ) {z : Point} (hz : z ∈ Floer.closedStrip ∩ Ω) :
    stripJet β (fun y ↦ ι (stripMap w.map y) - ι (stripMap B.map y)) z =
      stripJet β (fun y ↦ ι (stripMap w.map y) - ι (stripMap v.map (y+(-R,0)))) z := by
  apply stripJet_eq_of_eqOn_open_piece β hΩ ?_ hz
  intro y hy
  dsimp only
  rw [(B.construction.physical G φ P).2.2.2.2.2.2.1 y hy.1 (hBand y hy.2)]
  simp [sub_eq_add_neg]

end JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

/-- info: 'JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.stripJet_eq_of_eqOn_open_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.stripJet_eq_of_eqOn_open_piece

/-- info: 'JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.restored_left_difference_stripJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.restored_left_difference_stripJet

/-- info: 'JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.restored_right_difference_stripJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.restored_right_difference_stripJet
