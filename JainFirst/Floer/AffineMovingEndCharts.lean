module

public import JainFirst.Floer.AffineSmoothEndRadii
public import JainFirst.Floer.QuadrilateralBaselineSmooth
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineEdgeRelative

/-! Joint smoothness of the actual prepared half-strips on moving marked bodies. -/

public noncomputable section

open Complex Set
open scoped ContDiff

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii

open Floer Floer.CayleyEnds

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {hn : 1 ≤ n} {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {d : B → Domain n} (R : ∀ p, AffineEndRadii (d p) hn)

/-- All original prepared end charts vary smoothly in the actual angles, their chosen radii,
and the complete closed half-strip coordinates. -/
theorem chart_family_contDiffOn (hd : ContDiff ℝ ∞ (fun p ↦ (d p).angle))
    (hInput : ∀ j, ContDiff ℝ ∞ (fun p ↦ (R p).input j))
    (hOutput : ContDiff ℝ ∞ (fun p ↦ (R p).output)) (i : Fin (n + 1)) :
    ContDiffOn ℝ ∞ (fun w : B × (ℝ × ℝ) ↦ ((R w.1).chart i).toFun w.2)
      (univ ×ˢ endHalfStrip (decide (i = 0))) := by
  have hc : ContDiff ℝ ∞ (fun p ↦ (R p).center i) := by
    cases i using Fin.cases with
    | zero =>
      change ContDiff ℝ ∞ (fun p ↦ finiteCoordinate (d p) ⟨0,hn⟩)
      exact contDiff_pi.mp (contDiff_finiteCoordinates hd) _
    | succ i =>
      change ContDiff ℝ ∞ (fun p ↦ finiteCoordinate (d p) i)
      exact contDiff_pi.mp (contDiff_finiteCoordinates hd) i
  have hr : ContDiff ℝ ∞ (fun p ↦ (R p).radius i) := by
    cases i using Fin.cases with
    | zero => exact hOutput
    | succ i => exact hInput i
  have hPhase : ContDiff ℝ ∞ (fun p ↦ (d p).puncture 0) :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp ((Complex.ofRealCLM.contDiff.comp (contDiff_pi.mp hd 0)).mul contDiff_const)
  have hPos : ∀ p ∈ (univ : Set B), 0 < (R p).radius i := fun p _ ↦ (R p).radius_pos i
  have hs := centeredStrip_family_contDiffOn (U := (univ : Set B))
    (c := fun p ↦ (R p).center i) (ρ := fun p ↦ (R p).radius i) hc.contDiffOn hr.contDiffOn
    hPos (decide (i = 0))
  refine ((hPhase.comp contDiff_fst).contDiffOn.mul hs).congr ?_
  intro w hw
  rw [(R w.1).chart_apply i hw.2.2]
  unfold strip
  rw [DomainTree.outputFrame_invFun_eq]
  rfl

/-- The clearance-comparable explicit radii select an actual smooth end family. -/
theorem smoothAffineEndRadii_chart_family_contDiffOn (hd : ContDiff ℝ ∞ (fun p ↦ (d p).angle))
    (i : Fin (n + 1)) :
    ContDiffOn ℝ ∞ (fun w : B × (ℝ × ℝ) ↦ ((smoothAffineEndRadii (d w.1) hn).chart i).toFun w.2)
      (univ ×ˢ endHalfStrip (decide (i = 0))) :=
  chart_family_contDiffOn _ hd
    (fun j ↦ contDiff_iff_contDiffAt.mpr fun _ ↦ smoothAffineEndRadii_input_contDiffAt hn hd.contDiffAt j)
    (contDiff_iff_contDiffAt.mpr fun _ ↦ smoothAffineEndRadii_output_contDiffAt hn hd.contDiffAt) i

end JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii

