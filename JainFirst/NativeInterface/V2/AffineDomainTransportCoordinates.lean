module

public import JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
public import JainFirst.NativeInterface.V2.AffineRealMarkSides
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-! The actual punctured closed disc in finite upper-half-plane coordinates. -/

open Complex Function Metric Set TauCeti
open scoped ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

open Floer DomainTree

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ}

/-- The marked finite half-plane contains the boundary away from its finite marks. -/
def puncturedUpperPlane (d : Domain n) : Set ℂ :=
  {w | 0 ≤ w.im ∧ ∀ i : Fin n, w ≠ (finiteCoordinate d i : ℂ)}

/-- Unframe the finite upper-plane coordinate in the original marked disc. -/
def fromOutputHalfPlane (d : Domain n) (w : ℂ) : ℂ := (outputFrame d).invFun (cayley w)

theorem outputHalfPlane_mapsTo (d : Domain n) :
    MapsTo (outputHalfPlaneCoordinate d) d.surface (puncturedUpperPlane d) :=
  fun _ hz ↦ ⟨outputHalfPlaneCoordinate_im_nonneg d hz, outputHalfPlaneCoordinate_ne_mark d hz⟩

theorem fromOutputHalfPlane_left (d : Domain n) {z : ℂ} (hz : z ∈ d.surface) :
    fromOutputHalfPlane d (outputHalfPlaneCoordinate d z) = z := by
  rw [fromOutputHalfPlane, outputHalfPlaneCoordinate, cayley_inverseCayley (outputFrame_on_surface hz).2]
  exact (outputFrame d).inverse.1 hz.1

theorem fromOutputHalfPlane_right (d : Domain n) {w : ℂ} (hw : 0 ≤ w.im) :
    outputHalfPlaneCoordinate d (fromOutputHalfPlane d w) = w := by
  have hC : cayley w ∈ closedDisc := (bijOn_sub_I_div_add_I_im_nonneg.mapsTo hw).1
  rw [outputHalfPlaneCoordinate, fromOutputHalfPlane, (outputFrame d).inverse.2 hC]
  exact inverseCayley_cayley hw

theorem fromOutputHalfPlane_mapsTo (d : Domain n) :
    MapsTo (fromOutputHalfPlane d) (puncturedUpperPlane d) d.surface := by
  intro w hw
  have hC : cayley w ∈ closedDisc ∧ cayley w ≠ 1 := bijOn_sub_I_div_add_I_im_nonneg.mapsTo hw.1
  have hF : (outputFrame d).toFun (fromOutputHalfPlane d w) = cayley w :=
    (outputFrame d).inverse.2 hC.1
  refine ⟨(outputFrame d).mapsTo_closed_inv hC.1, ?_⟩
  rintro ⟨i,hi⟩
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i,rfl⟩
  · rw [← hi, outputFrame_output] at hF
    exact hC.2 hF.symm
  · have he := fromOutputHalfPlane_right d hw.1
    rw [← hi, AffineEndRadii.framed_finite_mark] at he
    exact hw.2 i he.symm

theorem outputHalfPlane_bijOn (d : Domain n) :
    BijOn (outputHalfPlaneCoordinate d) d.surface (puncturedUpperPlane d) :=
  ⟨outputHalfPlane_mapsTo d, (fun _ hz _ hu hz' ↦
    (fromOutputHalfPlane_left d hz).symm.trans ((congrArg (fromOutputHalfPlane d) hz').trans
      (fromOutputHalfPlane_left d hu))), fun w hw ↦
    ⟨fromOutputHalfPlane d w, fromOutputHalfPlane_mapsTo d hw, fromOutputHalfPlane_right d hw.1⟩⟩

/-- The open sides in these coordinates are the exact ordered real intervals. -/
theorem outputHalfPlane_image_side (d : Domain (n+1)) (i : Fin (n+2)) :
    outputHalfPlaneCoordinate d '' d.side i = Complex.ofReal '' (realBoundaryMarks d).interval i := by
  have h : (fun x : ℝ ↦ inverseCayley (realBoundaryPoint x)) = Complex.ofReal := by
    funext x
    change inverseCayley (cayley (x : ℂ)) = (x : ℂ)
    exact inverseCayley_cayley (by simp)
  calc
    _ = inverseCayley '' ((outputFrame d).toFun '' d.side i) :=
      (image_image inverseCayley (outputFrame d).toFun (d.side i)).symm
    _ = inverseCayley '' (realBoundaryPoint '' (realBoundaryMarks d).interval i) := by
      rw [outputFrame_side_eq_image d i]
    _ = _ := by
      rw [image_image inverseCayley realBoundaryPoint, h]

/-- The inverse finite coordinate formula is jointly smooth at every point of the closed half-plane. -/
theorem contDiffAt_fromOutputHalfPlane {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : E → Domain n} {w : E → ℂ} {x : E}
    (hd : ContDiffAt ℝ ∞ (fun u ↦ (d u).angle) x) (hw : ContDiffAt ℝ ∞ w x)
    (h : 0 ≤ (w x).im) : ContDiffAt ℝ ∞ (fun u ↦ fromOutputHalfPlane (d u) (w u)) x := by
  have hθ : ContDiffAt ℝ ∞ (fun u ↦ (d u).angle 0) x := contDiffAt_pi.mp hd 0
  have hphase : ContDiffAt ℝ ∞ (fun u ↦ (d u).puncture 0) x :=
    (Complex.contDiff_exp (𝕜 := ℝ)).contDiffAt.comp x
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp x hθ).mul contDiffAt_const)
  simp only [fromOutputHalfPlane, outputFrame_invFun_eq]
  exact hphase.mul ((contDiffAt_cayley (add_I_ne_zero_of_im_nonneg h)).comp x hw)

end JainFirst.NativeInterface.V2.MarkedAffineSplice
