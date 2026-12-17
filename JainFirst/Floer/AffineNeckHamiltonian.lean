module

public import JainFirst.Floer.UnaryStripPerturbations
public import JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.Floer.UnaryStripCharts
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-!
The two marked points preserved by an actual affine splice give its
common transverse strip time and Hamiltonian one-form.
-/

public noncomputable section

open Complex Function Metric Set TauCeti
open scoped ContDiff

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

open Floer Floer.UnaryStrip

variable {p c : ℕ}

private def neckFlag (a : Fin p) : Fin 2 → Fin (p + 1) := ![0,a.succ]

private theorem strictMono_neckFlag (a : Fin p) : StrictMono (neckFlag a) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i
  exact a.succ_pos

/-- Keep the actual global output and the chosen input, in their original order. -/
def affineNeckDomain (d : Domain p) (a : Fin p) : PolygonDomain 1 where
  angle j := d.angle (neckFlag a j)
  angle_nonneg j := d.angle_nonneg (neckFlag a j)
  angle_lt j := d.angle_lt (neckFlag a j)
  ordered := d.ordered.comp (strictMono_neckFlag a)

@[simp] theorem affineNeckDomain_output (d : Domain p) (a : Fin p) :
    (affineNeckDomain d a).puncture 0 = d.puncture 0 := by
  unfold affineNeckDomain
  rfl

@[simp] theorem affineNeckDomain_input (d : Domain p) (a : Fin p) :
    (affineNeckDomain d a).puncture 1 = d.puncture a.succ := by
  unfold affineNeckDomain
  rfl

theorem surface_subset_affineNeck (d : Domain p) (a : Fin p) :
    d.surface ⊆ (affineNeckDomain d a).surface := by
  intro z hz
  refine ⟨hz.1, ?_⟩
  rintro ⟨i, hi⟩
  exact hz.2 ⟨neckFlag a i, hi⟩

/-- The actual relative child gauge, expressed in the original root disc. -/
def affineRelativeChildGauge (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) : DiscAutomorphism :=
  (childGauge d e a hc r hr).trans (outputFrame d).symm

theorem affineRelativeChildGauge_marks (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (i : Fin 2) :
    (affineRelativeChildGauge d e a hc r hr).toFun ((affineNeckDomain e ⟨0,hc⟩).puncture i) =
      (affineNeckDomain d a).puncture i := by
  let G := outputFrame d
  fin_cases i
  · change (affineRelativeChildGauge d e a hc r hr).toFun ((affineNeckDomain e ⟨0,hc⟩).puncture 0) =
      (affineNeckDomain d a).puncture 0
    simp only [affineNeckDomain_output]
    change G.invFun ((childGauge d e a hc r hr).toFun (e.puncture 0)) = d.puncture 0
    rw [childGauge_output, ← outputFrame_output d]
    exact G.inverse.1 (sphere_subset_closedBall (d.puncture_mem_discBoundary 0))
  · change (affineRelativeChildGauge d e a hc r hr).toFun ((affineNeckDomain e ⟨0,hc⟩).puncture 1) =
      (affineNeckDomain d a).puncture 1
    simp only [affineNeckDomain_input]
    change G.invFun ((childAffine d e a hc r hr).gauge.toFun
      ((outputFrame e).toFun (e.puncture (⟨0,hc⟩ : Fin c).succ))) = d.puncture a.succ
    rw [outputFrame_input, BoundaryAffine.gauge_real, childAffine_first, ← outputFrame_input]
    exact G.inverse.1 (sphere_subset_closedBall (d.puncture_mem_discBoundary a.succ))

theorem affineRelativeChildGauge_mapsTo_neck (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) :
    MapsTo (affineRelativeChildGauge d e a hc r hr).toFun
      (affineNeckDomain e ⟨0,hc⟩).surface (affineNeckDomain d a).surface :=
  (affineNeckDomain e ⟨0,hc⟩).mapsTo_surface_of_punctures _
    (affineRelativeChildGauge_marks d e a hc r hr)

def affineNeckTime (d : Domain p) (a : Fin p) : ℂ → ℝ := unaryTime (affineNeckDomain d a)

/-- The transverse coordinate is the imaginary part of the strip logarithm
centered at the actual affine node. -/
theorem affineNeckTime_coordinate (d : Domain p) (a : Fin p) (z : ℂ) :
    affineNeckTime d a z = (stripLog (outputHalfPlaneCoordinate d z - (finiteCoordinate d a : ℂ))).im := by
  have he : normalizedInput (affineNeckDomain d a) = realBoundaryPoint (finiteCoordinate d a) := by
    unfold normalizedInput
    rw [affineNeckDomain_input, affineNeckDomain_output, div_eq_mul_inv, mul_comm, ← DomainTree.outputFrame_toFun_eq,
      outputFrame_input]
  have hr : fromDisc (realBoundaryPoint (finiteCoordinate d a)) = (finiteCoordinate d a : ℂ) :=
    inverseCayley_cayley (z := (finiteCoordinate d a : ℂ)) (by rw [ofReal_im])
  unfold affineNeckTime unaryTime unaryStripCoordinate unaryUpperCoordinate
  rw [affineNeckDomain_output, he, hr, div_eq_mul_inv, mul_comm z, ← DomainTree.outputFrame_toFun_eq]
  rfl

theorem affineRelativeChildGauge_neckTime (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) {z : ℂ} (hz : z ∈ (affineNeckDomain e ⟨0,hc⟩).surface) :
    affineNeckTime d a ((affineRelativeChildGauge d e a hc r hr).toFun z) =
      affineNeckTime e ⟨0,hc⟩ z :=
  unaryTime_automorphism _ _ _ (affineRelativeChildGauge_marks d e a hc r hr) hz

/-- The actual transverse form for a prescribed pair Hamiltonian. -/
def affineNeckCovector {M : Type} (H : ℝ × M → ℝ) (d : Domain p) (a : Fin p) (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  H (affineNeckTime d a z,x) • fderiv ℝ (affineNeckTime d a) z

/-- The actual positive affine splice pulls back the root nodal one-form
to the child outgoing one-form on the two marked neck domains. -/
theorem affineRelativeChildGauge_neckForm {M : Type} (H : ℝ × M → ℝ)
    (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c) (r : ℝ) (hr : 0 < r)
    {z : ℂ} (hz : z ∈ (affineNeckDomain e ⟨0,hc⟩).surface) (w : ℂ) (x : M) :
    affineNeckCovector H d a ((affineRelativeChildGauge d e a hc r hr).toFun z) x
      (fderivWithin ℝ (affineRelativeChildGauge d e a hc r hr).toFun closedDisc z w) =
      affineNeckCovector H e ⟨0,hc⟩ z x w := by
  unfold affineNeckCovector
  rw [smul_apply, smul_apply,
    affineRelativeChildGauge_neckTime d e a hc r hr hz]
  change H _ • fderiv ℝ (unaryTime (affineNeckDomain d a)) _ _ =
    H _ • fderiv ℝ (unaryTime (affineNeckDomain e ⟨0,hc⟩)) _ _
  rw [unaryTime_differential_automorphism _ _ _ (affineRelativeChildGauge_marks d e a hc r hr) hz w]

end JainFirst.NativeInterface.V2.MarkedAffineSplice
