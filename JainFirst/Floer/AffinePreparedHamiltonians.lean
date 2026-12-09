module

public import JainFirst.Floer.AffineAnchoredEndCharts
public import JainFirst.Floer.PolygonDataTransport
import JainFirst.Floer.CenteredCayleyTime
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.Floer.AffineNeckHamiltonian
import all JainFirst.Floer.UnaryStripPerturbations
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-!
The affine output frame gives one outgoing Hamiltonian on the entire
component. Disjoint caps replace it by the prescribed incoming Hamiltonians.
-/

public noncomputable section

open Complex Function Metric Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii

open Floer Floer.UnaryStrip Floer.CayleyEnds

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

private def capBump : ContDiffBump (0 : ℂ) := ⟨1, 2, by norm_num, by norm_num⟩

/-- A smooth cutoff which is one in the input cap and zero outside its double. -/
def cap (i : Fin n) (z : ℂ) : ℝ :=
  capBump ((R.input i)⁻¹ • (outputHalfPlaneCoordinate d z - (finiteCoordinate d i : ℂ)))

private theorem norm_capCoordinate (i : Fin n) (z : ℂ) :
    ‖(R.input i)⁻¹ • (outputHalfPlaneCoordinate d z - (finiteCoordinate d i : ℂ))‖ =
      ‖outputHalfPlaneCoordinate d z - (finiteCoordinate d i : ℂ)‖ / R.input i := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (R.input_pos i)), div_eq_inv_mul]

theorem cap_one (i : Fin n) {z : ℂ}
    (hz : ‖outputHalfPlaneCoordinate d z - (finiteCoordinate d i : ℂ)‖ ≤ R.input i) :
    R.cap i z = 1 := by
  apply capBump.one_of_mem_closedBall
  rw [mem_closedBall_zero_iff, R.norm_capCoordinate, div_le_iff₀ (R.input_pos i)]
  change _ ≤ (1 : ℝ) * R.input i
  simpa only [one_mul] using hz

theorem cap_zero (i : Fin n) {z : ℂ}
    (hz : 2 * R.input i ≤ ‖outputHalfPlaneCoordinate d z - (finiteCoordinate d i : ℂ)‖) :
    R.cap i z = 0 := by
  apply capBump.zero_of_le_dist
  rw [dist_zero_right, R.norm_capCoordinate, le_div_iff₀ (R.input_pos i)]
  exact hz

theorem cap_contDiffAt (i : Fin n) {z : ℂ} (hz : z ∈ d.surface) :
    ContDiffAt ℝ ∞ (R.cap i) z := by
  have hW := contDiffAt_outputHalfPlaneCoordinate (d := fun _ : ℂ ↦ d)
    (z := id) contDiffAt_const contDiffAt_id hz
  exact capBump.contDiffAt.comp z ((hW.sub contDiffAt_const).const_smul (R.input i)⁻¹)

private def endReference (hn : 1 ≤ n) (i : Fin (n + 1)) : Fin n := Fin.cases ⟨0,hn⟩ id i

private theorem finiteCoordinate_endReference (i : Fin (n + 1)) :
    finiteCoordinate d (endReference hn i) = R.center i := by
  cases i using Fin.cases <;> rfl

/-- The one-form before evaluating in either real coordinate direction. -/
def preparedForm (P : Fin (n + 1) → StripData form) (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  let B := affineNeckCovector (P 0).hamiltonian d ⟨0,hn⟩ z x
  B + ∑ i, R.cap i z • (affineNeckCovector (P i.succ).hamiltonian d i z x - B)

private theorem neckCovector_smooth (P : StripData form) (i : Fin n) (v : ℂ) :
    ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞
      (fun q : ℂ × M ↦ affineNeckCovector P.hamiltonian d i q.1 q.2 v) (d.surface ×ˢ univ) := by
  have h := (hamiltonianCoefficient_smooth P (affineNeckDomain d i) v).mono
    (prod_mono (surface_subset_affineNeck d i) subset_rfl)
  exact h.congr fun q _ ↦ by
    rw [hamiltonianCoefficient, affineNeckCovector, smul_apply, smul_eq_mul, affineNeckTime]
    exact mul_comm _ _

theorem preparedForm_smooth (P : Fin (n + 1) → StripData form) (v : ℂ) :
    ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞
      (fun q : ℂ × M ↦ R.preparedForm P q.1 q.2 v) (d.surface ×ˢ univ) := by
  have hB := neckCovector_smooth (d := d) (P 0) (⟨0,hn⟩ : Fin n) v
  simp only [preparedForm, add_apply, sum_apply, smul_apply, sub_apply, smul_eq_mul]
  refine hB.add (contMDiffOn_finsetSum fun i _ ↦ ?_)
  have hCap : ContDiffOn ℝ ∞ (R.cap i) d.surface := fun z hz ↦ (R.cap_contDiffAt i hz).contDiffWithinAt
  have hMap : MapsTo (Prod.fst : ℂ × M → ℂ) (d.surface ×ˢ univ) d.surface := fun _ h ↦ h.1
  have hFst : ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ, ℂ) ∞ (Prod.fst : ℂ × M → ℂ) (d.surface ×ˢ univ) :=
    contMDiffOn_fst
  have h := hCap.contMDiffOn.comp hFst hMap
  exact h.mul ((neckCovector_smooth (d := d) (P i.succ) i v).sub hB)

theorem preparedForm_input (P : Fin (n + 1) → StripData form) (i : Fin n) {z : ℂ} (x : M)
    (hz : ‖outputHalfPlaneCoordinate d z - (finiteCoordinate d i : ℂ)‖ ≤ R.input i) :
    R.preparedForm P z x = affineNeckCovector (P i.succ).hamiltonian d i z x := by
  let w := outputHalfPlaneCoordinate d z
  have hzero (j : Fin n) (hj : j ≠ i) : R.cap j z = 0 := by
    have h := norm_add_le ((finiteCoordinate d i : ℂ) - w) (w - (finiteCoordinate d j : ℂ))
    rw [sub_add_sub_cancel, norm_sub_rev (finiteCoordinate d i : ℂ) w] at h
    exact R.cap_zero j (by linarith [R.input_separated i j hj.symm, R.input_pos i])
  unfold preparedForm
  dsimp only
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [hzero j hj, zero_smul])
    (fun h ↦ (h (Finset.mem_univ _)).elim), R.cap_one i hz, one_smul]
  abel

theorem preparedForm_exterior (P : Fin (n + 1) → StripData form) {z : ℂ} (x : M)
    (hz : ∀ i, 2 * R.input i ≤ ‖outputHalfPlaneCoordinate d z - (finiteCoordinate d i : ℂ)‖) :
    R.preparedForm P z x = affineNeckCovector (P 0).hamiltonian d ⟨0,hn⟩ z x := by
  have hzero (i : Fin n) := R.cap_zero i (hz i)
  simp [preparedForm, hzero]

/-- Actual prepared component data with the given common target structure. -/
def polygonData (P : Fin (n + 1) → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) : PolygonData d form where
  hamiltonianReal z x := R.preparedForm P z x 1
  hamiltonianImag z x := R.preparedForm P z x Complex.I
  smoothReal := R.preparedForm_smooth P 1
  smoothImag := R.preparedForm_smooth P Complex.I
  complexStructure _ := J
  smoothStructure := J.toEndomorphism.contMDiff.comp_contMDiffOn contMDiffOn_snd
  compatible _ _ := hJ
  endChart := R.chart
  separatedEnds := R.chart_separated

@[simp] theorem polygonData_endChart (P : Fin (n + 1) → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (i : Fin (n + 1)) :
    (R.polygonData P J hJ).endChart i = R.chart i := by unfold polygonData; rfl

@[simp] theorem polygonData_complexStructure (P : Fin (n + 1) → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (z : ℂ) :
    (R.polygonData P J hJ).complexStructure z = J := by unfold polygonData; rfl

theorem polygonData_form (P : Fin (n + 1) → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (z : ℂ) (x : M) :
    (R.polygonData P J hJ).hamiltonianForm z x = R.preparedForm P z x := by
  ext v
  let A := R.preparedForm P z x
  have hv : v.re • (1 : ℂ) + v.im • Complex.I = v := by
    apply Complex.ext <;> simp [Complex.real_smul]
  rw [PolygonData.hamiltonianForm_apply]
  change v.re * A 1 + v.im * A Complex.I = A v
  calc
    _ = A (v.re • (1 : ℂ) + v.im • Complex.I) := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    _ = _ := congrArg A hv

private theorem time_on_chart (i : Fin (n + 1)) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    affineNeckTime d (endReference hn i) ((R.chart i).toFun p) = p.2 := by
  rw [affineNeckTime_coordinate, R.chart_apply i hp, R.finiteCoordinate_endReference i, outputHalfPlaneCoordinate,
    R.strip_frame i hp]
  exact centeredTime_centeredStrip (R.center i) (R.radius_pos i) hp

private theorem preparedForm_on_chart (P : Fin (n + 1) → StripData form) (i : Fin (n + 1))
    {p : ℝ × ℝ} (hp : p ∈ endHalfStrip (decide (i = 0))) (x : M) :
    R.preparedForm P ((R.chart i).toFun p) x =
      affineNeckCovector (P i).hamiltonian d (endReference hn i) ((R.chart i).toFun p) x := by
  rw [R.chart_apply i hp.2]
  cases i using Fin.cases with
  | zero =>
    refine R.preparedForm_exterior P x (fun j ↦ ?_)
    let w := outputHalfPlaneCoordinate d (R.strip 0 p)
    have h := norm_add_le (w - (finiteCoordinate d j : ℂ))
      ((finiteCoordinate d j : ℂ) - (affineOutputAnchor d hn : ℂ))
    rw [sub_add_sub_cancel] at h
    linarith [R.output_displacement hp, R.output_wide j]
  | succ j => exact R.preparedForm_input P j x (R.input_displacement j hp)

/-- On every closed half-strip the actual form is the prescribed `H(t) dt`. -/
theorem polygonData_matchesEnds (P : Fin (n + 1) → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (i : Fin (n + 1))
    {p : ℝ × ℝ} (hp : p ∈ endHalfStrip (decide (i = 0))) (x : M) (v : ℝ × ℝ) :
    let D := R.polygonData P J hJ
    let A := D.endChart i
    D.hamiltonianForm (A.toFun p) x
      (fderivWithin ℝ A.toFun (endHalfStrip (decide (i = 0))) p v) = v.2 * (P i).hamiltonian (p.2, x) := by
  dsimp only
  rw [polygonData_endChart, polygonData_form, R.preparedForm_on_chart P i hp x]
  have hd := fderivWithin_pullback_time (affineNeckDomain d (endReference hn i)) hp
    ((R.chart i).smooth p hp) (uniqueDiffOn_endHalfStrip _)
    (surface_subset_affineNeck d _ ((R.chart i).mapsTo_surface hp))
    (fun q hq ↦ R.time_on_chart i hq.2) v
  have hT := R.time_on_chart i hp.2
  rw [affineNeckCovector, smul_apply, hT]
  exact (congrArg (fun t : ℝ ↦ (P i).hamiltonian (p.2, x) * t) hd).trans (mul_comm _ _)

end JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii
