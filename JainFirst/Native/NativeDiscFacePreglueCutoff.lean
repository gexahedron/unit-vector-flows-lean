module

public import JainFirst.Native.NativeDiscFacePreglueDomain
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import JainFirst.Floer.StripDomain
import Mathlib.Tactic

/-!
# One actual cutoff and the two oriented boundary insertion coordinates

The cutoff is constructed once, equals one on the radius `1/8` disc and
vanishes outside radius `1/4`. The lower coordinate is `(s-node)+it`; the
upper coordinate is `-(s-node)+i(1-t)`, which preserves complex orientation.
The node is retained as a parameter. No coordinate or cutoff is selected
again when the scale changes.
-/

@[expose] public noncomputable section

open Complex Metric Set
open scoped ContDiff

namespace JainFirst.NativeDiscFacePreglue

set_option autoImplicit false

/-- The fixed physical insertion cutoff. -/
def insertionBump : ContDiffBump (0 : ℂ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- Its real-valued smooth function. -/
def insertionCutoff (z : ℂ) : ℝ := insertionBump z

theorem insertionCutoff_nonneg (z : ℂ) : 0 ≤ insertionCutoff z :=
  insertionBump.nonneg

theorem insertionCutoff_le_one (z : ℂ) : insertionCutoff z ≤ 1 :=
  insertionBump.le_one

theorem insertionCutoff_one {z : ℂ} (hz : ‖z‖ ≤ 1 / 8) : insertionCutoff z = 1 := by
  apply insertionBump.one_of_mem_closedBall
  simpa only [Metric.mem_closedBall, dist_zero_right, insertionBump] using hz

@[simp] theorem insertionCutoff_zero : insertionCutoff 0 = 1 :=
  insertionCutoff_one (by norm_num)

theorem insertionCutoff_pos_zero : 0 < insertionCutoff 0 := by
  rw [insertionCutoff_zero]
  exact zero_lt_one

theorem insertionCutoff_eq_zero {z : ℂ} (hz : 1 / 4 ≤ ‖z‖) : insertionCutoff z = 0 := by
  apply insertionBump.zero_of_le_dist
  simpa only [dist_zero_right, insertionBump] using hz

theorem insertionCutoff_contDiff : ContDiff ℝ ∞ insertionCutoff :=
  insertionBump.contDiff

/-- Oriented physical coordinate at the original boundary node. -/
def sideCoordinate (upper : Bool) (node : ℝ) (p : ℝ × ℝ) : ℂ :=
  if upper then ((-(p.1 - node) : ℝ) : ℂ) + ((1 - p.2 : ℝ) : ℂ) * Complex.I
  else ((p.1 - node : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I

theorem sideCoordinate_re (upper : Bool) (node : ℝ) (p : ℝ × ℝ) :
    (sideCoordinate upper node p).re = if upper then -(p.1 - node) else p.1 - node := by
  cases upper <;> simp [sideCoordinate]

theorem sideCoordinate_im (upper : Bool) (node : ℝ) (p : ℝ × ℝ) :
    (sideCoordinate upper node p).im = if upper then 1 - p.2 else p.2 := by
  cases upper <;> simp [sideCoordinate]

theorem sideCoordinate_contDiff (upper : Bool) (node : ℝ) :
    ContDiff ℝ ∞ (sideCoordinate upper node) := by
  cases upper
  · exact (Complex.ofRealCLM.contDiff.comp (contDiff_fst.sub contDiff_const)).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  · exact (Complex.ofRealCLM.contDiff.comp (contDiff_fst.sub contDiff_const).neg).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_snd)).mul contDiff_const)

theorem sideCoordinate_mem_halfPlane (upper : Bool) (node : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ Floer.closedStrip) : sideCoordinate upper node p ∈ upperHalfPlane := by
  change 0 ≤ (sideCoordinate upper node p).im
  rw [sideCoordinate_im]
  cases upper
  · exact hp.1
  · simpa only [Bool.true_eq_false, ↓reduceIte] using sub_nonneg.mpr hp.2

theorem abs_longitudinal_le_norm_sideCoordinate (upper : Bool) (node : ℝ) (p : ℝ × ℝ) :
    |p.1 - node| ≤ ‖sideCoordinate upper node p‖ := by
  have h := Complex.abs_re_le_norm (sideCoordinate upper node p)
  rw [sideCoordinate_re] at h
  cases upper <;> simpa [abs_sub_comm] using h

theorem insertionCutoff_sideCoordinate_eq_zero_of_far (upper : Bool) (node : ℝ)
    {p : ℝ × ℝ} (hp : 1 / 4 ≤ |p.1 - node|) :
    insertionCutoff (sideCoordinate upper node p) = 0 :=
  insertionCutoff_eq_zero (hp.trans (abs_longitudinal_le_norm_sideCoordinate upper node p))

/-- The attaching side has zero imaginary coordinate. -/
theorem sideCoordinate_attach_im (upper : Bool) (node s : ℝ) :
    (sideCoordinate upper node (s, if upper then 1 else 0)).im = 0 := by
  cases upper <;> simp [sideCoordinate_im]

/-- The other boundary is outside the actual cutoff. -/
theorem insertionCutoff_opposite_edge (upper : Bool) (node s : ℝ) :
    insertionCutoff (sideCoordinate upper node (s, if upper then 0 else 1)) = 0 := by
  apply insertionCutoff_eq_zero
  have h := Complex.abs_im_le_norm (sideCoordinate upper node (s, if upper then 0 else 1))
  have hi : |(sideCoordinate upper node (s, if upper then 0 else 1)).im| = 1 := by
    cases upper <;> simp [sideCoordinate_im]
  rw [hi] at h
  exact (by norm_num : (1 : ℝ) / 4 ≤ 1).trans h

/-- The actual map from the closed physical strip to the closed disc. -/
def discCoordinate (upper : Bool) (node ε : ℝ) (p : ℝ × ℝ) : ℂ :=
  cutoffCayley insertionCutoff ε (sideCoordinate upper node p)

theorem discCoordinate_norm_le_one (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    {p : ℝ × ℝ} (hp : p ∈ Floer.closedStrip) : ‖discCoordinate upper node ε p‖ ≤ 1 :=
  cutoffCayley_norm_le_one insertionCutoff insertionCutoff_nonneg insertionCutoff_pos_zero hε
    (sideCoordinate_mem_halfPlane upper node hp)

theorem discCoordinate_attach_norm (upper : Bool) (node s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ‖discCoordinate upper node ε (s, if upper then 1 else 0)‖ = 1 :=
  cutoffCayley_norm_eq_one_of_im_eq_zero insertionCutoff insertionCutoff_nonneg
    insertionCutoff_pos_zero hε (sideCoordinate_attach_im upper node s)

theorem discCoordinate_opposite_edge (upper : Bool) (node ε s : ℝ) :
    discCoordinate upper node ε (s, if upper then 0 else 1) = 1 :=
  cutoffCayley_eq_one_of_cutoff_eq_zero insertionCutoff insertionCutoff_pos_zero ε
    (insertionCutoff_opposite_edge upper node s)

theorem discCoordinate_eq_one_of_far (upper : Bool) (node ε : ℝ) {p : ℝ × ℝ}
    (hp : 1 / 4 ≤ |p.1 - node|) : discCoordinate upper node ε p = 1 :=
  cutoffCayley_eq_one_of_cutoff_eq_zero insertionCutoff insertionCutoff_pos_zero ε
    (insertionCutoff_sideCoordinate_eq_zero_of_far upper node hp)

theorem discCoordinate_contDiffOn (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ ∞ (discCoordinate upper node ε) Floer.closedStrip :=
  (contDiffOn_cutoffCayley insertionCutoff insertionCutoff_nonneg insertionCutoff_pos_zero hε
    insertionCutoff_contDiff.contDiffOn).comp (sideCoordinate_contDiff upper node).contDiffOn
      (fun _ hp ↦ sideCoordinate_mem_halfPlane upper node hp)

/-- The physical point which reads the original disc at scale `ε`. -/
def rescaledPoint (upper : Bool) (node ε : ℝ) (z : ℂ) : ℝ × ℝ :=
  if upper then (node - ε * z.re, 1 - ε * z.im) else (node + ε * z.re, ε * z.im)

theorem sideCoordinate_rescaledPoint (upper : Bool) (node ε : ℝ) (z : ℂ) :
    sideCoordinate upper node (rescaledPoint upper node ε z) = (ε : ℂ) * z := by
  apply Complex.ext <;> cases upper <;>
    simp [sideCoordinate, rescaledPoint]

/-- On its core the very same map reads the original Cayley disc exactly. -/
theorem discCoordinate_rescaled_core (upper : Bool) (node : ℝ) {ε : ℝ} (hε : 0 < ε)
    (z : ℂ) (hcore : ‖(ε : ℂ) * z‖ ≤ 1 / 8) :
    discCoordinate upper node ε (rescaledPoint upper node ε z) = standardCayley z := by
  unfold discCoordinate
  rw [sideCoordinate_rescaledPoint]
  exact cutoffCayley_rescale_core insertionCutoff hε z (insertionCutoff_one hcore)

end JainFirst.NativeDiscFacePreglue
