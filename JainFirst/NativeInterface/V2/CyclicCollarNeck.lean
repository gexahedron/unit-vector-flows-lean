module

public import JainFirst.NativeInterface.V2.CyclicCollarEdges
import all JainFirst.NativeInterface.V2.CyclicCollarEnds
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.StableExtraction3Automorphisms
import all JainFirst.Floer.UnaryStripCharts

/-! An actual Möbius sewing identifies the selected cyclic ends by a length translation. -/

open Complex Function Metric Set TauCeti

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.UnaryStrip

set_option backward.isDefEq.respectTransparency false

private theorem frame_ne_one {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3))
    {z : ℂ} (hz : z ∈ closedDisc) (hne : z ≠ d.puncture i) : (cyclicCollarGauge d i).toFun z ≠ 1 := by
  let G := cyclicCollarGauge d i
  have hmark : G.toFun (d.puncture i) = 1 := cyclicCollarGauge_marks d i 0
  exact fun he ↦ hne (G.inverse.1.injOn hz (sphere_subset_closedBall (d.puncture_mem_discBoundary i))
    (he.trans hmark.symm))

theorem cyclicCollarCoordinate_injOn {n : ℕ} (d : PolygonDomain (n + 2)) (i : Fin (n + 3)) :
    InjOn (cyclicCollarCoordinate d i) (closedDisc \ {d.puncture i}) := by
  intro z hz w hw he
  let G := cyclicCollarGauge d i
  have hz' : z ≠ d.puncture i := fun h ↦ hz.2 (mem_singleton_iff.mpr h)
  have hw' : w ≠ d.puncture i := fun h ↦ hw.2 (mem_singleton_iff.mpr h)
  have hzU : inverseCayley (G.toFun z) = cyclicCollarCoordinate d i z := cyclicCollarGauge_coordinate d i hz.1 hz'
  have hwU : inverseCayley (G.toFun w) = cyclicCollarCoordinate d i w := cyclicCollarGauge_coordinate d i hw.1 hw'
  have hc := congrArg cayley (hzU.trans (he.trans hwU.symm))
  rw [cayley_inverseCayley (frame_ne_one d i hz.1 hz'), cayley_inverseCayley (frame_ne_one d i hw.1 hw')] at hc
  exact G.inverse.1.injOn hz.1 hw.1 hc

private def inverseDilation (s : ℝ) (hs : 0 < s) : BoundaryAffine := ⟨s⁻¹, inv_pos.mpr hs, 0⟩

/-- The biholomorphism for the cyclic input-output neck at physical parameter `s`. -/
def cyclicCollarSewingGauge {n m : ℕ} (root : PolygonDomain (n + 2)) (i : Fin (n + 3))
    (child : PolygonDomain (m + 2)) (s : ℝ) (hs : 0 < s) : DiscAutomorphism :=
  ((cyclicCollarGauge child 0).trans (StableExtraction.rotationDisc (-1) (by simp))).trans
    ((inverseDilation s hs).gauge.trans (cyclicCollarGauge root i).symm)

/-- The true relative gauge satisfies the reciprocal Cayley plumbing relation. -/
theorem cyclicCollarSewingGauge_coordinate {n m : ℕ}
    (root : PolygonDomain (n + 2)) (i : Fin (n + 3)) (child : PolygonDomain (m + 2))
    (s : ℝ) (hs : 0 < s) {z : ℂ} (hz : z ∈ closedDisc) (hz₀ : z ≠ child.puncture 0)
    (hW : cyclicCollarCoordinate child 0 z ≠ 0) :
    let w := (cyclicCollarSewingGauge root i child s hs).toFun z
    w ≠ root.puncture i ∧
      cyclicCollarCoordinate root i w = -((s : ℂ) * cyclicCollarCoordinate child 0 z)⁻¹ := by
  let G := cyclicCollarGauge root i
  let H := cyclicCollarGauge child 0
  let F := inverseDilation s hs
  let v := H.toFun z
  let u := F.gauge.toFun (-v)
  have hv : v ∈ closedDisc := H.mapsTo_closed hz
  have hvneg : -v ∈ closedDisc := by
    simpa only [StableExtraction.rotationDisc, neg_one_mul] using
      (StableExtraction.rotationDisc (-1) (by simp)).mapsTo_closed hv
  have he : inverseCayley v = cyclicCollarCoordinate child 0 z := cyclicCollarGauge_coordinate child 0 hz hz₀
  have hneg : -v ≠ 1 := by
    intro h
    have hv' := neg_eq_iff_eq_neg.mp h
    rw [hv'] at he
    exact hW (he.symm.trans (by simp [inverseCayley]))
  have hIm := inverseCayley_im_nonneg hvneg hneg
  have hIm' : 0 ≤ ((s⁻¹ : ℝ) * (inverseCayley (-v)).im) := mul_nonneg F.scale_pos.le hIm
  have hupper : 0 ≤ (((s⁻¹ : ℝ) : ℂ) * inverseCayley (-v)).im := by
    simpa only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] using hIm'
  have hformula : u = cayley (((s⁻¹ : ℝ) : ℂ) * inverseCayley (-v)) := by
    have h := F.gauge_cayley hIm
    rw [cayley_inverseCayley hneg] at h
    simpa only [u, F, inverseDilation, ofReal_zero, add_zero] using h
  have hscaled : inverseCayley u = ((s⁻¹ : ℝ) : ℂ) * inverseCayley (-v) := by
    rw [hformula, inverseCayley_cayley hupper]
  have hclosed : G.invFun u ∈ closedDisc := G.mapsTo_closed_inv (F.gauge.mapsTo_closed hvneg)
  have hu : u ≠ 1 := by
    intro h
    exact (bijOn_sub_I_div_add_I_im_nonneg.mapsTo hupper).2 (mem_singleton_iff.mpr (hformula.symm.trans h))
  have hmark : G.toFun (root.puncture i) = 1 := cyclicCollarGauge_marks root i 0
  have hroot : G.invFun u ≠ root.puncture i := fun h ↦ hu
    ((G.inverse.2 (F.gauge.mapsTo_closed hvneg)).symm.trans ((congrArg G.toFun h).trans hmark))
  have hroot' : inverseCayley (G.toFun (G.invFun u)) = cyclicCollarCoordinate root i (G.invFun u) :=
    cyclicCollarGauge_coordinate root i hclosed hroot
  rw [G.inverse.2 (F.gauge.mapsTo_closed hvneg), hscaled] at hroot'
  have htotal : (cyclicCollarSewingGauge root i child s hs).toFun z = G.invFun u := by
    change G.invFun (F.gauge.toFun ((-1) * v)) = _
    rw [neg_one_mul]
  dsimp only
  rw [htotal]
  refine ⟨hroot, hroot'.symm.trans ?_⟩
  rw [inverseCayley_neg, he, ofReal_inv]
  field_simp [Complex.ofReal_ne_zero.mpr hs.ne', hW]

/-- Length translation from the chosen child output to the chosen root input. -/
def cyclicCollarNeckShift (s : ℝ) : ℝ := -Real.log s / Real.pi - 2

theorem cyclicCollarNeckShift_pos {s : ℝ} (hs : 0 < s) (hsmall : s < Real.exp (-2 * Real.pi)) :
    0 < cyclicCollarNeckShift s := by
  have h := Real.log_lt_log hs hsmall
  rw [Real.log_exp] at h
  unfold cyclicCollarNeckShift
  apply sub_pos.mpr
  exact (lt_div_iff₀ Real.pi_pos).2 (by linarith)

/-- On their common strip band the two actual end charts differ by length alone. -/
theorem cyclicCollarSewingGauge_endChart {n m : ℕ} (root : PolygonDomain (n + 2))
    (i : Fin (n + 3)) (hi : i ≠ 0) (child : PolygonDomain (m + 2))
    (s : ℝ) (hs : 0 < s) {q : ℝ × ℝ} (hq : q ∈ endHalfStrip true)
    (hq' : 0 ≤ q.1 + cyclicCollarNeckShift s) :
    (cyclicCollarSewingGauge root i child s hs).toFun ((cyclicEndChart child 0).toFun q) =
      (cyclicEndChart root i).toFun (q.1 + cyclicCollarNeckShift s, q.2) := by
  let p := (q.1 + cyclicCollarNeckShift s, q.2)
  have hp : p ∈ endHalfStrip (decide (i = 0)) := by
    rw [show decide (i = 0) = false by simp [hi]]
    exact ⟨hq', hq.2⟩
  let A := cyclicEndChart child 0
  let B := cyclicEndChart root i
  let z := A.toFun q
  let g := cyclicCollarSewingGauge root i child s hs
  have hz : z ∈ child.surface := A.mapsTo_surface hq
  have hzc : z ≠ child.puncture 0 := fun he ↦ hz.2 ⟨0, he.symm⟩
  have hC : cyclicCollarCoordinate child 0 z = stripExp (q.1 - 1) q.2 := by
    have h := cyclicEndChart_coordinate_apply child 0 hq
    rw [ite_eq_left (show (0 : Fin (m + 3)) = 0 from rfl)] at h
    exact h
  have hW : cyclicCollarCoordinate child 0 z ≠ 0 := hC.symm ▸ stripExp_ne_zero _ _
  have hrelation := cyclicCollarSewingGauge_coordinate root i child s hs hz.1 hzc hW
  have hB : B.toFun p ∈ root.surface := B.mapsTo_surface hp
  apply cyclicCollarCoordinate_injOn root i
  · exact ⟨g.mapsTo_closed hz.1, fun h ↦ hrelation.1 (mem_singleton_iff.mp h)⟩
  · exact ⟨hB.1, fun h ↦ hB.2 ⟨i, (mem_singleton_iff.mp h).symm⟩⟩
  change cyclicCollarCoordinate root i (g.toFun z) = cyclicCollarCoordinate root i (B.toFun p)
  rw [hrelation.2, hC, cyclicEndChart_coordinate_apply root i hp, ite_eq_right hi]
  rw [show p.1 + 1 = q.1 - 1 + (-Real.log s / Real.pi) by dsimp [p, cyclicCollarNeckShift]; ring,
    stripExp_translate hs]

end JainFirst.NativeInterface.V2
