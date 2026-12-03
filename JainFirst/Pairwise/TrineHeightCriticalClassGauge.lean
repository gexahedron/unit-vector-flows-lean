module

public import JainFirst.Pairwise.TrineHeightCriticalClassShellSource
public import JainFirst.ChordFlowConcentrationDensity
public import JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.StripCompactnessRescaling

/-!
# The actual homogeneous gauge on the critical source sequence

The inverse Hamiltonian flow gives the original homogeneous strip on
the same indices. Its complex density is literally unchanged. Uniform
continuity of the time map transports the proved small shell images;
no derivative bound or neck estimate for the gauged maps is supplied.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient.TrineHeightCriticalBoundaryProfile

open Floer Floer.V4 StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local notation "hω" => isSymplectic_trineProductForm
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  {u : ℕ → Strip D input output} (P : TrineHeightCriticalBoundaryProfile u)

/-- The literal inverse-flow gauge of the retained source sequence. -/
def homogeneousSource (n : ℕ) :
    Strip (chordFlowStraightenedData D hω)
      (chordFlowStraightenedChord hω input) (chordFlowStraightenedChord hω output) :=
  chordFlowStraightenedStrip hω (P.shiftedSource n)

theorem homogeneousSource_complexDensity (n : ℕ) :
    (P.homogeneousSource n).complexDensity = (P.shiftedSource n).complexDensity :=
  chordFlowStraightenedStrip_complexDensity hω (P.shiftedSource n)

theorem homogeneousSource_energy (n : ℕ) : (P.homogeneousSource n).energy = 2 * Real.pi :=
  (chordFlowStraightenedStrip_energy hω (P.shiftedSource n)).trans (P.shiftedSource_energy n)

/-- The gauge is the actual inverse time map at each original source point. -/
theorem homogeneousSource_complexMap (n : ℕ) {z : ℂ} (hz : z ∈ complexStrip) :
    (P.homogeneousSource n).complexMap z =
      chordFlow D z.im 0 ((P.shiftedSource n).complexMap z) := by
  have h := congrArg (chordFlow D z.im 0)
    (chordFlowStraightenedStrip_complexMap_recover hω (P.shiftedSource n) hz)
  rw [chordFlow_trans D ambientForm_nondegenerate, chordFlow_self] at h
  exact h

/-- The same fixed physical bubble windows leave small source energy
after straightening, with the original scale and index unchanged. -/
theorem homogeneousSource_small_fixed_exterior {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource trineSpatialInclusion
      upper P.point (2 * Real.pi)) {η : ℝ} (hη : 0 < η) :
    ∃ R > 0, ∀ᶠ n in atTop, ∀ S : Set ℂ, S ⊆ (w.fixedFootprint R n)ᶜ →
      (∫ z in S, (P.homogeneousSource (w.sub n)).complexDensity z) < η := by
  simpa only [P.homogeneousSource_complexDensity] using
    P.physicalFirstBubble_small_fixed_exterior w hη

/-- Uniform continuity of the actual inverse flow carries all physical
shell estimates to the homogeneous equation on the same sequence. -/
theorem homogeneousSource_shell_image_small {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource trineSpatialInclusion
      upper P.point (2 * Real.pi))
    (d : HolomorphicDisc I₃ (if upper then globalEquators else globalTrine)
      (D.complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hd : w.component = Sum.inr d) {η : ℝ} (hη : 0 < η) :
    ∃ b > 0, b ≤ 1 / 2 ∧ ∃ R > 0, ∀ᶠ n in atTop,
      ∀ r ∈ Icc (2 * w.scale n * R) b,
      ∀ x ∈ {z : ℂ | 0 ≤ z.im ∧ 2 * w.scale n * R ≤ ‖z‖ ∧ ‖z‖ ≤ b},
        r / 2 ≤ ‖x‖ → ‖x‖ ≤ r →
      ∀ y ∈ {z : ℂ | 0 ≤ z.im ∧ 2 * w.scale n * R ≤ ‖z‖ ∧ ‖z‖ ≤ b},
        r / 2 ≤ ‖y‖ → ‖y‖ ≤ r →
        dist ((P.homogeneousSource (w.sub n)).complexMap (boundaryAffine upper (w.center n).re 1 x))
          ((P.homogeneousSource (w.sub n)).complexMap (boundaryAffine upper (w.center n).re 1 y)) < η := by
  let F : ChordInterval × TrineProduct → TrineProduct := fun q ↦ chordFlow D q.1 0 q.2
  have hF : Continuous F := (chordFlow_contMDiff D ambientForm_nondegenerate).continuous.comp
    (((continuous_subtype_val.comp continuous_fst).prodMk continuous_const).prodMk continuous_snd)
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous hF) η hη
  obtain ⟨b₀, hb₀, hbhalf, R, hR, hShell⟩ := P.physicalFirstDisc_shell_image_small w d hd hδ
  let b := min b₀ (δ / 4)
  have hb : 0 < b := lt_min hb₀ (by positivity)
  have hbb₀ : b ≤ b₀ := min_le_left _ _
  have hbδ : b ≤ δ / 4 := min_le_right _ _
  refine ⟨b, hb, hbb₀.trans hbhalf, R, hR,
    hShell.mono fun n hn r hr x hx hxr hxr' y hy hyr hyr' ↦ ?_⟩
  let g := boundaryAffine upper (w.center n).re 1
  have hmap (z : ℂ) (hz : 0 ≤ z.im) (hzb : ‖z‖ ≤ b) : g z ∈ complexStrip :=
    boundaryAffine_mem_strip upper (w.center n).re (R := 1) zero_le_one (by norm_num)
      ⟨hz, mem_closedBall_zero_iff.2 (show ‖z‖ ≤ (1 : ℝ) by linarith [hbhalf])⟩
  have hxmap := hmap x hx.1 hx.2.2
  have hymap := hmap y hy.1 hy.2.2
  let tx : ChordInterval := ⟨(g x).im, hxmap⟩
  let ty : ChordInterval := ⟨(g y).im, hymap⟩
  have htime : dist tx ty < δ := by
    change |(g x).im - (g y).im| < δ
    have hxim : |x.im| ≤ b := (abs_im_le_norm x).trans hx.2.2
    have hyim : |y.im| ≤ b := (abs_im_le_norm y).trans hy.2.2
    have hxy : |x.im - y.im| ≤ 2 * b :=
      (abs_sub _ _).trans (by linarith)
    have heq : |(g x).im - (g y).im| = |x.im - y.im| := by
      cases upper
      · simp [g, boundaryAffine]
      · simp only [g, boundaryAffine, ↓reduceIte, Complex.sub_im, Complex.add_im,
          Complex.ofReal_im, Complex.I_im, Complex.ofReal_one, one_mul, zero_add]
        rw [show 1 - x.im - (1 - y.im) = -(x.im - y.im) by ring, abs_neg]
    rw [heq]
    linarith
  have hphysical := hn r ⟨hr.1, hr.2.trans hbb₀⟩
    x ⟨hx.1, hx.2.1, hx.2.2.trans hbb₀⟩ hxr hxr'
    y ⟨hy.1, hy.2.1, hy.2.2.trans hbb₀⟩ hyr hyr'
  have hpair : dist (tx, (P.shiftedSource (w.sub n)).complexMap (g x))
      (ty, (P.shiftedSource (w.sub n)).complexMap (g y)) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨htime, hphysical⟩
  have h := huc hpair
  rw [P.homogeneousSource_complexMap (w.sub n) hxmap,
    P.homogeneousSource_complexMap (w.sub n) hymap]
  exact h

end JainFirst.Pairwise.TrineAmbient.TrineHeightCriticalBoundaryProfile
