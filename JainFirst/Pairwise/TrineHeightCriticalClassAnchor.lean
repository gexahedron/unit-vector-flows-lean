module

public import JainFirst.Pairwise.TrineHeightCriticalClassGauge
public import JainFirst.HigherConvergenceBasic
import all JainFirst.Floer.StripCore
import all JainFirst.StripBubble2Native
import all JainFirst.StripCompactnessRescaling

/-!
# The physical outer anchor of the homogeneous critical neck

At every fixed positive outer radius, the real boundary point about the
retained centre lies away from concentration. The original locally
uniform convergence and the stationary principal strip identify its
limit. The inverse Hamiltonian gauge sends that limit to the same
initial chord point on both boundary labels.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient.TrineHeightCriticalBoundaryProfile

open Floer Floer.V4 StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "hω" => isSymplectic_trineProductForm
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  {u : ℕ → Strip D input output} (P : TrineHeightCriticalBoundaryProfile u)

/-- The original selected exterior convergence supplies the outer real
anchor in the homogeneous frame, at every fixed positive radius. -/
theorem homogeneousSource_outer_anchor_tendsto {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource trineSpatialInclusion
      upper P.point (2 * Real.pi))
    {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n ↦ (P.homogeneousSource (w.sub n)).complexMap
      (boundaryAffine upper (w.center n).re 1 (b : ℂ)))
      atTop (𝓝 (input.val chordStart)) := by
  let t : ChordInterval := if upper then chordFinish else chordStart
  let x := boundaryAffine upper P.point.re 1 (b : ℂ)
  let g (n : ℕ) := boundaryAffine upper (w.center n).re 1 (b : ℂ)
  have htime (s : ℝ) : (boundaryAffine upper s 1 (b : ℂ)).im = (t : ℝ) := by
    cases upper <;> simp [boundaryAffine, t, chordStart, chordFinish]
  have hmem (s : ℝ) : boundaryAffine upper s 1 (b : ℂ) ∈ complexStrip := by
    change (boundaryAffine upper s 1 (b : ℂ)).im ∈ Icc (0 : ℝ) 1
    rw [htime]
    exact t.property
  have hxne : x ≠ P.point := by
    intro heq
    have h := congrArg Complex.re heq
    cases upper <;> simp [x, boundaryAffine] at h <;> linarith
  have hx : x ∈ complexStrip \ {P.point} := ⟨hmem P.point.re, hxne⟩
  have hc : Tendsto (fun n ↦ ((w.center n).re : ℂ)) atTop (𝓝 (P.point.re : ℂ)) :=
    (Complex.continuous_ofReal.tendsto P.point.re).comp
      ((Complex.continuous_re.tendsto P.point).comp w.center_tendsto)
  have hg : Tendsto g atTop (𝓝 x) := by
    cases upper
    · simpa only [g, x, boundaryAffine, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_one] using
        hc.add_const ((1 : ℂ) * (b : ℂ))
    · simpa only [g, x, boundaryAffine, ↓reduceIte, Complex.ofReal_one] using
        (hc.add_const Complex.I).sub_const ((1 : ℂ) * (b : ℂ))
  have hgS : Tendsto g atTop (𝓝[complexStrip \ {P.point}] x) :=
    tendsto_nhdsWithin_iff.2 ⟨hg, (hg.eventually
      (isClosed_singleton.isOpen_compl.mem_nhds hxne)).mono fun n hn ↦
        ⟨hmem (w.center n).re, hn⟩⟩
  have hconv := nativeProfileLocallyUniformOn_subsequence P.shiftedSource_local_convergence
    w.strictMono.tendsto_atTop
  have hjoint := HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn hx hconv
    ((P.principalStrip.complexMap_smooth.continuousOn.mono sdiff_subset) x hx)
  have heval := hjoint.comp (tendsto_id.prodMk hgS)
  have hxvalue : P.principalStrip.complexMap x = input.val t := by
    change P.principalStrip.map (stripParameter x.re, chordParameter x.im) = input.val t
    rw [P.principalStrip_stationary]
    change input.val (chordParameter x.im) = input.val t
    rw [show x.im = (t : ℝ) from htime P.point.re,
      show chordParameter (t : ℝ) = t from projIcc_of_mem zero_le_one t.property]
  rw [hxvalue] at heval
  let F : TrineProduct → TrineProduct := chordFlow D t 0
  have hF : Continuous F := (chordFlow_contMDiff D ambientForm_nondegenerate).continuous.comp
    ((continuous_const.prodMk continuous_const).prodMk continuous_id)
  have hvalue : F (input.val t) = input.val chordStart := by
    change chordFlow D t 0 (input.val t) = input.val chordStart
    rw [← chord_eq_flow D ambientForm_nondegenerate input t,
      chordFlow_trans D ambientForm_nondegenerate, chordFlow_self]
  have hlim := (hF.tendsto (input.val t)).comp heval
  rw [hvalue] at hlim
  have hread (n : ℕ) : (P.homogeneousSource (w.sub n)).complexMap (g n) =
      F ((P.shiftedSource (w.sub n)).complexMap (g n)) := by
    rw [P.homogeneousSource_complexMap (w.sub n) (hmem (w.center n).re), htime]
  convert hlim using 1
  funext n
  exact hread n

end JainFirst.Pairwise.TrineAmbient.TrineHeightCriticalBoundaryProfile
