module

public import JainFirst.Pairwise.TrineHeightCriticalClassRescaling
public import JainFirst.Floer.NativeStripUpperDiscMainComponent
import all JainFirst.Floer.StripBreakPhysicalCuts
import all JainFirst.Floer.StripParameterTopology

/-!
# Identifying the boundary marked point from geometric neck control

The marked point cannot be chosen independently of the principal strip.
Punctured compact-square convergence, shrinking physical scales and an
image estimate on the actual exterior neck force their values to agree.
Only the analytic neck estimate remains a premise in this topological step.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

/-- Either actual boundary rectangle, keeping the physical upper and lower
source orientations in their already established definitions. -/
def trineCriticalDiscExterior (upper : Bool) (s a R : ℝ) : Set Square :=
  if upper then nativeUpperDiscExterior s a R else nativeLowerDiscExterior s a R

/-- The horizontal right exterior belongs to either boundary exterior. -/
theorem trineCriticalDiscExterior_of_right {upper : Bool} {s a R : ℝ} {z : Square}
    (hz : stripParameter (s + a * R) ≤ z.1) :
    z ∈ trineCriticalDiscExterior upper s a R := by
  cases upper <;> exact Or.inl (Or.inr ⟨hz, mem_univ _⟩)

/-- A shrinking rectangular core cannot hide a mismatch between the actual
principal value and the value approached by its exterior neck. -/
theorem trineCritical_node_of_body_and_neck
    {M : Type*} [MetricSpace M]
    (u : ℕ → C(Square, M)) (v : C(Square, M)) (p : M)
    (s a : ℕ → ℝ) {s₀ : ℝ} (t₀ : CI) (upper : Bool)
    (hs : Tendsto s atTop (𝓝 s₀)) (ha : Tendsto a atTop (𝓝 0))
    (hBody : ∀ ρ > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ z : Square,
      ρ ≤ dist z (stripParameter s₀,t₀) → dist (u n z) (v z) < η)
    (hNeck : ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ z ∈ trineCriticalDiscExterior upper (s n) (a n) R,
        dist z (stripParameter s₀,t₀) < ρ → dist (u n z) p < η) :
    v (stripParameter s₀,t₀) = p := by
  apply eq_of_forall_dist_le
  intro η hη
  have hη₃ : 0 < η / 3 := div_pos hη (by norm_num)
  obtain ⟨ρ, hρ, R, _hR, hN⟩ := hNeck (η / 3) hη₃
  obtain ⟨δv, hδv, hv⟩ := Metric.continuousAt_iff.1 v.continuous.continuousAt (η / 3) hη₃
  let γ (r : ℝ) : Square := (stripParameter (s₀+r),t₀)
  have hγ : Continuous γ :=
    (continuous_stripParameter.comp (continuous_const.add continuous_id)).prodMk continuous_const
  obtain ⟨δ, hδ, hClose⟩ := Metric.continuousAt_iff.1 (hγ.continuousAt (x := 0))
    (min ρ δv) (lt_min hρ hδv)
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  have hrδ : dist r 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr]
    exact half_lt_self hδ
  have hz : dist (γ r) (stripParameter s₀,t₀) < min ρ δv := by
    simpa only [γ, add_zero] using hClose hrδ
  have hdist : 0 < dist (γ r) (stripParameter s₀,t₀) := by
    apply dist_pos.mpr
    intro he
    have H := stripParameter_strictMono.injective (congrArg Prod.fst he)
    change s₀+r = s₀ at H
    linarith only [H, hr]
  have hCut : ∀ᶠ n in atTop, s n + a n * R < s₀ + r := by
    have hlim : Tendsto (fun n ↦ s n+a n*R) atTop (𝓝 s₀) := by
      simpa only [zero_mul, add_zero] using hs.add (ha.mul_const R)
    exact hlim.eventually (gt_mem_nhds (by linarith only [hr]))
  obtain ⟨n, hnB, hnN, hnCut⟩ :=
    ((hBody _ hdist (η/3) hη₃).and (hN.and hCut)).exists
  have hB := hnB (γ r) le_rfl
  have hN' := hnN (γ r)
    (trineCriticalDiscExterior_of_right (stripParameter_strictMono.monotone hnCut.le))
    (hz.trans_le (min_le_left _ _))
  have hV := hv (hz.trans_le (min_le_right _ _))
  have h₁ := dist_triangle (v (stripParameter s₀,t₀)) (v (γ r)) p
  have h₂ := dist_triangle (v (γ r)) (u n (γ r)) p
  rw [dist_comm (v (γ r))] at hV
  rw [dist_comm (u n (γ r))] at hB
  linarith only [h₁, h₂, hV, hB, hN']

namespace TrineHeightCriticalBoundaryProfile

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  {u : ℕ → Strip D input output} (P : TrineHeightCriticalBoundaryProfile u)

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The actual critical disc's marked point is forced to be the retained
principal value once the analytic rectangular neck estimate is available.
The compact-square body and both tails are produced, not supplied. -/
theorem physicalFirstDisc_node_of_neck
    (ε : ℝ)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi) {upper : Bool}
    (w : PhysicalFirstBubbleWitness P.shiftedSource trineSpatialInclusion
      upper P.point (2 * Real.pi))
    (d : HolomorphicDisc I₃ (if upper then globalEquators else globalTrine)
      (D.complexStructure.freezeSmooth (if upper then 1 else 0)))
    (hNeck : ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop,
      ∀ z ∈ trineCriticalDiscExterior upper (w.center n).re (w.scale n) R,
        dist z (stripParameter P.point.re, chordParameter P.point.im) < ρ →
          dist ((P.shiftedSource (w.sub n)).map z) (d.val 1) < η) :
    P.principalStrip.map (stripParameter P.point.re, chordParameter P.point.im) = d.val 1 := by
  exact trineCritical_node_of_body_and_neck
    (fun n ↦ (P.shiftedSource (w.sub n)).map) P.principalStrip.map (d.val 1)
    (fun n ↦ (w.center n).re) w.scale (chordParameter P.point.im) upper
    (Complex.continuous_re.tendsto P.point |>.comp w.center_tendsto)
    w.scale_tendsto_zero (P.physicalFirstBubble_compact_body ε hH hε hπ w) hNeck

end TrineHeightCriticalBoundaryProfile

end JainFirst.Pairwise.TrineAmbient
