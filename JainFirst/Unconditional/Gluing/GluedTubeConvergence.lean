module

public import JainFirst.Unconditional.Gluing.GluedConvergence

/-!
# Gate 4, package 3 (strip level, `C⁰`): tube zeros with small values converge to the broken pair

On a spliced tube `C R` whose zero section is the pregluing, the tube map of a coordinate `b` is
`C⁰`-close to the pregluing by the fibre Lipschitz constant of the tube times the sup norm of the
continuous values of `b`:

* `dist_stripMap_tube_map_le`: `dist (T.map b) (T.map 0) ≤ L ‖T.fullBoundedValue b‖` on the closed
  strip, for any `SpatialStripTube`;
* `stripBrokenConverges_of_tube_values`: strips realized by tube coordinates `sol (R m)` with
  `R m → ∞`, values tending to zero, a uniform fibre Lipschitz bound, pregluings equal to the
  translated components and energies `E u + E v` converge to the broken pair.

For the glued family: `‖(C R).fullBoundedValue (sol R)‖ ≤ ‖(C R).fullBoundedValue‖ ‖sol R‖` and
`‖sol R‖ ≤ 2 A ‖sec R 0‖ → 0`. Inputs that remain: the uniform tube Lipschitz bound and the energy
identity; the jet upgrade to gate3b's `StripJetConverges` (K4). Intermediate result.
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.Gluing

open JainFirst.Floer JainFirst.NativeInterface.V2

set_option autoImplicit false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]

/-- **Tube maps are `C⁰`-close to the zero section.** With a fibre Lipschitz bound `L` of the tube
on the ball of its radius, `dist (T.map b) (T.map 0) ≤ L ‖T.fullBoundedValue b‖` on the closed
strip, for every coordinate `b` in the region. -/
theorem dist_stripMap_tube_map_le {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
    (T : SpatialStripTube I (M := M) δ planes) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ z ∈ closedStrip, ∀ x ∈ ball (0 : E) T.radius,
      dist (T.tube (z, x)) (T.tube (z, 0)) ≤ L * ‖x‖)
    {b : StripW1p δ planes 4} (hb : b ∈ T.region) {z : ℝ × ℝ} (hz : z ∈ closedStrip) :
    dist (stripMap (T.map b) z) (stripMap (T.map 0) z) ≤ L * ‖T.fullBoundedValue b‖ := by
  have h0 : T.value 0 ⟨z, hz⟩ = 0 := by simp
  rw [T.stripMap_eq_tube hb hz, T.stripMap_eq_tube T.zero_mem_region hz, h0]
  have hv : T.value b ⟨z, hz⟩ = T.fullBoundedValue b z := by
    rw [SpatialStripTube.fullBoundedValue_apply]
    congr 1
    exact Subtype.ext (closedStripValuePoint_coe hz).symm
  calc dist (T.tube (z, T.value b ⟨z, hz⟩)) (T.tube (z, 0))
      ≤ L * ‖T.value b ⟨z, hz⟩‖ := hL z hz _ (T.value_ball hb _)
    _ ≤ L * ‖T.fullBoundedValue b‖ := by
        rw [hv]
        exact mul_le_mul_of_nonneg_left ((T.fullBoundedValue b).norm_coe_le_norm z) hL0

variable [IsManifold I ∞ M] {form : SmoothTwoForm I M} (A : StripData form) {L₀ L₁ : Set M}
  {input middle output : HamiltonianChord A L₀ L₁}

/-- **Glued strips converge to the broken pair (`C⁰` + energy).** Strips `w m` whose maps are the
tube maps of coordinates `sol (R m)` of spliced tubes `C (R m)` with `R m → ∞`, whose zero
sections are pregluings equal to `u (· + (R m, 0))` on `s ≤ -1` and `v (· - (R m, 0))` on `s ≥ 1`,
with a uniform fibre Lipschitz bound, continuous values tending to zero and energies `E u + E v`,
converge to the broken pair `(v, u)`. -/
theorem stripBrokenConverges_of_tube_values {δ : ℝ} {planes : ℝ → Bool → ℝ → Submodule ℝ E}
    (C : ∀ R : ℝ, SpatialStripTube I (M := M) δ (planes R))
    (sol : ∀ R : ℝ, StripW1p δ (planes R) 4) (w : ℕ → Strip A input output)
    (u : Strip A middle output) (v : Strip A input middle) {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) (hmap : ∀ m, (w m).map = (C (R m)).map (sol (R m)))
    (hreg : ∀ m, sol (R m) ∈ (C (R m)).region)
    (hpre_u : ∀ m, ∀ z ∈ closedStrip, z.1 ≤ -1 →
      stripMap ((C (R m)).map 0) z = stripMap u.map (z + (R m, 0)))
    (hpre_v : ∀ m, ∀ z ∈ closedStrip, 1 ≤ z.1 →
      stripMap ((C (R m)).map 0) z = stripMap v.map (z - (R m, 0)))
    {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ m, ∀ z ∈ closedStrip, ∀ x ∈ ball (0 : E) (C (R m)).radius,
      dist ((C (R m)).tube (z, x)) ((C (R m)).tube (z, 0)) ≤ L * ‖x‖)
    (hval : Tendsto (fun m ↦ ‖(C (R m)).fullBoundedValue (sol (R m))‖) atTop (𝓝 0))
    (henergy : ∀ m, (w m).energy = u.energy + v.energy) :
    StripBrokenConverges A w u v := by
  refine stripBrokenConverges_of_dist_preglue A w u v hR
    (fun m z ↦ stripMap ((C (R m)).map 0) z) hpre_u hpre_v
    (η := fun m ↦ L * ‖(C (R m)).fullBoundedValue (sol (R m))‖) ?_ (fun m z hz ↦ ?_) henergy
  · simpa only [mul_zero] using hval.const_mul L
  · rw [hmap m]
    exact dist_stripMap_tube_map_le (C (R m)) hL0 (hL m) (hreg m) hz

end JainFirst.Unconditional.Gluing
