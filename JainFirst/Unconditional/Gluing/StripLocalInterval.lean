module

public import JainFirst.NativeInterface.V2.Strips
public import TauCeti.Analysis.Fredholm.LevelSet.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Gate 4, package G4-LOC (strips): index-two points of the strip quotient are intervals

`NativeInterface.V2.PairRegularityAcceptance` supplies, at every point of the native strip
quotient `StripModuli input output`, a realized sliced chart `StripChart.Realized`: a smooth
completed Cauchy–Riemann section on an open region, a translation slice, and an open partial
homeomorphism `quotientChart` from the sliced zero set to `StripModuli`, with surjective sliced
derivative and the Fredholm index realization at every zero.

Combining it with Tau Ceti's regular level-set chart (`TauCeti.levelSetChartModel`, the implicit
function theorem restricted to a level set), this file proves: at a zero whose full-state
derivative has Fredholm index two (sliced index one), the strip quotient has a neighbourhood
homeomorphic to an open subset of `ℝ` (`exists_nhds_homeomorph_real_of_realizedChart`). This is
the strip case of the input G2-LOC of Gate 4: no new analysis beyond the accepted pair data is
used. The index value two is the remaining hypothesis (index formula, P9).
-/

@[expose] public noncomputable section

open Function Set Topology TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.Gluing

open JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  (A : NativeInterface.PairData (form := form)) {L₀ L₁ : Set M}
  (input output : NativeInterface.Chord A L₀ L₁)

/-- An open partial homeomorphism to `Fin 1 → ℝ` makes every point of its source have a
neighbourhood homeomorphic to an open subset of `ℝ`. -/
theorem exists_nhds_homeomorph_real_of_openPartialHomeomorph {Y : Type*} [TopologicalSpace Y]
    (Ψ : OpenPartialHomeomorph Y (Fin 1 → ℝ)) {y : Y} (hy : y ∈ Ψ.source) :
    ∃ U ∈ 𝓝 y, ∃ V : Set ℝ, IsOpen V ∧ Nonempty (U ≃ₜ V) :=
  ⟨Ψ.source, Ψ.open_source.mem_nhds hy, Homeomorph.funUnique (Fin 1) ℝ '' Ψ.target,
    (Homeomorph.funUnique (Fin 1) ℝ).isOpenMap _ Ψ.open_target,
    ⟨Ψ.toHomeomorphSourceTarget.trans ((Homeomorph.funUnique (Fin 1) ℝ).image Ψ.target)⟩⟩

/-- **Sliced regular zero sets are locally intervals.** For a section smooth on an open region of
a Banach space, a slice functional, and an open partial homeomorphism from the sliced zero set
to a space `Q` whose source is the part over the region: at a sliced zero where the sliced
derivative is a surjective Fredholm operator of index one, the image point has a neighbourhood
in `Q` homeomorphic to an open subset of `ℝ`. -/
theorem exists_nhds_homeomorph_real_of_slicedZero {W F Q : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [TopologicalSpace Q]
    (sectionMap : W → F) (region : Set W) (slice : W →L[ℝ] ℝ)
    (hopen : IsOpen region) (hsmooth : ContDiffOn ℝ ∞ sectionMap region)
    (chart : OpenPartialHomeomorph {b : slice.ker // sectionMap b.val = 0} Q)
    (hsource : chart.source = {b | b.val.val ∈ region})
    (b : slice.ker) (hb : b.val ∈ region) (hb0 : sectionMap b.val = 0)
    (hsurj : Surjective ((fderiv ℝ sectionMap b.val).comp slice.ker.subtypeL))
    (hfred : ((fderiv ℝ sectionMap b.val).comp slice.ker.subtypeL).IsFredholm)
    (hidx : ((fderiv ℝ sectionMap b.val).comp slice.ker.subtypeL).index = 1) :
    ∃ U ∈ 𝓝 (chart ⟨b, hb0⟩), ∃ V : Set ℝ, IsOpen V ∧ Nonempty (U ≃ₜ V) := by
  set f' := (fderiv ℝ sectionMap b.val).comp slice.ker.subtypeL with hf'
  have hcd : ContDiffAt ℝ ∞ sectionMap b.val := hsmooth.contDiffAt (hopen.mem_nhds hb)
  have h1 : HasStrictFDerivAt sectionMap (fderiv ℝ sectionMap b.val) b.val :=
    hcd.hasStrictFDerivAt ((hcd.differentiableAt (by simp)).hasFDerivAt) (by simp)
  have h2 : HasStrictFDerivAt (⇑slice.ker.subtypeL) slice.ker.subtypeL b :=
    ContinuousLinearMap.hasStrictFDerivAt _
  have hstrict : HasStrictFDerivAt (fun x : slice.ker ↦ sectionMap x.val) f' b :=
    h1.comp b h2
  have hrange : f'.range = ⊤ := LinearMap.range_eq_top.2 hsurj
  have hfin : FiniteDimensional ℝ f'.ker := hfred.finite_ker
  have hn : Module.finrank ℝ f'.ker = 1 := by
    have h := f'.index_of_surjective hsurj
    rw [hidx] at h
    omega
  let Φ := levelSetChartModel hstrict hrange hfred.closedComplemented_ker hfin hn hb0
  have hΦ : (⟨b, hb0⟩ : {x | sectionMap (x : slice.ker).val = 0}) ∈ Φ.source := by
    rw [levelSetChartModel_source]
    exact mem_levelSetChart_source hstrict hrange hfred.closedComplemented_ker hb0
  have hq : (⟨b, hb0⟩ : {x : slice.ker // sectionMap x.val = 0}) ∈ chart.source := by
    rw [hsource]
    exact hb
  refine exists_nhds_homeomorph_real_of_openPartialHomeomorph (chart.symm.trans Φ) ?_
  refine ⟨chart.map_source hq, ?_⟩
  rw [mem_preimage, OpenPartialHomeomorph.symm_symm, chart.left_inv hq]
  exact hΦ

set_option maxHeartbeats 1600000 in
/-- **G4-LOC for strips.** At a sliced zero `b` of a realized native strip chart whose full-state
derivative has Fredholm index two, the native strip quotient has a neighbourhood of the image
point homeomorphic to an open subset of `ℝ`. -/
theorem exists_nhds_homeomorph_real_of_realizedChart [CompleteSpace E] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {δ : ℝ} (c : StripChart A input output p δ) {lower upper : BraneData I M}
    (hc : c.Realized A input output lower upper)
    (b : {b : c.slice.ker // b.val ∈ c.region ∧ c.sectionMap b.val = 0})
    (hindex : (fderiv ℝ c.sectionMap b.val.val).index = 2) :
    ∃ U ∈ 𝓝 (c.quotientChart ⟨b.val, b.property.2⟩),
      ∃ V : Set ℝ, IsOpen V ∧ Nonempty (U ≃ₜ V) := by
  have : CompleteSpace (StripW1p δ c.planes p) := Submodule.topologicalClosure.completeSpace _
  obtain ⟨hsec, -, hsource, -, hzero⟩ := hc
  obtain ⟨-, -, -, -, hopen, -, -, hsmooth, -⟩ := hsec
  have hz := hzero b.val.val b.property.1 b.property.2
  dsimp only at hz
  obtain ⟨-, -, -, hsurj, hidx⟩ := hz
  obtain ⟨-, -, -, -, hfred, hsliceIndex, -⟩ := hidx
  exact exists_nhds_homeomorph_real_of_slicedZero c.sectionMap c.region c.slice hopen hsmooth
    c.quotientChart hsource b.val b.property.1 b.property.2 hsurj hfred
    (by rw [hsliceIndex, hindex]; norm_num)

/-- **G4-LOC from the accepted pair data.** Under `PairRegularityAcceptance`, every point of the
native strip quotient at which the full-state derivative of the realized charts has index two
has a neighbourhood homeomorphic to an open subset of `ℝ`. The index hypothesis is stated for
every realized chart through the point (the index formula, P9, is the remaining input). -/
theorem exists_nhds_homeomorph_real_of_pairRegularity [CompleteSpace E]
    {hform : form.IsNondegenerate} {lower upper : BraneData I M} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {δ : ℝ} {φ : ℝ → M → M} {gap : NativeInterface.Chord A L₀ L₁ → ℝ}
    (hacc : PairRegularityAcceptance A hform lower upper p δ φ gap)
    (u : NativeInterface.StripModuli input output)
    (hindex : ∀ c : StripChart A input output p δ, c.Realized A input output lower upper →
      ∀ b : {b : c.slice.ker // b.val ∈ c.region ∧ c.sectionMap b.val = 0},
        c.quotientChart ⟨b.val, b.property.2⟩ = u →
        (fderiv ℝ c.sectionMap b.val.val).index = 2) :
    ∃ U ∈ 𝓝 u, ∃ V : Set ℝ, IsOpen V ∧ Nonempty (U ≃ₜ V) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hcharts, -⟩ := hacc
  obtain ⟨c, hc, hu⟩ := hcharts input output u
  have hsrc := c.quotientChart.map_target hu
  have hsource := hc.2.2.1
  set z := c.quotientChart.symm u with hz
  have hzr : z.val.val ∈ c.region := by
    have h : z ∈ c.quotientChart.source := hsrc
    rw [hsource] at h
    exact h
  let b : {b : c.slice.ker // b.val ∈ c.region ∧ c.sectionMap b.val = 0} :=
    ⟨z.val, hzr, z.property⟩
  have hb : c.quotientChart ⟨b.val, b.property.2⟩ = u := c.quotientChart.right_inv hu
  rw [← hb]
  exact exists_nhds_homeomorph_real_of_realizedChart A input output c hc b
    (hindex c hc b hb)

end JainFirst.Unconditional.Gluing
