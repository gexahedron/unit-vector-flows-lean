module

public import JainFirst.NativeInterface.V2.Analysis
public import JainFirst.Unconditional.Polygon.Chart.Slice
public import Mathlib.Analysis.Calculus.Implicit
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.Unconditional.Polygon.Chart.Slice
import all JainFirst.Floer.V3.PositiveCounts
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.ModuliCount
import all JainFirst.FloerCountData

/-!
# Orbit-level parity from native polygon charts

* `index_eq_zero_of_isolated_zero`: a `C¹` map between Banach spaces whose derivative at an
  isolated zero is Fredholm and surjective has derivative of index `0` (expected dimension: the
  implicit function theorem produces a curve of zeros in every kernel direction).
* `degree_parity_of_realized`: an isolated orbit in the target of the quotient chart of a realized
  native polygon chart (`PolygonChart.Realized`) satisfies the degree law of `RespectsParity`.
  The chart zero is isolated because the quotient chart is a homeomorphism on its open source; the
  sliced index is `0`; the parity conjunct of `Realized` gives the law.
* `countParity_of_polygonRegularityAcceptance`: native regularity acceptance at every stable
  arity and the unary (strip) law give `CountParity D fR`.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open JainFirst.Floer JainFirst.Floer.V3
open scoped BigOperators ContDiff ENNReal Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Chart

/-- **Expected dimension at an isolated zero.** -/
theorem index_eq_zero_of_isolated_zero {B F : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : B → F} {U : Set B} {b : B} (hU : U ∈ 𝓝 b) (hf : ContDiffOn ℝ 1 f U) (hb : f b = 0)
    (hF : (fderiv ℝ f b).IsFredholm) (hS : Surjective (fderiv ℝ f b))
    (hiso : ∀ᶠ c in 𝓝 b, f c = 0 → c = b) : (fderiv ℝ f b).index = 0 := by
  set f' := fderiv ℝ f b with hf'def
  have hstrict : HasStrictFDerivAt f f' b :=
    (hf.contDiffAt hU).hasStrictFDerivAt_fderiv (by norm_num)
  have hrange : f'.range = ⊤ := LinearMap.range_eq_top.mpr hS
  have hker : f'.ker.ClosedComplemented := hF.closedComplemented_ker
  let g := hstrict.implicitFunctionOfComplemented f f' hrange hker (f b)
  have hg0 : g 0 = b := hstrict.implicitFunctionOfComplemented_apply_image hrange hker
  have hgd : HasStrictFDerivAt g f'.ker.subtypeL 0 :=
    hstrict.to_implicitFunctionOfComplemented hrange hker
  have hzero : ∀ᶠ k : f'.ker in 𝓝 0, f (g k) = f b := by
    have h := hstrict.map_implicitFunctionOfComplemented_eq hrange hker
    have ht : Tendsto (fun k : f'.ker ↦ (f b, k)) (𝓝 0) (𝓝 (f b, 0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    exact ht.eventually h
  have hnear : ∀ᶠ k : f'.ker in 𝓝 0, g k = b := by
    have hcont : Tendsto g (𝓝 0) (𝓝 b) := by
      rw [← hg0]
      exact hgd.continuousAt.tendsto
    filter_upwards [hzero, hcont.eventually hiso] with k hk hk'
    exact hk' (hk.trans hb)
  have hconst : HasFDerivAt g (0 : f'.ker →L[ℝ] B) 0 := by
    have h := hasFDerivAt_const (𝕜 := ℝ) b (0 : f'.ker)
    exact h.congr_of_eventuallyEq hnear
  have hsub : f'.ker.subtypeL = 0 := hgd.hasFDerivAt.unique hconst
  have hbot : f'.ker = ⊥ := by
    rw [eq_bot_iff]
    intro k hk
    have h := congrArg (fun T : f'.ker →L[ℝ] B ↦ T ⟨k, hk⟩) hsub
    simpa using h
  rw [ContinuousLinearMap.index_of_surjective f' hS]
  have hk : Module.finrank ℝ (LinearMap.ker (f' : B →ₗ[ℝ] F)) = 0 := by
    have : LinearMap.ker (f' : B →ₗ[ℝ] F) = ⊥ := hbot
    rw [this, finrank_bot]
  exact_mod_cast hk

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M}
  (D : FloerGeometry (form := form) L)

open JainFirst.NativeInterface JainFirst.NativeInterface.V2

/-- **Orbit-level parity.** An isolated orbit in the target of the quotient chart of a realized
native polygon chart satisfies the degree law of the counts. -/
theorem degree_parity_of_realized {n : ℕ} (hn : 2 ≤ n) {X : Fin (n + 1) → O}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {branes : O → BraneData I M} {δ : ℝ} {gap : Fin (n + 1) → ℝ}
    (c : PolygonChart D X x z p) (hc : c.Realized D X x z hn branes δ gap)
    (q : D.Moduli X x z) (hq : IsOpen ({q} : Set (D.Moduli X x z)))
    (hqc : q ∈ c.quotientChart.target) :
    D.degree _ _ z = (∑ i, D.degree _ _ (x i)) + (2 - n : ZMod 2) := by
  obtain ⟨-, -, -, ⟨hOpen, -, -, hSmooth, -⟩, -, -, -, -, -, -, -, -, hquot, hderiv, hindex⟩ := hc
  let e := c.quotientChart
  let b := e.symm q
  have hbs : b ∈ e.source := e.map_target hqc
  have hbq : e b = q := e.right_inv hqc
  have hbU : b.val ∈ c.region := by
    have h := hquot.1 ▸ hbs
    exact h
  -- the chart zero is isolated among the zeros
  have hSopen : IsOpen (e.source ∩ e ⁻¹' {q}) :=
    e.continuousOn.isOpen_inter_preimage e.open_source hq
  have hSeq : ∀ y ∈ e.source ∩ e ⁻¹' {q}, y = b := by
    rintro y ⟨hys, hyq⟩
    have h1 : e.symm (e y) = y := e.left_inv hys
    rw [show e y = q from hyq] at h1
    exact h1.symm
  obtain ⟨W, hW, hWeq⟩ := isOpen_induced_iff.mp hSopen
  have hbW : b.val ∈ W := by
    have : b ∈ Subtype.val ⁻¹' W := by
      rw [hWeq]
      exact ⟨hbs, hbq⟩
    exact this
  have hiso : ∀ᶠ y in 𝓝 b.val, c.sectionMap y = 0 → y = b.val := by
    filter_upwards [hW.mem_nhds hbW] with y hyW hy0
    have hmem : (⟨y, hy0⟩ : {y // c.sectionMap y = 0}) ∈ Subtype.val ⁻¹' W := hyW
    rw [hWeq] at hmem
    exact congrArg Subtype.val (hSeq _ hmem)
  obtain ⟨-, hFred, hSurj⟩ := hderiv b.val hbU b.property
  have hzero := index_eq_zero_of_isolated_zero (hOpen.mem_nhds hbU)
    (hSmooth.of_le (by exact_mod_cast le_top)) b.property hFred hSurj hiso
  have hpar := (hindex b.val hbU b.property).2
  rw [hzero] at hpar
  have h2 : (2 : ZMod 2) = 0 := rfl
  push_cast at hpar ⊢
  linear_combination hpar + ((n : ZMod 2) - 1) * h2

/-- **Count parity from native regularity acceptance.** Native regularity acceptance at every
stable arity and the unary law give `CountParity`. -/
theorem countParity_of_polygonRegularityAcceptance (fR : PositiveRigidFiniteness D)
    (hU : UnaryCountParity D fR)
    (hacc : ∀ (n : ℕ) (hn : 2 ≤ n + 2) (X : Fin (n + 3) → O)
      (x : ∀ i : Fin (n + 2), D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last (n + 2)))),
      ∃ (p : ℝ≥0∞) (_ : Fact (1 ≤ p)) (branes : O → BraneData I M) (δ : ℝ)
        (gap : Fin (n + 3) → ℝ), PolygonRegularityAcceptance D X x z p hn branes δ gap) :
    CountParity D fR := by
  intro n X x z hz
  match n, X, x, z, hz with
  | 0, _, _, _, hz => exact (hz rfl).elim
  | 1, X, x, z, hz => exact hU X x z hz
  | n + 2, X, x, z, hz =>
    let := fR (n + 1) X x z
    have hne : Nonempty (D.Rigid X x z) := by
      by_contra hn
      let : IsEmpty (D.Rigid X x z) := ⟨fun u ↦ hn ⟨u⟩⟩
      exact hz (by simp [positiveClassCounts, modTwoClassCount])
    obtain ⟨q, hq⟩ := hne
    obtain ⟨p, hp, branes, δ, gap, -, -, -, charts, hcharts, hcover⟩ :=
      hacc n (by omega) X x z
    obtain ⟨c, hcmem, hqc⟩ := hcover q
    exact degree_parity_of_realized D (by omega) c (hcharts c hcmem) q hq hqc

end JainFirst.Unconditional.Polygon.Chart
