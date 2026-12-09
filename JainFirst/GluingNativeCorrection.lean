module

public import JainFirst.GluingNativeAssembly
public import JainFirst.GluingNativeChord
public import JainFirst.GluingNativeFrames
public import JainFirst.GluingNativeSplice
public import JainFirst.StripGluingAnalytic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Conditional native gluing from capping and geometric chart data

This theorem calls the actual GLU4 capping/Newton theorem and realizes its small
zeros as native strips using `GluingNativeAssembly`. No right inverse, quadratic
estimate, smooth-zero theorem, native equation, or finite-energy theorem is assumed.

The remaining geometric inputs are written out: smooth coefficient families with
their splice comparisons, a genuine chart on each corrected image, the compact
square with its chord and boundary values, reflection adaptation, and the pinned
weighted longitudinal reading. These have not been constructed for arbitrary regular
broken pairs. In particular this conditional theorem does not close the gluing card.
-/

public noncomputable section

open Function Filter MeasureTheory Metric Set TauCeti
open TauCeti.StripSobolev
open scoped ContDiff Manifold ENNReal NNReal Topology

namespace JainFirst.StripGluing

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "S" => Set.prod (Set.univ : Set ℝ) (Icc (0 : ℝ) 1)
local notation "O" => Set.prod (Set.univ : Set ℝ) (Ioo (0 : ℝ) 1)

/-- Native existence and uniqueness in a small right-inverse slice, with exponentially
small corrections, from FRD capping and the displayed geometric construction inputs.
The output is a native `Floer.Strip`, not only a zero in a coordinate Banach space. -/
theorem eventually_exists_nativeStrip_of_capping
    {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 2 < p) (F₀ F₁ : Submodule ℝ V)
    {form : SmoothTwoForm I M} (D : Floer.StripData form) {L₀ L₁ : Set M}
    (input output : Floer.HamiltonianChord D L₀ L₁)
    (U W : Lp (V × V × V →L[ℝ] V) ⊤ stripMeasure)
    (Cu Cw : PolygonFredholm.CappingData hp 0
      (Sobolev.W1p F₀ F₁ p) (StripEquationLp (V := V) p))
    (hCu : Cu.CompactComparison) (hCw : Cw.CompactComparison)
    (hDu : Cu.RealizesLinearization (stripJetOperator p F₀ F₁ U))
    (hDw : Cw.RealizesLinearization (stripJetOperator p F₀ F₁ W))
    (hontoU : Surjective (stripJetOperator p F₀ F₁ U))
    (hontoW : Surjective (stripJetOperator p F₀ F₁ W))
    (A : ℝ → ℝ × ℝ → V → V →L[ℝ] V) (G : ℝ → ℝ × ℝ → V → V)
    (A' : ℝ → ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V)
    (G' : ℝ → ℝ × ℝ → V → V →L[ℝ] V) (w : ℝ → ℝ × ℝ → V)
    (residual : ℝ → StripEquationLp (V := V) p)
    {B C a δ : ℝ} {K L N : ℝ≥0} (hδ : 0 < δ)
    (hw : ∀ R, ContDiff ℝ ∞ (w R))
    (hAc : ∀ R, ContDiff ℝ ∞ (uncurry (A R)))
    (hGc : ∀ R, ContDiff ℝ ∞ (uncurry (G R)))
    (hA'c : ∀ R, Continuous (uncurry (A' R)))
    (hG'c : ∀ R, Continuous (uncurry (G' R)))
    (hB : ∀ R z, ‖fderiv ℝ (w R) z (0, 1)‖ ≤ B)
    (hC : ∀ R z y, ‖A R z y‖ ≤ C)
    (hA : ∀ R z y, HasFDerivAt (A R z) (A' R z y) y)
    (hK : ∀ R z y, ‖A' R z y‖ ≤ K)
    (hG : ∀ R z y, HasFDerivAt (G R z) (G' R z y) y)
    (hL : ∀ R z y, ‖G' R z y‖ ≤ L)
    (hNA : ∀ R z, LipschitzWith N (A' R z))
    (hNG : ∀ R z, LipschitzWith N (G' R z))
    (ε₀ ε₁ : ℝ → ℝ) (hε₀ : ∀ᶠ R in atTop, 0 ≤ ε₀ R)
    (hε₁ : ∀ᶠ R in atTop, 0 ≤ ε₁ R) (ht₀ : Tendsto ε₀ atTop (𝓝 0))
    (ht₁ : Tendsto ε₁ atTop (𝓝 0))
    (hU : ∀ᶠ R in atTop, ∀ᵐ z ∂stripMeasure, |neckCutoff R z.1| *
      ‖quasilinearJetCoefficient (A R z (w R z)) (A' R z (w R z))
        (G' R z (w R z)) (fderiv ℝ (w R) z (0, 1)) - U (z + (R, 0))‖ ≤ ε₀ R)
    (hW : ∀ᶠ R in atTop, ∀ᵐ z ∂stripMeasure, |1 - neckCutoff R z.1| *
      ‖quasilinearJetCoefficient (A R z (w R z)) (A' R z (w R z))
        (G' R z (w R z)) (fderiv ℝ (w R) z (0, 1)) - W (z + (-R, 0))‖ ≤ ε₁ R)
    (hresidual : ∀ᶠ R in atTop, ‖residual R‖ ≤ a * Real.exp (-(δ * R)))
    (hresidualEq : ∀ R, residual R =ᵐ[stripMeasure] coordinateOperator (A R) (G R) (w R))
    (hw₀ : ∀ R s, w R (s, 0) ∈ F₀) (hw₁ : ∀ R s, w R (s, 1) ∈ F₁)
    (R₀ R₁ : V ≃ₗᵢ[ℝ] V) (hR₀ : Involutive R₀) (hR₁ : Involutive R₁)
    (hfix₀ : ∀ y ∈ F₀, R₀ y = y) (hfix₁ : ∀ y ∈ F₁, R₁ y = y)
    (hadapted₀ : ∀ R s y, y ∈ F₀ → ∀ v,
      R₀ (A R (s, 0) y v) = -A R (s, 0) y (R₀ v))
    (hadapted₁ : ∀ R s y, y ∈ F₁ → ∀ v,
      R₁ (A R (s, 1) y v) = -A R (s, 1) y (R₁ v))
    (ψ : ℝ → PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {ρ : ℝ} (hρ : 0 < ρ)
    (htarget : ∀ R x, ‖x‖ ≤ ρ → MapsTo
      (fun z ↦ w R z + planeRepresentativeL F₀ F₁ p x z) S (ψ R).target)
    (hcoeff : ∀ R x, ‖x‖ ≤ ρ → ∀ z ∈ S,
      let y := w R z + planeRepresentativeL F₀ F₁ p x z
      A R z y = nativeChartA (ψ R) (nativeStripJ D) z y ∧
        G R z y = nativeChartG (ψ R) (nativeStripJ D) form
          (fun _ _ ↦ 0) (nativeStripH D) z y)
    (m : ℝ → Sobolev.W1p F₀ F₁ p → C(Floer.ChordInterval × Floer.ChordInterval, M))
    (hm : ∀ R x, ‖x‖ ≤ ρ → ∀ z ∈ S, Floer.stripMap (m R x) z =
      (ψ R).symm (w R z + planeRepresentativeL F₀ F₁ p x z))
    (hmout : ∀ R x, ‖x‖ ≤ ρ → ∀ t, m R x (Floer.chordStart, t) = output.val t)
    (hmin : ∀ R x, ‖x‖ ≤ ρ → ∀ t, m R x (Floer.chordFinish, t) = input.val t)
    (hmlower : ∀ R x, ‖x‖ ≤ ρ → ∀ s, m R x (s, Floer.chordStart) ∈ L₀)
    (hmupper : ∀ R x, ‖x‖ ≤ ρ → ∀ s, m R x (s, Floer.chordFinish) ∈ L₁)
    {η : ℝ} (hη : 0 < η) (Bω : ℝ → ℝ)
    (hβ : ∀ R x, ‖x‖ ≤ ρ → ∀ z ∈ O,
      ‖boundaryChartForm form (ψ R) (w R z + planeRepresentativeL F₀ F₁ p x z)‖ ≤ Bω R)
    (hf : ∀ R x, ‖x‖ ≤ ρ →
      stripEquation (A R) (G R) (w R) (fun z ↦ fderiv ℝ (w R) z (0, 1))
        (residual R) x = 0 → MemLp (fun z ↦ Floer.V4.sobolevEndMultiplier η z •
      nativeChartPerturbedDerivative (ψ R) form (fun _ _ ↦ 0) (nativeStripH D)
        (Floer.stripMap (m R x)) z (1, 0)) 4 (volume.restrict O)) :
    (stripJetOperator p F₀ F₁ U).index = Cu.viterboIndex ∧
      (stripJetOperator p F₀ F₁ W).index = Cw.viterboIndex ∧
      ∃ r > 0, ∃ H ≥ 0, ∀ᶠ R in atTop,
        ∃ (Q : StripEquationLp (V := V) p →L[ℝ] Sobolev.W1p F₀ F₁ p)
          (x : Sobolev.W1p F₀ F₁ p) (u : Floer.Strip D input output),
          (Nonlinear.quasilinearLinearization (planeRepresentativeL F₀ F₁ p)
            (A R) (A' R) (G' R) (w R) (fun z ↦ fderiv ℝ (w R) z (0, 1)) 0).comp Q =
              ContinuousLinearMap.id ℝ (StripEquationLp (V := V) p) ∧
          ‖Q‖ ≤ H ∧ x ∈ closedBall 0 r ∧ x ∈ Q.range ∧
          stripEquation (A R) (G R) (w R) (fun z ↦ fderiv ℝ (w R) z (0, 1))
            (residual R) x = 0 ∧ u.map = m R x ∧
          ‖x‖ ≤ 2 * H * a * Real.exp (-(δ * R)) ∧
          (∀ y ∈ closedBall 0 r, y ∈ Q.range →
            stripEquation (A R) (G R) (w R) (fun z ↦ fderiv ℝ (w R) z (0, 1))
              (residual R) y = 0 → y = x) ∧
          (∀ (v : Floer.Strip D input output) y, y ∈ closedBall 0 r → y ∈ Q.range →
            stripEquation (A R) (G R) (w R) (fun z ↦ fderiv ℝ (w R) z (0, 1))
              (residual R) y = 0 → v.map = m R y → v = u) := by
  have hb R : AEStronglyMeasurable (fun z ↦ fderiv ℝ (w R) z (0, 1)) stripMeasure :=
    (((hw R).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  obtain ⟨hiU, hiW, r, hr, H, hH, hsolve⟩ :=
    eventually_exists_unique_stripEquation_zero_of_capping hp F₀ F₁ U W Cu Cw
      hCu hCw hDu hDw hontoU hontoW A G A' G' w
      (fun R z ↦ fderiv ℝ (w R) z (0, 1)) residual hδ
      (fun R ↦ (hAc R).continuous) (fun R ↦ (hGc R).continuous) hA'c hG'c
      (fun R ↦ (hw R).continuous.aestronglyMeasurable) hb hB hC hA hK hG hL hNA hNG
      ε₀ ε₁ hε₀ hε₁ ht₀ ht₁ hU hW hresidual
  have hsmall : ∀ᶠ R in atTop, 2 * H * a * Real.exp (-(δ * R)) ≤ ρ := by
    have ht : Tendsto (fun R : ℝ ↦ 2 * H * a * Real.exp (-(δ * R))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hδ)).const_mul (2 * H * a)
    exact (ht.eventually_lt_const hρ).mono fun _ h ↦ h.le
  refine ⟨hiU, hiW, min r ρ, lt_min hr hρ, H, hH, ?_⟩
  filter_upwards [hsolve, hsmall] with R hR hsmallR
  obtain ⟨Q, x, _, hDQ, hQ, hx, hslice, hzero, hnorm, huniq⟩ := hR
  have hxρ : ‖x‖ ≤ ρ := hnorm.trans hsmallR
  have hAL z : LipschitzWith K (A R z) :=
    lipschitzWith_of_nnNorm_fderiv_le (fun y ↦ (hA R z y).differentiableAt)
      (fun y ↦ by rw [(hA R z y).fderiv]; exact_mod_cast hK R z y)
  have hGL z : LipschitzWith L (G R z) :=
    lipschitzWith_of_nnNorm_fderiv_le (fun y ↦ (hG R z y).differentiableAt)
      (fun y ↦ by rw [(hG R z y).fderiv]; exact_mod_cast hL R z y)
  obtain ⟨u, hu⟩ := exists_nativeStrip_of_stripEquation_zero (by exact_mod_cast hp)
    ENNReal.coe_ne_top D input output (ψ R) (hw R) (hAc R) (hGc R) (hw₀ R) (hw₁ R)
    R₀ R₁ hR₀ hR₁ hfix₀ hfix₁ (hadapted₀ R) (hadapted₁ R) (hB R) (hC R) hAL hGL
    (residual R) (hresidualEq R) x hzero (htarget R x hxρ) (hcoeff R x hxρ)
    (m R x) (hm R x hxρ) (hmout R x hxρ) (hmin R x hxρ)
    (hmlower R x hxρ) (hmupper R x hxρ) hη (hβ R x hxρ)
    (hf R x hxρ hzero)
  refine ⟨Q, x, u, hDQ, hQ, ?_, hslice, hzero, hu, hnorm, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff] at hx ⊢
    exact le_min hx hxρ
  · intro y hy
    exact huniq y ((closedBall_subset_closedBall (min_le_left _ _)) hy)
  · intro v y hy hys hyz hv
    apply nativeStrip_eq_of_map_eq
    rw [hv, huniq y ((closedBall_subset_closedBall (min_le_left _ _)) hy) hys hyz]
    exact hu.symm

end JainFirst.StripGluing
