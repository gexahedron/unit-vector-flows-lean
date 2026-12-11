module

public import JainFirst.Pairwise.NativeRelativeContinuationMovingRelative
public import JainFirst.Unconditional.ContinuationBreakingPreglue.EndCoordinates
public import JainFirst.Unconditional.ContinuationPreglueResidual.Compact
public import JainFirst.Unconditional.ContinuationPreglueResidual.CoordinateJets
public import JainFirst.StripGluingPreglue
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Symplectic.Floer.Pregluing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Fixed-band physical residual of the literal #311 composition preglue.
The retained chart, full matched chord, two within end-jet records, and
buffered #311 preglue geometry remain literal. This is not an estimate
in a restored equation's frame.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Validation.CompositionCentralResidual

open JainFirst.Analysis JainFirst.Floer
  JainFirst.Unconditional.ContinuationData
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.ContinuationPreglueResidual
  JainFirst.Pairwise.NativeRelativeContinuationMoving

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Pt" => (ℝ × ℝ)
local notation "IS" => 𝓘(ℝ, Pt)
local notation "Sq" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Buffer" => (Set.prod (Set.Icc (-2 : ℝ) 2) (Set.Icc (0 : ℝ) 1))
local notation "CoreBand" => (Set.prod (Set.Icc (-1 : ℝ) 1) (Set.Ioo (0 : ℝ) 1))

variable {E H M V W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M}

omit [FiniteDimensional ℝ V] in
/-- The public exterior plateaus and the same chart's inverse assemble
the raw chart formula throughout the protected buffer. In particular
the proof does not call the private StripGluingSmooth helper. -/
private theorem literal_chartPreglue_eq_inverse
    (ψ : OpenPartialHomeomorph M V) (u v : Pt → M) {T : ℝ} {z : Pt}
    (hu : u (z + (T, 0)) ∈ ψ.source) (hv : v (z - (T, 0)) ∈ ψ.source) :
    JainFirst.StripGluing.chartPreglue ψ u v T z =
      ψ.symm (TauCeti.Floer.preglue (fun _ ↦ 0) (ψ ∘ u) (ψ ∘ v) T z) := by
  by_cases hl : z.1 ≤ -1
  · rw [JainFirst.StripGluing.chartPreglue_left ψ u v hl,
      TauCeti.Floer.preglue_of_le_neg_one hl, comp_apply, ψ.left_inv hu]
  by_cases hr : 1 ≤ z.1
  · rw [JainFirst.StripGluing.chartPreglue_right ψ u v hr,
      TauCeti.Floer.preglue_of_one_le hr, comp_apply, ψ.left_inv hv]
  simp only [JainFirst.StripGluing.chartPreglue, ite_eq_right hl, ite_eq_right hr]

/-- The original two-component composition has the retained exponential
physical residual estimate on the fixed central band. The old end
jets and the original buffered chart preglue are inputs; the actual
exact-middle datum, differentiable local germ and ambient readout are
proved here. The exponential weight remains centred at zero. -/
theorem original_composition_central_weighted_physical_residual
    {A : StripData form} {O K : Set M}
    (Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : HilbertParameters) (c : HilbertParameters × HilbertParameters)
    (hH : ∀ t x, A.hamiltonian (t, x) = 0)
    {L₀ L₁ : Set M} (g : HamiltonianChord A L₀ L₁)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (hψmem : g.val chordStart ∈ ψ.source) (hψzero : ψ (g.val chordStart) = 0)
    (Q₀ Q₁ : Submodule ℝ V)
    (hψ₀ : ψ.toOpenPartialHomeomorph.IsImage L₀ Q₀)
    (hψ₁ : ψ.toOpenPartialHomeomorph.IsImage L₁ Q₁)
    {lo₁ up₁ lo₂ up₂ : ChordInterval → Set M} {x y : C(ChordInterval, M)}
    (u₁ : ContinuationStrip (Kplus.data bplus) lo₁ up₁ g.val x)
    (u₂ : ContinuationStrip (Kminus.data bminus) lo₂ up₂ y g.val)
    {μ : ℝ} (hμ : 0 < μ)
    (hJets₁ : ContinuationEndJetsAt u₁ false g.val μ)
    (hJets₂ : ContinuationEndJetsAt u₂ true g.val μ)
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W)
    {δ : ℝ} (hδ : 0 ≤ δ) (U : ℝ → C(Sq, M))
    (hPre : ∀ᶠ T : ℝ in atTop,
      ContMDiffOn IS I ∞ (stripMap (U T)) closedStrip ∧
      EqOn (stripMap (U T))
        (JainFirst.StripGluing.chartPreglue ψ.toOpenPartialHomeomorph
          (stripMap u₁.map) (stripMap u₂.map) T) Buffer ∧
      ∀ q ∈ Buffer,
        stripMap u₁.map (q + (T, 0)) ∈ ψ.source ∧
        stripMap u₂.map (q - (T, 0)) ∈ ψ.source ∧
        TauCeti.Floer.preglue (fun _ ↦ (0 : V)) (ψ ∘ stripMap u₁.map)
          (ψ ∘ stripMap u₂.map) T q ∈ ψ.target) :
    ∃ B ≥ (0 : ℝ), ∀ᶠ T : ℝ in atTop, 3 ≤ T ∧
      ∀ z ∈ CoreBand,
        ‖Real.exp (δ * |z.1|) •
          (show W from mfderiv I 𝓘(ℝ, W) i (stripMap (U T) z)
            (continuationNativeResidual
              (translatedData Kplus Kminus bplus bminus T c) (U T) z))‖
          ≤ B * Real.exp (-(μ * T)) := by
  let C := zeroHCoordinatesOfChart A hH g ψ hψmem hψzero Q₀ Q₁ hψ₀ hψ₁
  obtain ⟨B₁, hB₁, hTail₁⟩ :=
    coordinate_endJets C i g.property.2.2.1 u₁ hμ hJets₁
  obtain ⟨B₂, hB₂, hTail₂⟩ :=
    coordinate_endJets C i g.property.2.2.1 u₂ hμ hJets₂
  have hL : ∀ᶠ s : ℝ in atTop, ∀ t ∈ Width,
      C.straight u₁.map (s, t) ∈ C.chart.source ∧
      ‖C.chart (C.straight u₁.map (s, t))‖ +
        ‖fderivWithin ℝ (C.chart ∘ C.straight u₁.map) closedStrip (s, t)‖ ≤
          (B₁ + B₂) * Real.exp (-(μ * s)) := by
    filter_upwards [hTail₁, eventually_ge_atTop (0 : ℝ)] with s hs hsgn
    intro t ht
    obtain ⟨hm, hb⟩ := hs t ht
    refine ⟨hm, hb.trans ?_⟩
    rw [abs_of_nonneg hsgn, neg_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hR : ∀ᶠ s : ℝ in atBot, ∀ t ∈ Width,
      C.straight u₂.map (s, t) ∈ C.chart.source ∧
      ‖C.chart (C.straight u₂.map (s, t))‖ +
        ‖fderivWithin ℝ (C.chart ∘ C.straight u₂.map) closedStrip (s, t)‖ ≤
          (B₁ + B₂) * Real.exp (μ * s) := by
    filter_upwards [hTail₂, eventually_le_atBot (0 : ℝ)] with s hs hsgn
    intro t ht
    obtain ⟨hm, hb⟩ := hs t ht
    refine ⟨hm, hb.trans ?_⟩
    rw [abs_of_nonpos hsgn, neg_mul_neg]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  obtain ⟨B, hB, hSize⟩ := eventually_cutoffCoordinate_C1 C u₁.map u₂.map
    u₁.smooth u₂.smooth hμ (add_pos hB₁ hB₂) hL hR
  obtain ⟨r, hr, _, D, hD, hPhys⟩ := exists_ambient_residual_chart_bound i C
  have hId : Tendsto (fun T : ℝ ↦ T) atTop atTop := tendsto_id
  have hDecay : Tendsto (fun T : ℝ ↦ B * Real.exp (-(μ * T))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hId.const_mul_atTop hμ)).const_mul B
  refine ⟨Real.exp δ * (D * B),
    mul_nonneg (Real.exp_nonneg _) (mul_nonneg hD hB.le), ?_⟩
  filter_upwards [hPre, hSize, hDecay.eventually (gt_mem_nhds hr),
    eventually_ge_atTop (3 : ℝ)] with T hPreT hSizeT hSmall hT
  obtain ⟨hSmooth, hLiteral, hBuf⟩ := hPreT
  refine ⟨hT, ?_⟩
  intro z hz
  let ξ := cutoffCoordinate C u₁.map u₂.map T
  let DH := translatedData Kplus Kminus bplus bminus T c
  have hzOpen : z ∈ openStrip := hz.2
  have hN : Buffer ∈ 𝓝 z := by
    have hOpen : IsOpen (Ioo (-2 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1) := isOpen_Ioo.prod isOpen_Ioo
    have hzsmall : z ∈ Ioo (-2 : ℝ) 2 ×ˢ Ioo (0 : ℝ) 1 :=
      ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
    exact mem_of_superset (hOpen.mem_nhds hzsmall)
      (fun q hq ↦ ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩)
  have hMap : stripMap (U T) =ᶠ[𝓝 z] fun q ↦ C.flow q.2 (C.chart.symm (ξ q)) := by
    filter_upwards [hN] with q hq
    change stripMap (U T) q = ψ.symm
      (TauCeti.Floer.preglue (fun _ ↦ (0 : V)) (ψ ∘ stripMap u₁.map)
        (ψ ∘ stripMap u₂.map) T q)
    simpa only [PartialDiffeomorph.coe_toOpenPartialHomeomorph_symm,
      PartialDiffeomorph.toFun'_toOpenPartialHomeomorph] using
      (hLiteral hq).trans (literal_chartPreglue_eq_inverse ψ.toOpenPartialHomeomorph
        (stripMap u₁.map) (stripMap u₂.map) (hBuf q hq).1 (hBuf q hq).2.1)
  have hTarget : ∀ᶠ q in 𝓝 z, ξ q ∈ C.chart.target := by
    filter_upwards [hN] with q hq
    change TauCeti.Floer.preglue (fun _ ↦ (0 : V)) (ψ ∘ stripMap u₁.map)
      (ψ ∘ stripMap u₂.map) T q ∈ ψ.target
    exact (hBuf q hq).2.2
  have hDiff := coordinate_differentiableAt_of_physical_germ C (U T) hSmooth ξ hzOpen hMap hTarget
  have hsz : ‖ξ z‖ + ‖fderiv ℝ ξ z‖ ≤ B * Real.exp (-(μ * T)) := hSizeT z hz
  have hrz : ‖ξ z‖ ≤ r :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hsz.trans hSmall.le)
  have hmid : z.1 ∈ Icc (1 - T) T :=
    ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  have hMiddle : DH.ExactOnStripData A (Icc (1 - T) T) :=
    translatedData_exact_middle Kplus Kminus bplus bminus T c
  have hExact : DH.ExactOnStripData A {z.1} := by
    refine ⟨?_, ?_⟩
    · intro s hs t x₀
      rw [mem_singleton_iff.mp hs]
      exact hMiddle.hamiltonian z.1 hmid t x₀
    · intro s hs t x₀
      rw [mem_singleton_iff.mp hs]
      exact hMiddle.complexStructure z.1 hmid t x₀
  have hRes :
      ‖(show W from mfderiv I 𝓘(ℝ, W) i (stripMap (U T) z)
        (continuationNativeResidual DH (U T) z))‖ ≤
        D * (B * Real.exp (-(μ * T))) :=
    (hPhys DH (U T) ξ z hzOpen hDiff hrz hMap hExact).trans
      (mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_left (norm_nonneg _)).trans hsz) hD)
  have hWeight : Real.exp (δ * |z.1|) ≤ Real.exp δ := by
    apply Real.exp_le_exp.mpr
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_le.2 hz.1) hδ
  change ‖Real.exp (δ * |z.1|) •
    (show W from mfderiv I 𝓘(ℝ, W) i (stripMap (U T) z)
      (continuationNativeResidual DH (U T) z))‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact (mul_le_mul hWeight hRes (norm_nonneg _) (Real.exp_nonneg _)).trans_eq (by ring)

end JainFirst.Validation.CompositionCentralResidual

/-- info: 'JainFirst.Validation.CompositionCentralResidual.original_composition_central_weighted_physical_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Validation.CompositionCentralResidual.original_composition_central_weighted_physical_residual
