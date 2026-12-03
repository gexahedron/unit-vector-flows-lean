module

public import JainFirst.HigherJetCoordinateTransport
public import JainFirst.Floer.DiscAnalysis
import all JainFirst.Floer.DiscAnalysis
import all JainFirst.HigherJetCoordinateTransport
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Fixed physical charts retain convergence of all coefficient jets

The ambient convergence is defined only using the canonical extended charts.
A fixed genuine smooth target chart, such as a rotated trine affine chart,
therefore gets its coefficient convergence by conjugating those actual chart
jets. No smooth interpolation of the almost-complex structures is needed.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

open JainFirst.HigherConvergence

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {J : ℕ → SmoothAlmostComplexStructure I M} {J₀ : SmoothAlmostComplexStructure I M}

private theorem StructuresConverge.tendstoContDiffAt_inCanonicalChart
    (h : StructuresConverge J J₀) (k : ℕ) (x : M)
    {y : E} (hy : y ∈ (extChartAt I x).target) :
    TendstoContDiffAt ℝ k (fun n ↦ (J n).inChart x) (J₀.inChart x) atTop y := by
  have hU : IsOpen (extChartAt I x).target := isOpen_extChartAt_target x
  have hC (r : ℕ) : ContinuousOn (iteratedFDeriv ℝ r (J₀.inChart x)) (extChartAt I x).target :=
    ((J₀.contDiffOn_inChart x).continuousOn_iteratedFDerivWithin
      (by simp) hU.uniqueDiffOn).congr
      (fun z hz ↦ (iteratedFDerivWithin_of_isOpen r hU hz).symm)
  apply (tendstoContDiffAt_iff_tendstoLocallyUniformlyOn hU fun r _ ↦ hC r).2 _ _ hy
  intro r _
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro B hBU hB
  refine ((h x B hB hBU r).congr (Eventually.of_forall fun _ z hz ↦ ?_)).congr_right ?_
  · exact iteratedFDerivWithin_of_isOpen r hU (hBU hz)
  · exact fun z hz ↦ iteratedFDerivWithin_of_isOpen r hU (hBU hz)

/-- The actual target coefficient jets in any fixed smooth chart retain
local convergence in every finite order. -/
theorem StructuresConverge.tendstoContDiffAt_fixed_chartPushforward
    (h : StructuresConverge J J₀) (k : ℕ)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {y : V} (hy : y ∈ ψ.target) :
    TendstoContDiffAt ℝ k (fun n ↦ (J n).chartPushforward ψ.toOpenPartialHomeomorph)
      (J₀.chartPushforward ψ.toOpenPartialHomeomorph) atTop y := by
  let x := ψ.symm y
  let a := smoothChartTransition x ψ
  have hya : y ∈ a.source := by
    change y ∈ (smoothChartTransition x ψ).source
    rw [smoothChartTransition, PartialDiffeomorph.trans_source, extended_source]
    exact ⟨hy, mem_extChartAt_source x⟩
  have hay := a.map_source hya
  have hC₁ : ContDiffAt ℝ (k + 1) a y :=
    ((contMDiffOn_iff_contDiffOn.1 a.contMDiffOn).contDiffAt (a.open_source.mem_nhds hya)).of_le (by simp)
  have hC₂ : ContDiffAt ℝ (k + 1) a.symm (a y) :=
    ((contMDiffOn_iff_contDiffOn.1 a.symm.contMDiffOn).contDiffAt (a.open_target.mem_nhds hay)).of_le (by simp)
  have hye : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 y, p.2 ∈ a.source :=
    tendsto_snd.eventually (a.open_source.mem_nhds hya)
  exact tendstoContDiffAt_smooth_chartPushforward (ψ := fun _ ↦ ψ) (x := x) (k := k)
    hya hye hC₁.tendstoContDiffAt_const hC₂.tendstoContDiffAt_const
    (h.tendstoContDiffAt_inCanonicalChart k x (mem_extChart_target_of_mem_transition x ψ hya))

/-- Compact sets in the fixed chart read the original convergence uniformly,
including every coefficient jet needed by the supported weak section. -/
theorem StructuresConverge.tendstoUniformlyOn_fixed_chartPushforward_jets
    (h : StructuresConverge J J₀) (k : ℕ)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {B : Set V} (hB : IsCompact B) (hBU : B ⊆ ψ.target) :
    TendstoUniformlyOn
      (fun n ↦ iteratedFDeriv ℝ k ((J n).chartPushforward ψ.toOpenPartialHomeomorph))
      (iteratedFDeriv ℝ k (J₀.chartPushforward ψ.toOpenPartialHomeomorph)) atTop B := by
  have h₀ : ContDiffOn ℝ ∞ (J₀.chartPushforward ψ.toOpenPartialHomeomorph) ψ.target :=
    J₀.contDiffOn_chartPushforward ψ.contMDiffOn ψ.symm.contMDiffOn
  have hC (r : ℕ) : ContinuousOn (iteratedFDeriv ℝ r (J₀.chartPushforward ψ.toOpenPartialHomeomorph))
      ψ.target := (h₀.continuousOn_iteratedFDerivWithin (by simp) ψ.open_target.uniqueDiffOn).congr
    (fun z hz ↦ (iteratedFDerivWithin_of_isOpen r ψ.open_target hz).symm)
  have hU := (tendstoContDiffAt_iff_tendstoLocallyUniformlyOn ψ.open_target (fun r _ ↦ hC r)).1
    (fun _ hz ↦ h.tendstoContDiffAt_fixed_chartPushforward k ψ hz) k le_rfl
  exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hB).1 (hU.mono hBU)

end JainFirst.Floer
