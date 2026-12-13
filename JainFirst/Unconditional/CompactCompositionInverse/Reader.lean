module

public import JainFirst.Unconditional.CompactCompositionInverse.Undo
import all JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition

/-! Use a compact subset of the chosen chart to control changes of coordinates uniformly in the length. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactCompositionInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis
  JainFirst.NativeInterface JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {P : StripData form} {L₀ L₁ : Set M} {δ : ℝ}

local notation "Jet" => E × E × E
local notation "Endo" => E →L[ℝ] E
local notation "Symbol" => Lp ((E × E × E) →L[ℝ] E) ∞ ν


namespace MiddleChart

variable {g : HamiltonianChord P L₀ L₁} (N : MiddleChart P g)

variable {F A : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  {i : SmoothEmbedding I 𝓘(ℝ,A) ∞ M A}
  {O : Set A} {ρ : A → M}

open JainFirst.Native.Slice.Block

theorem readout_invertible (hω : form.IsNondegenerate)
    (t : ℝ) (q : E → A) (hq : DifferentiableAt ℝ q 0)
    (hO : IsOpen O) (hρ : ContMDiffOn 𝓘(ℝ,A) I ∞ ρ O) (hi : MapsTo i univ O)
    (hleft : LeftInverse ρ i)
    (x : M) (hx : q 0 = i x) (e : E ≃L[ℝ] TangentSpace I x)
    (he : ∀ v, fderiv ℝ q 0 v = mfderiv I 𝓘(ℝ,A) i x (e v))
    (hsrc : chordFlow P t 0 x ∈ N.chart.source) :
    (fderiv ℝ (fun v ↦ N.chart (chordFlow P t 0 (ρ (q v)))) 0).IsInvertible := by
  let y := chordFlow P t 0 x
  let T : E ≃L[ℝ] E := chordFlowTangentTransport P hω y t
  let B : E ≃L[ℝ] E := partialChartFrame N.chart y hsrc
  have ht : chordFlow P 0 t y = x := by unfold y; rw [chordFlow_trans P hω,chordFlow_self]
  have hT (v : E) : T.symm v = mfderiv I I (chordFlow P t 0) x v := by
    have hh := chordFlowTangentTransport_symm_apply P hω y t v
    exact hh.trans (congrArg (fun w : M ↦ (mfderiv I I (chordFlow P t 0) w v : E)) ht)
  let G := fun a ↦ N.chart (chordFlow P t 0 (ρ a))
  have hF : ContMDiff I I ∞ (chordFlow P t 0) :=
    (chordFlow_contMDiff P hω).comp ((contMDiff_const (c := (t,(0 : ℝ)))).prodMk contMDiff_id)
  have hc : MDifferentiableAt I 𝓘(ℝ,E) (N.chart ∘ chordFlow P t 0) x :=
    (N.chart.mdifferentiableAt (by simp) hsrc).comp x (hF.mdifferentiableAt (by simp))
  have hG : DifferentiableAt ℝ G (i x) := by
    apply MDifferentiableAt.differentiableAt
    have hc' : MDifferentiableAt I 𝓘(ℝ,E) (N.chart ∘ chordFlow P t 0) (ρ (i x)) := by
      rwa [hleft x]
    exact hc'.comp _ ((hρ.contMDiffAt (hO.mem_nhds (hi (mem_univ x)))).mdifferentiableAt (by simp))
  have hchain (v : E) :
      fderiv ℝ G (i x) (mfderiv I 𝓘(ℝ,A) i x v) = B (T.symm v) := by
    have hd := mfderiv_comp x hG.mdifferentiableAt (i.contMDiff.mdifferentiableAt (by simp))
    have hg : G ∘ i = N.chart ∘ chordFlow P t 0 := by
      funext a
      change N.chart (chordFlow P t 0 (ρ (i a))) = _
      rw [hleft a]
      rfl
    rw [hg,mfderiv_comp x (N.chart.mdifferentiableAt (by simp) hsrc)
      (hF.mdifferentiableAt (by simp)),mfderiv_eq_fderiv] at hd
    rw [hT]
    erw [← partialChartFrame_toContinuousLinearMap N.chart y hsrc] at hd
    exact (DFunLike.congr_fun hd v).symm
  refine ⟨e.trans (T.symm.trans B),?_⟩
  have hG' : DifferentiableAt ℝ G (q 0) := hx.symm ▸ hG
  change _ = fderiv ℝ (G ∘ q) 0
  rw [fderiv_comp 0 hG' hq,hx]
  exact ContinuousLinearMap.ext fun v ↦ by
    rw [ContinuousLinearMap.comp_apply,he]
    exact (hchain (e v)).symm

theorem compact_readout (hω : form.IsNondegenerate)
    (q : F × E → A) (hq : ContDiff ℝ ∞ q) (τ : F → ℝ) (hτ : ContDiff ℝ ∞ τ)
    (hO : IsOpen O) (hρ : ContMDiffOn 𝓘(ℝ,A) I ∞ ρ O) (hi : MapsTo i univ O)
    (hleft : LeftInverse ρ i)
    {K : Set F} (hK : IsCompact K)
    (hactual : ∀ f ∈ K, ∃ x : M, q (f,0) = i x ∧ ∃ e : E ≃L[ℝ] TangentSpace I x,
      ∀ v, chartFibreFDeriv q f 0 v = mfderiv I 𝓘(ℝ,A) i x (e v)) :
    let Y (b : F × E) := chordFlow P (τ b.1) 0 (ρ (q b))
    let R := N.chart ∘ Y
    ∃ r > (0 : ℝ), ∃ L : Set F, IsCompact L ∧
      (∀ f ∈ K, Y (f,0) ∈ N.chart.source → ‖R (f,0)‖ ≤ r → f ∈ L) ∧
      (∀ f ∈ L, ContDiffAt ℝ ∞ R (f,0) ∧ (chartFibreFDeriv R f 0).IsInvertible) := by
  intro Y R
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨r,hr,hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (N.chart.open_target.mem_nhds N.at_zero)
  let U := N.chart.symm '' closedBall (0 : E) r
  have hU : IsCompact U := (isCompact_closedBall _ _).image_of_continuousOn
    (N.chart.symm.contMDiffOn.continuousOn.mono hB)
  let L := K ∩ (fun f ↦ Y (f,0)) ⁻¹' U
  have hY (f) (hf : f ∈ K) : ContMDiffAt 𝓘(ℝ,F × E) I ∞ Y (f,0) := by
    obtain ⟨x,hx,_⟩ := hactual f hf
    have hu : q (f,0) ∈ O := hx.symm ▸ hi (mem_univ x)
    exact (chordFlow_contMDiff P hω).contMDiffAt.comp (f,0)
      ((((hτ.comp contDiff_fst).contMDiff.contMDiffAt).prodMk (contMDiffAt_const (c := (0 : ℝ)))).prodMk
        ((hρ.contMDiffAt (hO.mem_nhds hu)).comp _ hq.contMDiff.contMDiffAt))
  have hL : IsCompact L := by
    have hc : ContinuousOn (fun f ↦ Y (f,0)) K := fun f hf ↦
      ((hY f hf).continuousAt.comp (x := f) (f := fun a : F ↦ (a,(0:E))) (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt
    exact hK.of_isClosed_subset (hc.preimage_isClosed_of_isClosed hK.isClosed hU.isClosed)
      inter_subset_left
  refine ⟨r,hr,L,hL,?_,?_⟩
  · intro f hf hs hr'
    exact ⟨hf,N.chart (Y (f,0)),mem_closedBall_zero_iff.mpr hr',
      N.chart.toPartialEquiv.left_inv hs⟩
  intro f hf
  have hs : Y (f,0) ∈ N.chart.source := by
    obtain ⟨v,hv,he⟩ := hf.2
    have h' : N.chart.symm v = Y (f,0) := he
    rw [← h']
    exact N.chart.map_target (hB hv)
  refine ⟨(((N.chart.contMDiffOn _ hs).contMDiffAt (N.chart.open_source.mem_nhds hs)).comp _
    (hY f hf.1)).contDiffAt,?_⟩
  obtain ⟨x,hx,e,he⟩ := hactual f hf.1
  have hsrc : chordFlow P (τ f) 0 x ∈ N.chart.source := by
    unfold Y at hs
    rwa [hx,hleft x] at hs
  exact N.readout_invertible hω (τ f) (fun v ↦ q (f,v))
    ((hq.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _)
    hO hρ hi hleft x hx e he hsrc

end MiddleChart

end JainFirst.Unconditional.CompactCompositionInverse
