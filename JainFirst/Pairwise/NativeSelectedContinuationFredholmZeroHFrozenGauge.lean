module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmFrozenReadoutGauge
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmFrozenFrameGauge
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactFlowFrame
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
import all JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain

/-! Selected noncompact moving-side ends have zero physical Hamiltonian.
The real moving taper's physical fibre frame is nevertheless time
dependent. Its potential is removed by comparing the true frame with
constant physical trajectories, not by declaring that potential zero. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8200000

variable {E H M A X : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}
  {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set M}

local notation "Width" => Icc (0 : ℝ) 1
local notation "Point" => (ℝ × ℝ)

theorem exists_actualZeroHFrozenGauge_cancellation
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (a₀ : HilbertParameters)
    (hω : form.IsNondegenerate)
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (q : X × E → A) (hq : ContDiff ℝ ∞ q) (clock : X → Point)
    (χ : ℝ → X) (hχ : ContDiffOn ℝ ∞ χ Width)
    (x₀ : M) (hAt : ∀ t ∈ Width, q (χ t,(0 : E)) = i x₀)
    (hVert : ∀ t ∈ Width, Injective (vertical q (χ t,(0 : E))) ∧
      (vertical q (χ t,(0 : E))).range = (mfderiv I 𝓘(ℝ, A) i x₀).range)
    (hZero : ∀ t ∈ Width, ∀ y, (family.data a₀).hamiltonian (clock (χ t),y) = 0)
    (normalize : A → M) {U : Set A} (hU : IsOpen U)
    (hN : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize U) (hiU : MapsTo i univ U)
    (hleft : LeftInverse normalize i)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞)
    (hx : x₀ ∈ ψ.source) :
    let d := (partialChartFrame ψ x₀ hx).symm
    let B : E →L[ℝ] A := (mfderiv I 𝓘(ℝ, A) i x₀).comp d.toContinuousLinearMap
    let J := continuationSpatialAmbientStructure i normalize D₀.complexStructure
    let H := selectedContinuationAmbientHamiltonian i normalize family
    let JInf (t : ℝ) := principal q clock J (a₀, frozenFeatureJet χ t, (0 : E))
    let ZInf (t : ℝ) := fderiv ℝ (fun x : E ↦ zeroth q clock J H (a₀, frozenFeatureJet χ t, x)) 0
    ∃ G : ℝ → E ≃L[ℝ] E,
      ContDiffOn ℝ ∞ (fun t ↦ (G t).toContinuousLinearMap) Width ∧
      ContDiffOn ℝ ∞ (fun t ↦ (G t).symm.toContinuousLinearMap) Width ∧
      (∀ t ∈ Width, ∀ v, vertical q (χ t,(0 : E)) (G t v) = B v) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v : E,
        JInf t ((deriv (fun u ↦ (G u).toContinuousLinearMap) t) v) + ZInf t (G t v) = 0 := by
  let _ : RegularSpace A := UniformSpace.to_regularSpace
  let _ : T0Space A := MetricSpace.instT0Space
  let _ : T2Space A := inferInstance
  let d := (partialChartFrame ψ x₀ hx).symm
  let B : E →L[ℝ] A := (mfderiv I 𝓘(ℝ, A) i x₀).comp d.toContinuousLinearMap
  let Fvert (t : ℝ) := vertical q (χ t,(0 : E))
  let ψ₀ := compactChordDisplacementInitial ψ x₀
  let Y (p : ℝ × E) := i (ψ₀ p.2)
  let J := continuationSpatialAmbientStructure i normalize D₀.complexStructure
  let H := selectedContinuationAmbientHamiltonian i normalize family
  have hc : ψ₀ 0 = x₀ := compactChordDisplacementInitial_centre ψ hx
  have hψ := compactChordDisplacementInitial_smoothAt ψ hx
  have hPhys : ContDiffAt ℝ ∞ (i ∘ ψ₀) 0 :=
    (i.contMDiff.contMDiffAt.comp 0 hψ).contDiffAt
  have hB (t : ℝ) (v : E) : chartFibreFDeriv Y t 0 v = B v := by
    have hi : MDifferentiableAt I 𝓘(ℝ, A) i (ψ₀ 0) := i.contMDiff.mdifferentiableAt (by simp)
    have hD := (hi.hasMFDerivAt.comp (0 : E)
      (hψ.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
    have h := congrArg (fun D : E →L[ℝ] A ↦ D v) hD.fderiv
    have h0 : (mfderiv 𝓘(ℝ, E) I ψ₀ 0 v : E) = d v :=
      compactChordDisplacementInitial_derivative ψ hx v
    change chartFibreFDeriv Y t 0 v = (mfderiv I 𝓘(ℝ, A) i (ψ₀ 0)) (mfderiv 𝓘(ℝ, E) I ψ₀ 0 v) at h
    exact h.trans (congrArg₂ (fun (y : M) (w : E) ↦ mfderiv I 𝓘(ℝ, A) i y w) hc h0)
  have hBi : Injective B :=
    (i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) x₀).comp d.injective
  have hBr : B.range = (mfderiv I 𝓘(ℝ, A) i x₀).range := by
    apply le_antisymm
    · rintro w ⟨v,rfl⟩
      exact ⟨d v,rfl⟩
    · rintro w ⟨v,rfl⟩
      exact ⟨d.symm v, congrArg (fun w : E ↦ mfderiv I 𝓘(ℝ, A) i x₀ w)
        (d.apply_symm_apply v)⟩
  have hA : ContDiffOn ℝ ∞ Fvert Width :=
    (contDiff_vertical q hq).comp_contDiffOn (hχ.prodMk contDiffOn_const)
  obtain ⟨G,hG,hG',hEq⟩ := exists_exactFrozenFrameGauge Fvert (fun _ ↦ B) hA contDiffOn_const
    (fun t ht ↦ (hVert t ht).1) (fun _ _ ↦ hBi) (fun t ht ↦ (hVert t ht).2.trans hBr.symm)
  refine ⟨G,hG,hG',fun t ht v ↦ (hEq t ht v).1,?_⟩
  intro t ht
  have htc := Ioo_subset_Icc_self ht
  have hn : Width ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hχt : ContDiffAt ℝ ∞ χ t := (hχ t htc).contDiffAt hn
  have hJ : ContDiffOn ℝ ∞ J (univ ×ˢ U) :=
    contDiffOn_continuationSpatialAmbientStructure i normalize D₀.complexStructure hU i.contMDiff hN
  have hH : ContDiffOn ℝ ∞ H (univ ×ˢ U) :=
    contDiffOn_selectedContinuationAmbientHamiltonian i normalize family hω i.contMDiff hN
  have hU₀ : q (χ t,(0 : E)) ∈ U := (hAt t htc).symm ▸ hiU (mem_univ _)
  have hFragJ := hJ.comp (contDiffOn_const.prodMk contDiffOn_id)
    (fun y hy ↦ ⟨mem_univ (clock (χ t)),hy⟩)
  have hFragH := hH.comp (contDiffOn_const.prodMk contDiffOn_id)
    (fun y hy ↦ ⟨mem_univ (a₀,clock (χ t)),hy⟩)
  have hJt := (hFragJ.differentiableOn (by simp) _ hU₀).differentiableAt (hU.mem_nhds hU₀)
  have hHt := (hFragH.differentiableOn (by simp) _ hU₀).differentiableAt (hU.mem_nhds hU₀)
  have hY : ContDiffAt ℝ 2 Y (t, (0 : E)) :=
    (hPhys.comp (t,0) contDiffAt_snd).of_le (by simp)
  have hFlow (x : E) : chartBaseFDeriv Y t x 1 = H ((a₀,clock (χ t)),Y (t,x)) := by
    change (fderiv ℝ (fun _ : ℝ ↦ i (ψ₀ x)) t) 1 =
      selectedContinuationAmbientHamiltonian i normalize family ((a₀,clock (χ t)),i (ψ₀ x))
    have hConst : fderiv ℝ (fun _ : ℝ ↦ i (ψ₀ x)) t = 0 := (hasFDerivAt_const (i (ψ₀ x)) t).fderiv
    rw [hConst, zero_apply, selectedContinuationAmbientHamiltonian_apply_inclusion _ _ _ hleft]
    rw [show (fun y ↦ (family.data a₀).hamiltonian (clock (χ t),y)) = fun _ ↦ 0 from funext (hZero t htc),
      SmoothTwoForm.hamiltonianVectorField_const]
    change (0 : A) = (mfderiv I 𝓘(ℝ, A) i (ψ₀ x)) 0
    exact (map_zero (mfderiv I 𝓘(ℝ, A) i (ψ₀ x))).symm
  have hCenter : (fun s : ℝ ↦ q (χ s, (0 : E))) =ᶠ[𝓝 t] (fun s ↦ Y (s,0)) := by
    filter_upwards [hn] with s hs
    exact (hAt s hs).trans (congrArg i hc).symm
  have hFibre : ∀ᶠ s in 𝓝 t, ∀ v, vertical q (χ s, (0 : E)) (G s v) = chartFibreFDeriv Y s 0 v := by
    filter_upwards [hn] with s hs v
    exact (hEq s hs v).1.trans (hB s v).symm
  exact frozenReadout_variationalGauge_cancels q hq clock J H a₀ χ t hχt hJt hHt
    (hVert t htc).1 Y hY (fun t ↦ (G t).toContinuousLinearMap)
    ((hG.differentiableOn (by simp) _ htc).differentiableAt hn) hCenter
    (Eventually.of_forall hFlow) hFibre

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
