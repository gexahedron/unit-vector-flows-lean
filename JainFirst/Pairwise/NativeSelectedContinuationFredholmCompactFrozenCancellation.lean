module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactEndGeometry
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmFrozenReadoutGauge
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
import all JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain

/-! Compact selected continuation: the true frozen physical coefficient
has exactly the Hamiltonian connection carried by the true full chord.
Both orientations use the same literal retained family and compact
section readout; the sign of the weight is handled separately. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

variable {E H M A B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures E A)
local notation "side" out => ite (out = true) chordStart chordFinish

omit [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁] [I.Boundaryless]
  [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
theorem exists_actualCompactFrozenGauge_cancellation
    (P : StripData form) (hω : form.IsNondegenerate) {L₀ L₁ : Set M}
    (g : HamiltonianChord P L₀ L₁)
    {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set M}
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (a₀ : HilbertParameters)
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ M) (j₁ : SmoothEmbedding I₁ I ∞ N₁ M)
    (u : C(Square, M)) (F : CobordismFixedBoundaryAmbientFrame i u)
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u F.matrix) (out : Bool)
    (hFace : ∀ τ : ChordInterval, u (side out, τ) = g.val τ)
    (hχ : ContDiffOn ℝ ∞ (compactContinuationFrozenFeature i u F.matrix out) Width)
    (hF : ContDiffOn ℝ ∞ (fun t ↦ F.matrix (side out,chordParameter t)) Width)
    (hEndH : ∀ t y, (family.data a₀).hamiltonian (((if out = true then (-2 : ℝ) else 2),t),y) = P.hamiltonian (t,y))
    (normalize : A → M) {U : Set A} (hU : IsOpen U)
    (hN : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize U) (hiU : MapsTo i univ U)
    (hleft : LeftInverse normalize i)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞)
    (hx : g.val chordStart ∈ ψ.source) :
    let Y := compactHamiltonianChordDisplacement P i (compactChordDisplacementInitial ψ (g.val chordStart))
    let q (p : Feature × E) := T.smoothReadout (p.1.2,p.2)
    let clock (p : Feature) := (p.1, p.2.1)
    let χ := compactContinuationFrozenFeature i u F.matrix out
    let J := continuationSpatialAmbientStructure i normalize D₀.complexStructure
    let H := selectedContinuationAmbientHamiltonian i normalize family
    let JInf (t : ℝ) := principal q clock J (a₀, frozenFeatureJet χ t, (0 : E))
    let ZInf (t : ℝ) := fderiv ℝ (fun x : E ↦ zeroth q clock J H (a₀, frozenFeatureJet χ t, x)) 0
    ∃ G : ℝ → E ≃L[ℝ] E,
      ContDiffOn ℝ ∞ (fun t ↦ (G t).toContinuousLinearMap) Width ∧
      ContDiffOn ℝ ∞ (fun t ↦ (G t).symm.toContinuousLinearMap) Width ∧
      (∀ t ∈ Width, ∀ v, vertical q (χ t, (0 : E)) (G t v) = chartFibreFDeriv Y t 0 v) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v : E,
        JInf t ((deriv (fun u ↦ (G u).toContinuousLinearMap) t) v) + ZInf t (G t v) = 0 := by
  let Y := compactHamiltonianChordDisplacement P i (compactChordDisplacementInitial ψ (g.val chordStart))
  let q (p : Feature × E) := T.smoothReadout (p.1.2,p.2)
  let clock (p : Feature) := (p.1, p.2.1)
  let χ := compactContinuationFrozenFeature i u F.matrix out
  let J := continuationSpatialAmbientStructure i normalize D₀.complexStructure
  let H := selectedContinuationAmbientHamiltonian i normalize family
  obtain ⟨hq,hGeom⟩ := compactFrozenReadoutGeometry i j₀ j₁ u F T out
  obtain ⟨G,hG,hG',hGauge⟩ :=
    exists_exactCompactFlowFrameGauge P hω g i j₀ j₁ u F T out hFace hF ψ hx
  refine ⟨G,hG,hG',fun t ht ↦ (hGauge t ht).2,?_⟩
  intro t ht
  have hn : Width ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have htc := Ioo_subset_Icc_self ht
  have hχt : ContDiffAt ℝ ∞ χ t := (hχ t htc).contDiffAt hn
  have hc : clock (χ t) = ((if out = true then (-2 : ℝ) else 2),t) := by
    change ((if out = true then (-2 : ℝ) else 2),(chordParameter t : ℝ)) = _
    rw [show (chordParameter t : ℝ) = t from congrArg Subtype.val (projIcc_of_mem zero_le_one htc)]
  have hJ : ContDiffOn ℝ ∞ J (univ ×ˢ U) :=
    contDiffOn_continuationSpatialAmbientStructure i normalize D₀.complexStructure hU i.contMDiff hN
  have hH : ContDiffOn ℝ ∞ H (univ ×ˢ U) :=
    contDiffOn_selectedContinuationAmbientHamiltonian i normalize family hω i.contMDiff hN
  have hCentreEq : q (χ t,(0 : E)) = i (u (side out,chordParameter t)) := (hGeom t).1
  have h0U : q (χ t,(0 : E)) ∈ U := by
    rw [hCentreEq]
    exact hiU (mem_univ _)
  have hJt : DifferentiableAt ℝ (fun y ↦ J (clock (χ t), y)) (q (χ t,0)) := by
    have h := hJ.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun y hy ↦ ⟨mem_univ (clock (χ t)),hy⟩)
    exact (h.differentiableOn (by simp) _ h0U).differentiableAt (hU.mem_nhds h0U)
  have hHt : DifferentiableAt ℝ (fun y ↦ H ((a₀,clock (χ t)),y)) (q (χ t,0)) := by
    have h := hH.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun y hy ↦ ⟨mem_univ (a₀,clock (χ t)),hy⟩)
    exact (h.differentiableOn (by simp) _ h0U).differentiableAt (hU.mem_nhds h0U)
  have hY : ContDiffAt ℝ 2 Y (t, (0 : E)) :=
    (compactHamiltonianChordDisplacement_contDiffAt P hω i i.contMDiff _ t 0
      (compactChordDisplacementInitial_smoothAt ψ hx)).of_le (by simp)
  have hFlow (x : E) : chartBaseFDeriv Y t x 1 = H ((a₀,clock (χ t)),Y (t,x)) := by
    let y := chordFlow P 0 t (compactChordDisplacementInitial ψ (g.val chordStart) x)
    change chartBaseFDeriv Y t x 1 = selectedContinuationAmbientHamiltonian i normalize family ((a₀,clock (χ t)),i y)
    rw [hc, selectedContinuationAmbientHamiltonian_apply_inclusion _ _ _ hleft]
    have hEq : (fun p ↦ (family.data a₀).hamiltonian (((if out = true then (-2 : ℝ) else 2),t),p)) =
        fun p ↦ P.hamiltonian (t,p) := funext (hEndH t)
    rw [hEq]
    have h := compactHamiltonianChordDisplacement_timeDerivative P hω i i.contMDiff
      normalize hleft (compactChordDisplacementInitial ψ (g.val chordStart)) t x
    change chartBaseFDeriv Y t x 1 =
      continuationSpatialAmbientHamiltonian i normalize (ContinuationData.ofStripData P).hamiltonian ((0,t),i y) at h
    rw [continuationSpatialAmbientHamiltonian_apply_inclusion _ _ _ hleft] at h
    exact h
  have hCentre : (fun s : ℝ ↦ q (χ s, (0 : E))) =ᶠ[𝓝 t] (fun s ↦ Y (s,0)) := by
    filter_upwards [hn] with s hs
    exact (hGauge s hs).1
  have hFibre : ∀ᶠ s in 𝓝 t, ∀ v, vertical q (χ s, (0 : E)) (G s v) = chartFibreFDeriv Y s 0 v := by
    filter_upwards [hn] with s hs
    exact (hGauge s hs).2
  exact frozenReadout_variationalGauge_cancels q hq clock J H a₀ χ t hχt hJt hHt
    (hGeom t).2.2 Y hY (fun t ↦ (G t).toContinuousLinearMap)
    ((hG.differentiableOn (by simp) _ htc).differentiableAt hn)
    hCentre (Eventually.of_forall hFlow) hFibre

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
