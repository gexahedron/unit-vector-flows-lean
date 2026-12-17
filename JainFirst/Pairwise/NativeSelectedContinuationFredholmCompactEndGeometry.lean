module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactFeatureJet
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactFlowFrame
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmFrozenFrameGauge
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
import all JainFirst.Pairwise.CobordismFixedBoundaryCompactTube
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! No unrelated endpoint chart is substituted for the actual compact
construction. Its original readout, at its own compactified chord face,
has exactly the retained physical frame. The actual Hamiltonian
variational columns then give the needed time gauge. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7800000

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

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] [FiniteDimensional ℝ B₀]
  [FiniteDimensional ℝ B₁] [I.Boundaryless] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [CompactSpace M] [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- Literal retained compact tube evaluated at one actual end face. -/
theorem compactFrozenReadoutGeometry
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ M) (j₁ : SmoothEmbedding I₁ I ∞ N₁ M)
    (u : C(Square, M)) (F : CobordismFixedBoundaryAmbientFrame i u)
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u F.matrix) (out : Bool) :
    let q (p : Feature × E) := T.smoothReadout (p.1.2,p.2)
    let χ := compactContinuationFrozenFeature i u F.matrix out
    ContDiff ℝ ∞ q ∧ ∀ t : ℝ,
      q (χ t, (0 : E)) = i (u (side out, chordParameter t)) ∧
      vertical q (χ t, (0 : E)) = F.matrix (side out, chordParameter t) ∧
      Injective (vertical q (χ t, (0 : E))) := by
  let q (p : Feature × E) := T.smoothReadout (p.1.2,p.2)
  let χ := compactContinuationFrozenFeature i u F.matrix out
  have hq : ContDiff ℝ ∞ q := T.readout_smooth.comp (contDiff_fst.snd.prodMk contDiff_snd)
  refine ⟨hq, ?_⟩
  intro t
  let pt : Square := (side out,chordParameter t)
  let x := cobordismFixedBoundaryFeature i u F.matrix pt
  have hV : vertical q (χ t, (0 : E)) = fiberDerivative T.smoothReadout (x, 0) := by
    have hQ := hasFDerivAt_fiberDerivative q (hq.differentiable (by simp) (χ t, 0))
    have hT := hasFDerivAt_fiberDerivative T.smoothReadout
      (T.readout_smooth.differentiable (by simp) (x, 0))
    change fiberDerivative q (χ t, (0 : E)) = fiberDerivative T.smoothReadout (x, 0)
    exact hQ.unique hT
  have h0 := T.exact_readout pt 0 (mem_ball_self T.radius_pos)
  rw [T.center_eq] at h0
  exact ⟨h0.symm,hV.trans (T.center_deriv pt),hV.symm ▸
    T.readout_deriv_injective pt 0 (mem_ball_self T.radius_pos)⟩

omit [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁] [I.Boundaryless]
  [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁] in
/-- The frozen physical readout and the genuine transported coordinate
columns factor through the *same* chord tangent fibre at every time. -/
theorem exists_exactCompactFlowFrameGauge
    (P : StripData form) (hω : form.IsNondegenerate) {L₀ L₁ : Set M}
    (g : HamiltonianChord P L₀ L₁)
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (j₀ : SmoothEmbedding I₀ I ∞ N₀ M) (j₁ : SmoothEmbedding I₁ I ∞ N₁ M)
    (u : C(Square, M)) (F : CobordismFixedBoundaryAmbientFrame i u)
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u F.matrix) (out : Bool)
    (hFace : ∀ τ : ChordInterval, u (side out, τ) = g.val τ)
    (hF : ContDiffOn ℝ ∞ (fun t ↦ F.matrix (side out,chordParameter t)) Width)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞)
    (hx : g.val chordStart ∈ ψ.source) :
    let q (p : Feature × E) := T.smoothReadout (p.1.2,p.2)
    let χ := compactContinuationFrozenFeature i u F.matrix out
    let Y := compactHamiltonianChordDisplacement P i (compactChordDisplacementInitial ψ (g.val chordStart))
    ∃ G : ℝ → E ≃L[ℝ] E,
      ContDiffOn ℝ ∞ (fun t ↦ (G t).toContinuousLinearMap) Width ∧
      ContDiffOn ℝ ∞ (fun t ↦ (G t).symm.toContinuousLinearMap) Width ∧
      ∀ t ∈ Width,
        q (χ t, (0 : E)) = Y (t,0) ∧
        ∀ v, vertical q (χ t, (0 : E)) (G t v) = chartFibreFDeriv Y t 0 v := by
  let q (p : Feature × E) := T.smoothReadout (p.1.2,p.2)
  let χ := compactContinuationFrozenFeature i u F.matrix out
  let Y := compactHamiltonianChordDisplacement P i (compactChordDisplacementInitial ψ (g.val chordStart))
  let Amatrix (t : ℝ) := F.matrix (side out,chordParameter t)
  let B (t : ℝ) := chartFibreFDeriv Y t 0
  have hR := (compactFrozenReadoutGeometry i j₀ j₁ u F T out).2
  obtain ⟨hB,hB'⟩ := compactHamiltonianChordDisplacement_actualChord P hω g i i.contMDiff ψ hx
  have hAi (t : ℝ) : Injective (Amatrix t) := by
    change Injective (F.matrix (side out,chordParameter t))
    rw [← (hR t).2.1]
    exact (hR t).2.2
  have hBi (t : ℝ) (ht : t ∈ Width) : Injective (B t) := by
    have hd := i.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) (g.val (chordParameter t))
    intro v w h
    rw [(hB' t ht).1 v, (hB' t ht).1 w] at h
    exact (partialChartFrame ψ (g.val chordStart) hx).symm.injective
      ((chordFlowTangentTransport P hω (g.val chordStart) t).injective (hd h))
  have hBetween (t : ℝ) (ht : t ∈ Width) : (Amatrix t).range = (B t).range := by
    have hEq v : Amatrix t v =
        mfderiv I 𝓘(ℝ, A) i (g.val (chordParameter t)) (F.frame (side out,chordParameter t) v) := by
      exact (F.matrix_eq _ v).trans (congrArg (fun y : M ↦ mfderiv I 𝓘(ℝ, A) i y
        (show E from F.frame (side out,chordParameter t) v)) (hFace _))
    rw [(hB' t ht).2]
    apply le_antisymm
    · rintro w ⟨v,rfl⟩
      exact ⟨(show E from F.frame (side out,chordParameter t) v),(hEq v).symm⟩
    · rintro w ⟨v,rfl⟩
      let e : E ≃L[ℝ] E := F.frame (side out,chordParameter t)
      let v₀ : E := v
      refine ⟨e.symm v₀,(hEq (e.symm v₀)).trans ?_⟩
      exact congrArg (fun w : E ↦ mfderiv I 𝓘(ℝ,A) i (g.val (chordParameter t)) w)
        (e.apply_symm_apply v₀)
  obtain ⟨G,hG,hG',hEq⟩ := exists_exactFrozenFrameGauge Amatrix B hF hB.contDiffOn
    (fun t _ ↦ hAi t) hBi hBetween
  refine ⟨G,hG,hG',?_⟩
  intro t ht
  have ht' : (chordParameter t : ℝ) = t :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
  have hc : chordFlow P 0 t (g.val chordStart) = g.val (chordParameter t) := by
    simpa only [ht'] using chord_eq_flow P hω g (chordParameter t)
  constructor
  · rw [(hR t).1, hFace]
    change i (g.val (chordParameter t)) = i (chordFlow P 0 t
      (compactChordDisplacementInitial ψ (g.val chordStart) 0))
    rw [compactChordDisplacementInitial_centre ψ hx, hc]
  · intro v
    rw [(hR t).2.1]
    exact (hEq t ht v).1

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
