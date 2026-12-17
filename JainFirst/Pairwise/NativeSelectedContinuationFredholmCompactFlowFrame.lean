module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactFlowGerm
public import JainFirst.Floer.V4.PairExistence.StationaryAdaptedCharts
public import JainFirst.Floer.V4.PairExistence.ChordFlowEnergy
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.Separation

/-! Actual displaced Hamiltonian chord flow, in a small chart at the
original initial point. Its ambient variational columns span the full
actual chord tangent image at every time. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Floer.V4 Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5300000

variable {E H M A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}

local notation "Width" => Icc (0 : ℝ) 1

def compactChordDisplacementInitial
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (x : M) (v : E) : M :=
  ψ.symm (ψ x + v)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] in
theorem compactChordDisplacementInitial_centre
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) {x : M} (hx : x ∈ ψ.source) :
    compactChordDisplacementInitial ψ x 0 = x := by
  rw [compactChordDisplacementInitial, add_zero]
  exact ψ.left_inv hx

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] in
theorem compactChordDisplacementInitial_smoothAt
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) {x : M} (hx : x ∈ ψ.source) :
    ContMDiffAt 𝓘(ℝ, E) I ∞ (compactChordDisplacementInitial ψ x) (0 : E) := by
  have ht := ψ.toPartialEquiv.map_source hx
  have hψ := (ψ.symm.contMDiffOn (ψ x) ht).contMDiffAt (ψ.open_target.mem_nhds ht)
  let g (v : E) := ψ x + v
  have hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ g 0 :=
    (contDiffAt_const.add contDiffAt_id).contMDiffAt
  have hg0 : g 0 = ψ x := add_zero _
  exact (hg0.symm ▸ hψ : ContMDiffAt 𝓘(ℝ, E) I ∞ ψ.symm (g 0)).comp 0 hg

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] in
theorem compactChordDisplacementInitial_derivative
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) {x : M} (hx : x ∈ ψ.source) :
    ∀ v : E, (mfderiv 𝓘(ℝ, E) I (compactChordDisplacementInitial ψ x) 0 v : E) =
      (partialChartFrame ψ x hx).symm v := by
  let g (v : E) := ψ x + v
  have ht := ψ.toPartialEquiv.map_source hx
  have hψ := (ψ.symm.contMDiffOn (ψ x) ht).contMDiffAt (ψ.open_target.mem_nhds ht)
  have hg : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) g 0 (ContinuousLinearMap.id ℝ E) := by
    have hgE : HasFDerivAt g (ContinuousLinearMap.id ℝ E) 0 :=
      (hasFDerivAt_id (0 : E)).const_add (ψ x)
    exact hgE.hasMFDerivAt
  have hg0 : g 0 = ψ x := add_zero _
  intro v
  have hΨ : MDifferentiableAt 𝓘(ℝ, E) I ψ.symm (g 0) := hg0.symm ▸ hψ.mdifferentiableAt (by simp)
  have hD := (hΨ.hasMFDerivAt.comp (0 : E) hg).mfderiv
  change (mfderiv 𝓘(ℝ, E) I (ψ.symm ∘ g) 0 v : E) = _
  rw [hD]
  change (mfderiv 𝓘(ℝ, E) I ψ.symm (g 0) v : E) = _
  exact (congrArg (fun y : E ↦ (mfderiv 𝓘(ℝ, E) I ψ.symm y v : E)) hg0).trans
    (partialChartFrame_symm_apply ψ x hx v).symm

omit [I.Boundaryless] in
theorem compactHamiltonianChordDisplacement_fibreDerivative
    (P : StripData form) (hω : form.IsNondegenerate)
    (i : M → A) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞)
    {x : M} (hx : x ∈ ψ.source) (t : ℝ) :
    ∀ v : E,
      chartFibreFDeriv (compactHamiltonianChordDisplacement P i (compactChordDisplacementInitial ψ x)) t 0 v =
        mfderiv I 𝓘(ℝ, A) i (chordFlow P 0 t x)
          (chordFlowTangentTransport P hω x t ((partialChartFrame ψ x hx).symm v)) := by
  let _ : RegularSpace A := UniformSpace.to_regularSpace
  let _ : T0Space A := MetricSpace.instT0Space
  let _ : T2Space A := inferInstance
  let ψ₀ := compactChordDisplacementInitial ψ x
  have hc : ψ₀ 0 = x := compactChordDisplacementInitial_centre ψ hx
  have hψ := (compactChordDisplacementInitial_smoothAt ψ hx).mdifferentiableAt (by simp)
  have hs : ContMDiff I I ∞ (chordFlow P 0 t) :=
    (chordFlow_contMDiff P hω).comp
      ((contMDiff_const (c := ((0 : ℝ),t))).prodMk contMDiff_id)
  have hΦ : MDifferentiableAt I I (chordFlow P 0 t) (ψ₀ 0) :=
    hs.mdifferentiableAt (by simp)
  have hι : MDifferentiableAt I 𝓘(ℝ, A) i (chordFlow P 0 t (ψ₀ 0)) :=
    hi.mdifferentiableAt (by simp)
  have hD := (hι.hasMFDerivAt.comp (0 : E)
    (hΦ.hasMFDerivAt.comp (0 : E) hψ.hasMFDerivAt)).hasFDerivAt
  intro v
  have h := congrArg (fun D : E →L[ℝ] A ↦ D v) hD.fderiv
  change chartFibreFDeriv (compactHamiltonianChordDisplacement P i ψ₀) t 0 v =
    mfderiv I 𝓘(ℝ, A) i (chordFlow P 0 t (ψ₀ 0))
      (mfderiv I I (chordFlow P 0 t) (ψ₀ 0) (mfderiv 𝓘(ℝ, E) I ψ₀ 0 v)) at h
  let d : E := mfderiv 𝓘(ℝ, E) I ψ₀ 0 v
  let U (y : M) (w : E) : A := mfderiv I 𝓘(ℝ, A) i (chordFlow P 0 t y)
    (mfderiv I I (chordFlow P 0 t) y w)
  have hD₀ : d = (partialChartFrame ψ x hx).symm v := compactChordDisplacementInitial_derivative ψ hx v
  have hE := h.trans ((congrArg (fun y : M ↦ U y d) hc).trans (congrArg (U x) hD₀))
  simpa only [U, chordFlowTangentTransport_apply] using hE

omit [I.Boundaryless] in
theorem compactHamiltonianChordDisplacement_fibre_smooth
    (P : StripData form) (hω : form.IsNondegenerate)
    (i : M → A) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞)
    {x : M} (hx : x ∈ ψ.source) :
    ContDiff ℝ ∞ (fun t ↦
      chartFibreFDeriv (compactHamiltonianChordDisplacement P i (compactChordDisplacementInitial ψ x)) t 0) := by
  let Y := compactHamiltonianChordDisplacement P i (compactChordDisplacementInitial ψ x)
  have hY (t : ℝ) : ContDiffAt ℝ ∞ Y (t, (0 : E)) :=
    compactHamiltonianChordDisplacement_contDiffAt P hω i hi _ t 0
      (compactChordDisplacementInitial_smoothAt ψ hx)
  have hEq : (fun t ↦ chartFibreFDeriv Y t 0) =
      fun t ↦ (fderiv ℝ Y (t, (0 : E))).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    funext fun t ↦ chartFibreFDeriv_eq_comp_inr ((hY t).differentiableAt (by simp))
  change ContDiff ℝ ∞ (fun t ↦ chartFibreFDeriv Y t 0)
  rw [hEq]
  exact contDiff_iff_contDiffAt.mpr fun t ↦
    (((hY t).fderiv_right (m := ∞) (by simp)).comp t
      (contDiffAt_id.prodMk contDiffAt_const)).clm_comp contDiffAt_const

omit [I.Boundaryless] in
/-- At every time of the literal chord the ambient variational columns
are surjective onto the actual embedded tangent fibre. -/
theorem compactHamiltonianChordDisplacement_actualChord
    (P : StripData form) (hω : form.IsNondegenerate)
    {L₀ L₁ : Set M} (g : HamiltonianChord P L₀ L₁)
    (i : M → A) (hi : ContMDiff I 𝓘(ℝ, A) ∞ i)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞)
    (hx : g.val chordStart ∈ ψ.source) :
    let B (t : ℝ) := chartFibreFDeriv
      (compactHamiltonianChordDisplacement P i (compactChordDisplacementInitial ψ (g.val chordStart))) t 0
    ContDiff ℝ ∞ B ∧ ∀ t ∈ Width,
        (∀ v, B t v =
          mfderiv I 𝓘(ℝ, A) i (g.val (chordParameter t))
            (chordFlowTangentTransport P hω (g.val chordStart) t
              ((partialChartFrame ψ (g.val chordStart) hx).symm v))) ∧
        (B t).range = (mfderiv I 𝓘(ℝ, A) i (g.val (chordParameter t))).range := by
  let x := g.val chordStart
  let Y := compactHamiltonianChordDisplacement P i (compactChordDisplacementInitial ψ x)
  let B (t : ℝ) := chartFibreFDeriv Y t 0
  refine ⟨compactHamiltonianChordDisplacement_fibre_smooth P hω i hi ψ hx, ?_⟩
  intro t ht
  have ht' : (chordParameter t : ℝ) = t := congrArg Subtype.val
    (projIcc_of_mem (show (0 : ℝ) ≤ 1 by norm_num) ht)
  have hc : chordFlow P 0 t x = g.val (chordParameter t) := by
    simpa only [ht'] using chord_eq_flow P hω g (chordParameter t)
  have hD (v : E) : B t v =
      mfderiv I 𝓘(ℝ, A) i (g.val (chordParameter t))
        (chordFlowTangentTransport P hω x t ((partialChartFrame ψ x hx).symm v)) := by
    have H := compactHamiltonianChordDisplacement_fibreDerivative P hω i hi ψ hx t v
    exact H.trans (congrArg (fun y : M ↦ (mfderiv I 𝓘(ℝ, A) i y)
      (show E from chordFlowTangentTransport P hω x t ((partialChartFrame ψ x hx).symm v))) hc)
  refine ⟨hD, le_antisymm ?_ ?_⟩
  · rintro w ⟨v, rfl⟩
    exact ⟨_, (hD v).symm⟩
  · rintro w ⟨v, rfl⟩
    let a := partialChartFrame ψ x hx ((chordFlowTangentTransport P hω x t).symm v)
    refine ⟨a, ?_⟩
    change B t a = _
    exact (hD a).trans (congrArg (fun w : E ↦ mfderiv I 𝓘(ℝ, A) i (g.val (chordParameter t)) w)
      (by simp [a]))

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
