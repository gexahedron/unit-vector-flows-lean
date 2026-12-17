module

public import JainFirst.Unconditional.StageGluing.Frames.Interfaces
public import JainFirst.Pairwise.OrdinaryStagePreglueBaseBackground
public import JainFirst.Pairwise.TrineHeightGluingTails

/-!
# Local estimates at one vertex of the base-stage preglue

* `exists_chartReadout_bound`: for a chart `ψ` of the trine product with `0` in its target, the raw
  readouts `y ↦ ofLp (toPi (ψ.symm y) k)` are smooth on the target, and their derivatives are
  bounded on a closed ball about `0` inside the target (compactness).
* `exists_baseLocal_neck_fderiv_le`: at one vertex `j`, the interpolated chart coordinate
  `ξ_j R` of the local chart preglue of the two local strips in the vertex chart
  `(baseChart middle j).chart` has a derivative bounded on the open neck window uniformly for all
  large `R`. Input: the uniform tail estimates of the local prescribed-height strips in that chart
  (`exists_trineHeight_uniform_gluingTailC1`) and the neck estimate
  `eventually_chordFlowPreglue_coordinate_neck_C1_le_exp` (bound `C e^{-κR} ≤ C`).
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.StageGluing.Frames.BaseNeck

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue JainFirst.Pairwise.TrineReindex
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.PSS

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

/-- The raw readout of one factor through the inverse chart is smooth on the target. -/
theorem contDiffOn_chartReadout
    (ψ : PartialDiffeomorph (ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      𝓘(ℝ, TrineAmbient.TrineArcFibre) TrineProduct TrineAmbient.TrineArcFibre ∞) (k : Fin 3) :
    ContDiffOn ℝ ∞ (fun y : TrineAmbient.TrineArcFibre ↦ WithLp.ofLp (toPi (ψ.symm y) k : Vec3))
      ψ.target :=
  ((contMDiff_unitSphere_raw.comp ((contMDiff_apply (i := k)).comp contMDiff_toPi)).comp_contMDiffOn
    ψ.symm.contMDiffOn).contDiffOn

/-- A closed ball about `0` inside the target on which all three raw readouts have bounded
derivative. -/
theorem exists_chartReadout_bound
    (ψ : PartialDiffeomorph (ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      𝓘(ℝ, TrineAmbient.TrineArcFibre) TrineProduct TrineAmbient.TrineArcFibre ∞)
    (h0 : (0 : TrineAmbient.TrineArcFibre) ∈ ψ.target) :
    ∃ r > (0 : ℝ), closedBall (0 : TrineAmbient.TrineArcFibre) r ⊆ ψ.target ∧
      ∃ N : ℝ, 0 ≤ N ∧ ∀ (k : Fin 3), ∀ y ∈ closedBall (0 : TrineAmbient.TrineArcFibre) r,
        ‖fderiv ℝ (fun y : TrineAmbient.TrineArcFibre ↦
          WithLp.ofLp (toPi (ψ.symm y) k : Vec3)) y‖ ≤ N := by
  obtain ⟨ρ, hρ, hBall⟩ := Metric.isOpen_iff.mp ψ.open_target 0 h0
  have hClosed : closedBall (0 : TrineAmbient.TrineArcFibre) (ρ / 2) ⊆ ψ.target :=
    (closedBall_subset_ball (half_lt_self hρ)).trans hBall
  have hk (k : Fin 3) : ∃ N : ℝ, ∀ y ∈ closedBall (0 : TrineAmbient.TrineArcFibre) (ρ / 2),
      ‖fderiv ℝ (fun y : TrineAmbient.TrineArcFibre ↦
        WithLp.ofLp (toPi (ψ.symm y) k : Vec3)) y‖ ≤ N :=
    (isCompact_closedBall (0 : TrineAmbient.TrineArcFibre) (ρ / 2)).exists_bound_of_continuousOn
      (((contDiffOn_chartReadout ψ k).continuousOn_fderiv_of_isOpen ψ.open_target
        (by simp)).mono hClosed)
  choose N hN using hk
  refine ⟨ρ / 2, half_pos hρ, hClosed, ∑ k : Fin 3, max (N k) 0,
    Finset.sum_nonneg fun k _ ↦ le_max_right _ _, fun k y hy ↦ ?_⟩
  exact ((hN k y hy).trans (le_max_left _ _)).trans
    (Finset.single_le_sum (f := fun k ↦ max (N k) 0) (fun k _ ↦ le_max_right _ _)
      (Finset.mem_univ k))

/-- **Local neck estimate at one vertex.** The derivative of the interpolated chart coordinate of
the local preglue at the vertex `j` is bounded on the open neck window, uniformly for all large
necks. -/
theorem exists_baseLocal_neck_fderiv_le {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)
    (input middle output : mixedStageChord G (P.data ∅) ∅)
    (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle) (j : V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop, ∀ z ∈ chordPreglueWindow,
      ‖fderiv ℝ (chordFlowChartPreglueCoordinate (F.data aL) isSymplectic_trineProductForm
        (baseStrip G φ P j u) (baseStrip G φ P j v) (baseChart G φ P middle j).chart R) z‖ ≤ C := by
  obtain ⟨κ, hκ, hTails⟩ :=
    TrineAmbient.exists_trineHeight_uniform_gluingTailC1 ε P.local_pos P.local_lt_pi
  let i' := TrineAmbient.nativeLabelChordEquiv.symm (baseChord G φ P j input)
  let c' := TrineAmbient.nativeLabelChordEquiv.symm (baseChord G φ P j middle)
  let o' := TrineAmbient.nativeLabelChordEquiv.symm (baseChord G φ P j output)
  let U := (TrineAmbient.nativeLabelStripHomeomorph (x := c') (y := o')).symm
    (baseStrip G φ P j u)
  let W := (TrineAmbient.nativeLabelStripHomeomorph (x := i') (y := c')).symm
    (baseStrip G φ P j v)
  obtain ⟨K, hK, hU, hV⟩ := hTails (F.data aL) (F.height aL) (F.roundEnds aL) i' c' o' U W
    (baseChart G φ P middle j).chart (baseChart G φ P middle j).center_mem
    (baseChart G φ P middle j).center_zero
  obtain ⟨C, hC, hSize⟩ := eventually_chordFlowPreglue_coordinate_neck_C1_le_exp
    (I := ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (F.data aL) isSymplectic_trineProductForm U W (baseChart G φ P middle j).chart hκ hK hU hV
  refine ⟨C, hC.le, ?_⟩
  filter_upwards [hSize, eventually_ge_atTop (0 : ℝ)] with R hR hR0 z hz
  have h : ‖chordFlowChartPreglueCoordinate (F.data aL) isSymplectic_trineProductForm
        (baseStrip G φ P j u) (baseStrip G φ P j v) (baseChart G φ P middle j).chart R z‖ +
      ‖fderiv ℝ (chordFlowChartPreglueCoordinate (F.data aL) isSymplectic_trineProductForm
        (baseStrip G φ P j u) (baseStrip G φ P j v) (baseChart G φ P middle j).chart R) z‖ ≤
        C * Real.exp (-(κ * R)) := hR z hz
  have hexp : Real.exp (-(κ * R)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hκ.le hR0))
  exact ((le_add_of_nonneg_left (norm_nonneg _)).trans h).trans
    (mul_le_of_le_one_right hC.le hexp)

end JainFirst.Unconditional.StageGluing.Frames.BaseNeck
