module

public import JainFirst.Pairwise.OrdinaryStagePreglueTails
public import JainFirst.Floer.V4.PairExistence.StationaryCoordinateStructure
import all JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube

/-!
# Middle comparison (package C2), part 4: round structure and the chart structure near the centre

* `exists_roundSet_chartBall`: for any chart `ψ` centred at the straightened middle chord of a
  height stage, an open set of `(time, point)` on which the stage complex structure is the round
  product structure (`P.ends_round`), and a closed coordinate ball whose flowed inverse images lie in
  it for every transverse time (the tube lemma of `exists_round_ball`, with `ψ` in place of the
  selected chart).
* `exists_chartPushforward_bounds`: the round structure pushed forward by `ψ` is bounded with its
  derivative on a closed ball around `0`, and continuous at `0`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false


/-- **Round set and chart ball.** -/
theorem exists_roundSet_chartBall {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {s : Finset E} (hs : HeightStage G s)
    (middle : mixedStageChord G (P.data s) s) (ψ : PartialDiffeomorph (sphereProductModel (Dart E))
    𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) (Dart E → UnitSphere)
    (Dart E → EuclideanSpace ℝ (Fin 2)) ∞)
    (hc : middle.val chordStart ∈ ψ.source) (h0 : ψ (middle.val chordStart) = 0) :
    ∃ Wr : Set (ℝ × (Dart E → UnitSphere)), IsOpen Wr ∧
      (∀ p ∈ Wr, (P.data s).complexStructure.tangentEndomorphism p =
        (potentialProductStructure (Dart E)).toEndomorphism p.2) ∧
      ∃ ρ > (0 : ℝ), closedBall (0 : (Dart E → EuclideanSpace ℝ (Fin 2))) ρ ⊆ ψ.target ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : (Dart E → EuclideanSpace ℝ (Fin 2))) ρ,
          (t, chordFlowChartTube (I := sphereProductModel (Dart E)) (P.data s) ψ (t, y)) ∈ Wr := by
  obtain ⟨U, hU, hChord, hJ⟩ := P.ends_round s hs s middle
  let K : Set (ℝ × (Dart E → EuclideanSpace ℝ (Fin 2))) := (univ : Set ℝ) ×ˢ ψ.target
  let f (q : ℝ × (Dart E → EuclideanSpace ℝ (Fin 2))) := (q.1, chordFlowChartTube (I := sphereProductModel (Dart E))
    (P.data s) ψ q)
  have hF : ContinuousOn f K :=
    continuousOn_fst.prodMk
      (chordFlowChartTube_smooth (P.data s)
        (sphereProductForm_isSymplectic (Dart E)).isNondegenerate ψ).continuousOn
  have hO : IsOpen (K ∩ f ⁻¹' U) := hF.isOpen_inter_preimage (isOpen_univ.prod ψ.open_target) hU
  have hzeroT : (0 : (Dart E → EuclideanSpace ℝ (Fin 2))) ∈ ψ.target := h0 ▸ ψ.map_source hc
  have hInv : ψ.symm 0 = middle.val chordStart := by
    rw [← h0]
    exact ψ.toPartialEquiv.left_inv hc
  have hContained : Icc (0 : ℝ) 1 ×ˢ ({0} : Set (Dart E → EuclideanSpace ℝ (Fin 2))) ⊆ K ∩ f ⁻¹' U := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    change t ∈ Icc (0 : ℝ) 1 at ht
    have hy' : y = 0 := mem_singleton_iff.mp hy
    subst y
    refine ⟨⟨mem_univ _, hzeroT⟩, ?_⟩
    have hcf : chordFlow (I := sphereProductModel (Dart E)) (P.data s) 0 t (middle.val chordStart) =
        middle.val (chordParameter t) := by
      have hpar : (chordParameter t).val = t := congrArg Subtype.val
        (show chordParameter t = ⟨t, ht⟩ from projIcc_of_mem zero_le_one ht)
      simpa only [hpar] using
        chord_eq_flow (P.data s) (sphereProductForm_isSymplectic (Dart E)).isNondegenerate middle
          (chordParameter t)
    change f (t, 0) ∈ U
    simpa only [f, chordFlowChartTube, hInv, hcf] using hChord t ht
  obtain ⟨O₁, O₂, _, hO₂, hW, hZ, hSub⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hO hContained
  obtain ⟨ρ, hρ, hBall⟩ :=
    Metric.mem_nhds_iff.mp (hO₂.mem_nhds (hZ (mem_singleton (0 : (Dart E → EuclideanSpace ℝ (Fin 2))))))
  have hClose : closedBall (0 : (Dart E → EuclideanSpace ℝ (Fin 2))) (ρ / 2) ⊆ O₂ :=
    (closedBall_subset_ball (half_lt_self hρ)).trans hBall
  have hSmall : Icc (0 : ℝ) 1 ×ˢ closedBall (0 : (Dart E → EuclideanSpace ℝ (Fin 2))) (ρ / 2) ⊆ K ∩ f ⁻¹' U :=
    fun q hq ↦ hSub ⟨hW hq.1, hClose hq.2⟩
  have hTarget : closedBall (0 : (Dart E → EuclideanSpace ℝ (Fin 2))) (ρ / 2) ⊆ ψ.target := by
    intro y hy
    have ht : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    exact (hSmall (show ((0 : ℝ), y) ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : (Dart E → EuclideanSpace ℝ (Fin 2))) (ρ / 2)
      from ⟨ht, hy⟩)).1.2
  refine ⟨U, hU, hJ, ρ / 2, half_pos hρ, hTarget, fun t ht y hy ↦ ?_⟩
  exact (hSmall (show (t, y) ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : (Dart E → EuclideanSpace ℝ (Fin 2))) (ρ / 2) from ⟨ht, hy⟩)).2

/-- **The chart structure near the centre.** -/
theorem exists_chartPushforward_bounds {E : Type} [Fintype E] (ψ : PartialDiffeomorph (sphereProductModel (Dart E))
    𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) (Dart E → UnitSphere)
    (Dart E → EuclideanSpace ℝ (Fin 2)) ∞)
    (h0 : (0 : (Dart E → EuclideanSpace ℝ (Fin 2))) ∈ ψ.target) :
    ∃ ρ > (0 : ℝ), closedBall (0 : (Dart E → EuclideanSpace ℝ (Fin 2))) ρ ⊆ ψ.target ∧ ∃ B ≥ (0 : ℝ),
      (∀ y ∈ closedBall (0 : (Dart E → EuclideanSpace ℝ (Fin 2))) ρ,
        ‖(potentialProductStructure (Dart E)).chartPushforward ψ.toOpenPartialHomeomorph y‖ ≤ B ∧
        ‖fderiv ℝ ((potentialProductStructure (Dart E)).chartPushforward
          ψ.toOpenPartialHomeomorph) y‖ ≤ B) ∧
      ContinuousAt ((potentialProductStructure (Dart E)).chartPushforward
        ψ.toOpenPartialHomeomorph) 0 := by
  have hJ := contDiffOn_partialChartStructure (potentialProductStructure (Dart E)) ψ
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ψ.open_target 0 h0
  have hClosed : closedBall (0 : (Dart E → EuclideanSpace ℝ (Fin 2))) (r / 2) ⊆ ψ.target :=
    (closedBall_subset_ball (half_lt_self hr)).trans hball
  obtain ⟨B₁, hB₁⟩ := (isCompact_closedBall (0 : (Dart E → EuclideanSpace ℝ (Fin 2))) (r / 2)).exists_bound_of_continuousOn
    (hJ.continuousOn.mono hClosed)
  obtain ⟨B₂, hB₂⟩ := (isCompact_closedBall (0 : (Dart E → EuclideanSpace ℝ (Fin 2))) (r / 2)).exists_bound_of_continuousOn
    ((hJ.continuousOn_fderiv_of_isOpen ψ.open_target (by simp)).mono hClosed)
  have hB : 0 ≤ max B₁ B₂ :=
    (norm_nonneg _).trans ((hB₁ 0 (mem_closedBall_self (half_pos hr).le)).trans
      (le_max_left _ _))
  refine ⟨r / 2, half_pos hr, hClosed, max B₁ B₂, hB, fun y hy ↦
    ⟨(hB₁ y hy).trans (le_max_left _ _), (hB₂ y hy).trans (le_max_right _ _)⟩, ?_⟩
  exact (hJ.continuousOn.continuousAt (ψ.open_target.mem_nhds h0))

end JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle
