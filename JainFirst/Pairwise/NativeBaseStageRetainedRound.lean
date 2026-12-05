module

public import JainFirst.Unconditional.OrdinaryStage.RoundBoundary
public import JainFirst.Pairwise.OrdinaryStageBaseEndNondegenerate
public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle.Round
import all JainFirst.Pairwise.NativeLabelEquiv
import all JainFirst.Floer.V4.PairExistence.StationaryChordFlowTube

/-!
# Actual round neighborhoods of the complete base chord graphs

The original local family's protected frozen balls are open neighborhoods
of its actual height endpoints for every time. Their finite vertex pullback
therefore gives an open spacetime neighborhood of each complete original
base chord on which the original graph complex structure is the round
product structure. This is stronger than equality merely along the chord.

A compact time-interval argument then puts a full chord-flow chart tube in
that neighborhood. The datum, chord, Hamiltonian flow and chart are retained
literally; no spectral gap, inverse or regularity assumption is introduced.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeBaseStageRetained

open Floer Floer.V4 NativeInterface.V2 GraphCoefficients TrineAmbient TrineReindex
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.PSS

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

/-- Pointwise local roundness is preserved by the exact trine reindexing. -/
theorem piData_structure_eq_potentialProduct_at
    (D : StripData trineProductForm) (t : ℝ) (y : Fin 3 → UnitSphere)
    (hD : D.complexStructure.tangentEndomorphism (t, toTuple y) =
      triangleProductStructure.toEndomorphism (toTuple y)) :
    (piData D).complexStructure.tangentEndomorphism (t, y) =
      (potentialProductStructure (Fin 3)).toEndomorphism y := by
  have hP : potentialProductStructure (Fin 3) = SmoothAlmostComplexStructure.pullback
      coordinateDiffeomorph triangleProductStructure := by
    rw [trineCoordinateDiffeomorph_eq_triangleCoordinates]
    exact JainFirst.Native.BlockG.pullback_triangleProductStructure.symm
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hinj := (coordinateDiffeomorph.isInvertible_mfderiv (by simp) (x := y)).injective
  change Function.Injective
    (mfderiv (sphereProductModel (Fin 3))
      (ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) toTuple y) at hinj
  apply hinj
  rw [piData_structure, hD, hP]
  exact (SmoothAlmostComplexStructure.mfderiv_pullback_apply
    coordinateDiffeomorph triangleProductStructure y v).symm

/-- The actual protected base datum is round on open neighborhoods of the
entire graphs of its original chords. This is the original compatible-core
round-end predicate, with no restriction to proper stages. -/
theorem base_roundEnds
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes₀ : Dart E → Vec3} {ε : ℝ}
    {F : TrineKleinHilbertHeightFamily ε} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes₀ F aL) :
    MixedStageCompatibleCoreRoundEnds G (P.data ∅) ∅ := by
  classical
  rw [P.base]
  intro g
  let e := JainFirst.Unconditional.PSS.vertexDartEquiv G φ
  let A := vertexProductStripData G φ (fun _ : V ↦ F.data aL)
  have hHam : ∀ t x, A.hamiltonian (t, x) =
      0 + ∑ v : V, (piData (F.data aL)).hamiltonian (t, blockRestrict e v x) := by
    intro t x
    rw [vertexProductStripData_hamiltonian, zero_add]
  let c (v : V) := nativeLabelChordEquiv.symm (tupleChord (F.data aL)
    (chordRestrict e (fun _ ↦ piData (F.data aL)) A hHam
      (mem_vertexConstraint_iff G φ) (mem_base_torus G φ) v g))
  choose k hk using fun v : V ↦
    (prescribedHeightChord_bijective (F.data aL) ε (F.height aL)
      P.local_pos P.local_lt_pi).surjective (c v)
  let U : Set (Dart E → UnitSphere) := ⋂ v : V,
    (fun x ↦ toTuple (blockRestrict e v x)) ⁻¹'
      ball (globalArcEndPoint (k v).1 (k v).2) F.frozenRadius
  have hU : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro v
    exact isOpen_ball.preimage
      ((contMDiff_toTuple.comp (contMDiff_blockRestrict e v)).continuous)
  refine ⟨(univ : Set ℝ) ×ˢ U, isOpen_univ.prod hU, ?_, ?_⟩
  · intro t _
    refine ⟨mem_univ _, mem_iInter.2 fun v ↦ ?_⟩
    have hp := congrArg (fun q : HamiltonianChord (F.data aL) globalTrine globalEquators ↦
      q.val (chordParameter t)) (hk v)
    change globalArcEndPoint (k v).1 (k v).2 = toTuple (blockRestrict e v (g.val (chordParameter t))) at hp
    change toTuple (blockRestrict e v (g.val (chordParameter t))) ∈
      ball (globalArcEndPoint (k v).1 (k v).2) F.frozenRadius
    rw [← hp]
    exact mem_ball_self F.frozenRadius_pos
  · rintro ⟨t, x⟩ hx
    refine ContinuousLinearMap.ext fun w ↦ ?_
    funext d
    obtain ⟨⟨v, i⟩, rfl⟩ := e.surjective d
    have hv : toTuple (blockRestrict e v x) ∈
        ball (globalArcEndPoint (k v).1 (k v).2) F.frozenRadius :=
      mem_iInter.1 hx.2 v
    have hJ : (F.data aL).complexStructure.tangentEndomorphism
        (t, toTuple (blockRestrict e v x)) =
        triangleProductStructure.toEndomorphism (toTuple (blockRestrict e v x)) :=
      F.frozen aL (t, toTuple (blockRestrict e v x))
        (mem_iUnion.mpr ⟨k v, ball_subset_closedBall hv⟩)
    rw [vertexProductStripData_structure,
      piData_structure_eq_potentialProduct_at (F.data aL) t (blockRestrict e v x) hJ]
    change potentialProductStructure (Fin 3) _ _ i = potentialProductStructure (Dart E) x w _
    rw [JainFirst.Native.Slice.Block.productStructure_apply,
      JainFirst.Native.Slice.Block.productStructure_apply]
    rfl

/-- Every supplied chart of the original base chord has a positive closed
chart ball whose complete original flow tube lies in the constructed round
neighborhood. The chart and the original chord are not selected again. -/
theorem exists_base_roundSet_chartBall {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {ε : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily ε} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL)
    (middle : mixedStageChord G (P.data ∅) ∅) (ψ : PartialDiffeomorph (sphereProductModel (Dart E))
    𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) (Dart E → UnitSphere)
    (Dart E → EuclideanSpace ℝ (Fin 2)) ∞)
    (hc : middle.val chordStart ∈ ψ.source) (h0 : ψ (middle.val chordStart) = 0) :
    ∃ Wr : Set (ℝ × (Dart E → UnitSphere)), IsOpen Wr ∧
      (∀ p ∈ Wr, (P.data ∅).complexStructure.tangentEndomorphism p =
        (potentialProductStructure (Dart E)).toEndomorphism p.2) ∧
      ∃ ρ > (0 : ℝ), closedBall (0 : (Dart E → EuclideanSpace ℝ (Fin 2))) ρ ⊆ ψ.target ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : (Dart E → EuclideanSpace ℝ (Fin 2))) ρ,
          (t, chordFlowChartTube (I := sphereProductModel (Dart E)) (P.data ∅) ψ (t, y)) ∈ Wr := by
  obtain ⟨U, hU, hChord, hJ⟩ := base_roundEnds G φ P middle
  let K : Set (ℝ × (Dart E → EuclideanSpace ℝ (Fin 2))) := (univ : Set ℝ) ×ˢ ψ.target
  let f (q : ℝ × (Dart E → EuclideanSpace ℝ (Fin 2))) := (q.1, chordFlowChartTube (I := sphereProductModel (Dart E))
    (P.data ∅) ψ q)
  have hF : ContinuousOn f K :=
    continuousOn_fst.prodMk
      (chordFlowChartTube_smooth (P.data ∅)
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
    have hcf : chordFlow (I := sphereProductModel (Dart E)) (P.data ∅) 0 t (middle.val chordStart) =
        middle.val (chordParameter t) := by
      have hpar : (chordParameter t).val = t := congrArg Subtype.val
        (show chordParameter t = ⟨t, ht⟩ from projIcc_of_mem zero_le_one ht)
      simpa only [hpar] using
        chord_eq_flow (P.data ∅) (sphereProductForm_isSymplectic (Dart E)).isNondegenerate middle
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

end JainFirst.Pairwise.NativeBaseStageRetained
