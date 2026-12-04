module

public import JainFirst.Pairwise.OrdinaryStagePreglueError
public import JainFirst.Pairwise.TrineHeightGluingOffsetResidual
public import JainFirst.Pairwise.TrineHeightStationaryTube
import all JainFirst.Pairwise.OrdinaryStagePreglueBase
import all JainFirst.Pairwise.OrdinaryStagePreglueBackground
import all JainFirst.Floer.V4.PairExistence.ChordFlowPreglueL4
import all JainFirst.Pairwise.TrineReindexedStrips
import all JainFirst.Pairwise.TrineProductReindex
import all JainFirst.Unconditional.PSS.NarySplitStrips
import all JainFirst.NativeInterface.V2.Strips

/-!
# Original-weight error for the retained empty-stage product preglue

Every original vertex factor contributes its literal physical residual.
The original-dart assembly controls the whole native norm by the finite
sum of these contributions. This estimate uses no whole-product end
nondegeneracy and does not change the selected positive weight.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.OrdinaryStagePreglue

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis
open TrineAmbient TrineReindex NativeTorusWeights
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.PSS

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Iₛ" => sphereProductModel D
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {axes : Dart E → Vec3} {ε : ℝ}
  {F : TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL)

/-- The original product residual is bounded by the sum of the actual
local native residuals of the same retained base packet. -/
theorem BasePregluePacket.residual_norm_le_sum
    {input middle output : mixedStageChord G (P.data ∅) ∅}
    {u : Strip (P.data ∅) middle output} {v : Strip (P.data ∅) input middle} {R : ℝ}
    (B : BasePregluePacket G φ P u v R) {z : Point} (hz : z ∈ Floer.openStrip) :
    ‖(show Fibre from stripResidual (P.data ∅) B.map z)‖ ≤
      ∑ j : V, ‖(show TrineArcFibre from stripResidual (F.data aL) (B.localMap j) z)‖ := by
  classical
  let e := Unconditional.PSS.vertexDartEquiv G φ
  have hBlock (j : V) : blockMapC e j B.map = piMap (B.localMap j) := by
    rw [B.map_eq_assembly, blockMapC_assemble]
  have hResidual (j : V) :
      (show (Fin 3 → EuclideanSpace ℝ (Fin 2)) from
        stripResidual (piData (F.data aL)) (blockMapC e j B.map) z) =
      fun i ↦ stripResidual (P.data ∅) B.map z (e ⟨j, i⟩) := by
    funext i
    unfold stripResidual
    rw [mfderiv_stripMap_blockMap_apply e j B.physical.1 hz,
      stripTimeDerivative_blockMap e (fun _ ↦ piData (F.data aL)) (P.data ∅)
        (base_hamiltonian_split G φ P) j B.physical.1 hz]
    exact congrArg (HAdd.hAdd
      (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap B.map) z (1, 0) (e ⟨j, i⟩)))
      (base_structure_split G φ P z.2 (stripMap B.map z)
        (stripTimeDerivative (P.data ∅) B.map z) j i).symm
  have hTuple (j : V) :
      (show TrineArcFibre from stripResidual (F.data aL) (B.localMap j) z) =
      (stripResidual (P.data ∅) B.map z (e ⟨j, 0⟩),
        (stripResidual (P.data ∅) B.map z (e ⟨j, 1⟩),
          stripResidual (P.data ∅) B.map z (e ⟨j, 2⟩))) := by
    have h := tupleMap_residual (F.data aL) (blockMapC_smooth e j B.physical.1) hz
    change stripResidual (F.data aL) (tupleMap (blockMapC e j B.map)) z =
      mfderiv (sphereProductModel (Fin 3)) I₃ toTuple (stripMap (blockMapC e j B.map) z)
        (stripResidual (piData (F.data aL)) (blockMapC e j B.map) z) at h
    rw [toTuple_derivative] at h
    have hc := congrArg (fun w : Fin 3 → EuclideanSpace ℝ (Fin 2) ↦ (w 0, w 1, w 2))
      (hResidual j)
    have ht : tupleMap (blockMapC e j B.map) = B.localMap j := by
      rw [hBlock, tupleMap_piMap]
    have hl := congrArg (fun f : C(Square, TrineProduct) ↦
      (show TrineArcFibre from stripResidual (F.data aL) f z)) ht
    exact hl.symm.trans (h.trans hc)
  apply (pi_norm_le_iff_of_nonneg
    (Finset.sum_nonneg fun j _ ↦ norm_nonneg _)).2
  intro d
  obtain ⟨⟨j, i⟩, rfl⟩ := e.surjective d
  have hi : ‖stripResidual (P.data ∅) B.map z (e ⟨j, i⟩)‖ ≤
      ‖(show TrineArcFibre from stripResidual (F.data aL) (B.localMap j) z)‖ := by
    rw [hTuple, Prod.norm_def, Prod.norm_def]
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hj : ‖(show TrineArcFibre from stripResidual (F.data aL) (B.localMap j) z)‖ ≤
      ∑ k : V, ‖(show TrineArcFibre from stripResidual (F.data aL) (B.localMap k) z)‖ :=
    Finset.single_le_sum (fun k _ ↦
      norm_nonneg (show TrineArcFibre from stripResidual (F.data aL) (B.localMap k) z))
      (Finset.mem_univ j)
  exact hi.trans hj



/-- The exact empty-stage packet has exponentially small error in every
constructed centre section, at the same original weight. The coefficients
are evaluated on that packet itself, and no residual identity is supplied. -/
theorem exists_basePacket_restored_error {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ κ > (0 : ℝ),
      ∀ (input middle output : mixedStageChord G (P.data ∅) ∅)
        (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle),
      ∃ K > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      ∀ (B : BasePregluePacket G φ P u v R) (a : Dart E → Vec3)
        (T : StripProductTransport ((FullPhysicalPreglue.core G B.physical).straightened a))
        (C : CoefficientSection G φ a (FullPhysicalPreglue.core G B.physical) T (P.data ∅) δ),
      ∃ offset : StripLp (E := Fibre) 4,
        (offset : Point → Fibre) =ᵐ[μ] (fun z ↦ Real.exp (δ * |z.1|) •
          mixedStageCompatibleCoreSpatialZerothResidual G φ a
            (FullPhysicalPreglue.core G B.physical) (P.data ∅).complexStructure (C.background z, 0)) ∧
        ‖C.equation offset 0‖ ≤ K * Real.exp (-(κ * R)) := by
  classical
  obtain ⟨κ, hκ, hEstimate⟩ := exists_trineHeight_family_uniform_fixedChart_weightedResidual
    ε P.local_pos P.local_lt_pi
  refine ⟨κ, hκ, fun input middle output u v ↦ ?_⟩
  let ψ := fun j : V ↦ (baseChart G φ P middle j).chart
  let i := fun j : V ↦ nativeLabelChordEquiv.symm (baseChord G φ P j input)
  let c := fun j : V ↦ nativeLabelChordEquiv.symm (baseChord G φ P j middle)
  let o := fun j : V ↦ nativeLabelChordEquiv.symm (baseChord G φ P j output)
  let U := fun j : V ↦ (nativeLabelStripHomeomorph (x := c j) (y := o j)).symm (baseStrip G φ P j u)
  let Vv := fun j : V ↦ (nativeLabelStripHomeomorph (x := i j) (y := c j)).symm (baseStrip G φ P j v)
  have hBall (j : V) := exists_trineHeight_gluing_round_ball (F.data aL) ε
    (F.height aL) P.local_pos P.local_lt_pi (F.roundEnds aL) (c j) (ψ j)
    (baseChart G φ P middle j).center_mem (baseChart G φ P middle j).center_zero
  choose r hr hTargetBall hRound using hBall
  have hFrame (j : V) := exists_trineChordFlowChartTube_frameNormBounds (F.data aL)
    ambientForm_nondegenerate (ψ j) (hTargetBall j)
  choose M hM hFrame using hFrame
  have hE (j : V) := hEstimate (F.data aL) (F.height aL) (F.roundEnds aL)
    (i j) (c j) (o j) (U j) (Vv j) (ψ j)
    (baseChart G φ P middle j).center_mem (baseChart G φ P middle j).center_zero δ hδ
  choose K hK hE using hE
  let K₀ := 1 + ∑ j : V, M j * K j
  have hK₀ : 0 < K₀ := add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM j).le (hK j).le)
  have hBuffer (j : V) := eventually_chordFlowPreglue_coordinate_buffer (F.data aL)
    isSymplectic_trineProductForm (U j) (Vv j) (ψ j)
    (baseChart G φ P middle j).center_mem (baseChart G φ P middle j).center_zero (hr j)
  refine ⟨K₀, hK₀, ?_⟩
  filter_upwards [Filter.eventually_all.2 hE, Filter.eventually_all.2 hBuffer] with R hER hBR
  intro B a T C
  choose e he heNorm using hER
  let η := fun j : V ↦ chordFlowChartPreglueCoordinate (F.data aL)
    isSymplectic_trineProductForm (U j) (Vv j) (ψ j) R
  have hBound : ∀ᵐ z ∂μ,
      ‖Real.exp (δ * |z.1|) •
        mixedStageCompatibleCoreSpatialZerothResidual G φ a (FullPhysicalPreglue.core G B.physical)
          (P.data ∅).complexStructure (C.background z, 0)‖ ≤ ∑ j : V, M j * ‖e j z‖ := by
    filter_upwards [Filter.eventually_all.2 he,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hez hz
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), C.centreResidual_norm hz]
    by_cases hwz : z ∈ chordPreglueWindow
    · have hBZ : z ∈ chordPreglueBuffer :=
        ⟨⟨by linarith [hwz.1.1], by linarith [hwz.1.2]⟩, Ioo_subset_Icc_self hwz.2⟩
      refine (mul_le_mul_of_nonneg_left (B.residual_norm_le_sum G φ P hz)
        (Real.exp_nonneg _)).trans ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      have hη : η j z ∈ closedBall 0 (r j) := ball_subset_closedBall (hBR j z hBZ).2.2
      have hT : MapsTo (η j) chordPreglueBuffer (ψ j).target :=
        fun w hw ↦ hTargetBall j (ball_subset_closedBall (hBR j w hw).2.2)
      have hPhys := chordFlowPreglue_neckResidual (F.data aL) isSymplectic_trineProductForm
        (U j) (Vv j) (ψ j) R (B.localMap j) (B.local_map_eq j)
        (fun w hw ↦ ⟨(hBR j w hw).1, (hBR j w hw).2.1, hT hw⟩)
        hwz (hT hBZ) triangleProductStructure
        (hRound j z.2 (Ioo_subset_Icc_self hwz.2) (η j z) hη)
      have hCompare := (hFrame j z.2 (Ioo_subset_Icc_self hwz.2) (η j z) hη
        (show TrineArcFibre from stripResidual (F.data aL) (B.localMap j) z)).2
      change ‖(show TrineArcFibre from stripResidual (F.data aL) (B.localMap j) z)‖ ≤
        M j * ‖chordFlowChartTubeFrame (F.data aL) ambientForm_nondegenerate (ψ j)
          z.2 (η j z) (hT hBZ) (stripResidual (F.data aL) (B.localMap j) z)‖ at hCompare
      rw [hPhys] at hCompare
      rw [hez j, weightedChartPreglueResidual, indicator_of_mem hwz, norm_smul,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left hCompare (Real.exp_nonneg _)).trans_eq (by
        simp only [chartPreglueJetMap]
        ring)
    · have hOut : 1 < |z.1| := by
        by_contra h
        exact hwz ⟨abs_le.mp (le_of_not_gt h), hz⟩
      have hZero := B.physical.2.2.2.2.2.2.2 z hz hOut
      change Real.exp (δ * |z.1|) * ‖(show Fibre from stripResidual (P.data ∅) B.map z)‖ ≤ _
      rw [hZero, norm_zero, mul_zero]
      exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hM j).le (norm_nonneg _)
  obtain ⟨offset, hOffset, hOffsetNorm⟩ := C.exists_offset_of_finite_norm_bound e M
    (fun j ↦ (hM j).le) hBound
  refine ⟨offset, hOffset, hOffsetNorm.trans ?_⟩
  calc
    _ ≤ ∑ j : V, M j * (K j * Real.exp (-(κ * R))) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (heNorm j) (hM j).le
    _ = (∑ j : V, M j * K j) * Real.exp (-(κ * R)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ K₀ * Real.exp (-(κ * R)) :=
      mul_le_mul_of_nonneg_right (by dsimp only [K₀]; linarith) (Real.exp_nonneg _)

end JainFirst.Pairwise.OrdinaryStagePreglue
