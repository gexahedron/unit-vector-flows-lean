module

public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseLocalModels
public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseColumns
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseSlicedAlgebra

/-! A uniformly bounded inverse to the ordinary retained derivative on
the actual two-phase slice of one original isolated broken pair. The
physical columns are built, not postulated; the middle kernel is zero
and both original signed exteriors have at most rank one. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

open Floer NativeInterface.V2 Analysis Native.StripAnalysis JainFirst.Native.Slice.Block
open TrineAmbient.PhysicalPhaseSlices NativeOrdinaryPhysicalPhaseSlices NativeOrdinaryTwistedSpliceSource
open NativeBaseStage NativeBaseStageRetained
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageGluing.RightInverse
open Unconditional.StageGluing.Frames.NeckContinuity (NeckRay)
open Unconditional.StageGluing.RightInverse.Retained
open Unconditional.StageGluing.RightInverse.Retained.Comparison

open Unconditional.StageRegularity

open JainFirst.StripGluing

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict openStrip : Measure Point)

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes₀ F aL) {rate δ cap : ℝ}
  (hw : StageWeight G φ P δ) {s : Finset E}
  {input middle output : mixedStageChord G (P.data s) s}
  (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)

local notation "W" => retainedFrames G φ hw u v
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Y" => StripLp (E := Fibre) 4
local notation "B" R:max => RetainedFrames.restored W (R : ℝ) (Subtype.property R)
local notation "Z" R:max => restoredPlanes (B R)

variable {G φ P hw u v} in
/-- The literal native inverse of the pair, with a bound fixed before
all its neck lengths; its augmented isomorphism is unscaled. -/
structure OrdinaryMemberPhaseSliceInverse (W₀ : RetainedFrames G φ hw u v)
    (C₀ : OriginalPairPhysicalPhaseSlices W₀) where
  bound : ℝ
  bound_pos : 0 < bound
  neck : ℝ
  phase_neck : C₀.neck ≤ neck
  inverse : ∀ (R : NeckRay W₀), neck ≤ R.val →
    let D : StripW1p δ (literalPlanes W₀ R) 4 →L[ℝ] Y :=
      fderiv ℝ (W₀.restored R.val R.property).nativeChart.sectionMap 0
    ∃ Q : Y →L[ℝ] StripW1p δ (literalPlanes W₀ R) 4,
      D.comp Q = ContinuousLinearMap.id ℝ Y ∧
      Q.range = C₀.slice R ∧ InjOn D (C₀.slice R : Set (StripW1p δ (literalPlanes W₀ R) 4)) ∧
      (D.prod (C₀.phaseMap R)).IsInvertible ∧ ‖Q‖ ≤ bound

/-- All analytic estimates are at the actual restored equation and the
actual selected two physical tests of the member, without changing its
weight, phase map, component representatives or axes. -/
theorem nonempty_ordinaryMemberPhaseSliceInverse
    (C : OriginalPairPhysicalPhaseSlices W)
    (hreg : AllStripsRegular G φ P hw)
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hcap : BaseModelWeightCap G φ ε cap) (hcapδ : δ < cap)
    (hu : u.Nonstationary) (hv : v.Nonstationary)
    (huI : IsOpen ({stripPoint (P.data s) middle output ⟨u,hu⟩} : Set (StripModuli middle output)))
    (hvI : IsOpen ({stripPoint (P.data s) input middle ⟨v,hv⟩} : Set (StripModuli input middle))) :
    Nonempty (OrdinaryMemberPhaseSliceInverse W C) := by
  classical
  obtain ⟨Mo,N,D,J,hAl,hAr,hJ,hFd,hDs,hKer⟩ :=
    exists_actualOrdinaryLocalModels hreg hPacket hcap hcapδ hu hv huI hvI
  let X := ordinaryLocalPlanes Mo N
  let A := ordinaryLocalSymbols Mo N
  obtain ⟨K,_,hK,_,hPatches⟩ := exists_exact_twoWayCutoffComparison_of_patches W X A D hDs
  obtain ⟨M₀,hM₀,hFull⟩ := exists_retainedRightInverse_of_patches W X A (fun i ↦ ⟨J i,hJ i⟩) D
  obtain ⟨Bc,hBc,hBound⟩ := exists_uniform_scaledOrdinaryPhaseOnRestored_bound W C
  have haL : |-δ| ≤ δ := by rw [abs_neg,abs_of_pos hw.1]
  have haR : |δ| ≤ δ := by rw [abs_of_pos hw.1]
  obtain ⟨γL,hγL,hEndL⟩ := exists_retained_ambientEndJets G φ P hw (stage := s) (i := middle) (o := output) hPacket
  obtain ⟨γR,hγR,hEndR⟩ := exists_retained_ambientEndJets G φ P hw (stage := s) (i := input) (o := middle) hPacket
  obtain ⟨qL,hqL,_,hQL⟩ := exists_exterior_directionalOrbit (P := P) (stage := s) Mo.left (W).hamiltonian_eq
    hu hγL hEndL (-δ) haL
  obtain ⟨qR,hqR,_,hQR⟩ := exists_exterior_directionalOrbit (P := P) (stage := s) Mo.right (W).hamiltonian_eq
    hv hγR hEndR δ haR
  let m := ordinaryPhaseMass C.left (leftPhysicalTranslation W) +
    ordinaryPhaseMass C.right (rightPhysicalTranslation W)
  let q := ‖qL‖ + ‖qR‖
  let C₀ := (Real.exp |δ| * (1 + |δ|)) * K * q
  let C₁ := Real.exp |δ| * q
  let c₀ := K * ∑ i : Fin 3, ‖J i‖
  let c₁ := Bc * (M₀ * C₁)
  have hc₀ : 0 ≤ c₀ := by dsimp [c₀]; positivity
  have hc₁ : 0 ≤ c₁ := by dsimp [c₁,C₁,q]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀,q]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁,q]; positivity
  let k := 1 + c₀ + c₁
  have hk : 0 < k := by dsimp [k]; positivity
  let η := (8*k)⁻¹
  have hη : 0 < η := inv_pos.mpr (by positivity)
  have hkη : k * η = 1/8 := by dsimp [η]; field_simp [hk.ne']
  have hη₀ : c₀ * η ≤ 1/8 :=
    (mul_le_mul_of_nonneg_right (by dsimp [k]; linarith : c₀ ≤ k) hη.le).trans_eq hkη
  have hη₁ : c₁ * η ≤ 1/8 :=
    (mul_le_mul_of_nonneg_right (by dsimp [k]; linarith : c₁ ≤ k) hη.le).trans_eq hkη
  have hηle : η ≤ 1 := by
    have hh := (mul_le_mul_of_nonneg_right (by dsimp [k]; linarith : 1 ≤ k) hη.le).trans_eq hkη
    linarith
  let M := (1 + (2 * (C₀ + M₀ * C₁)) * Bc) * M₀
  have hM : 0 < M := by dsimp [M]; positivity
  let R₀ := max 16 (max (2 * C.width) (4 * δ * m))
  obtain ⟨T,hT⟩ := eventually_atTop.1
    ((hPatches η hη).and (hFull.and (eventually_ge_atTop R₀)))
  refine ⟨⟨M,hM,max C.neck T,le_max_left _ _,fun R hR ↦ ?_⟩⟩
  obtain ⟨hP,hBase,hR₀⟩ := hT R.val ((le_max_right _ _).trans hR)
  have hRpos : 0 < R.val := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 16)
    ((le_max_left _ _).trans hR₀)
  have hWidth : 2 * C.width ≤ R.val :=
    ((le_max_left (2 * C.width) (4 * δ * m)).trans (le_max_right 16 _)).trans hR₀
  have hPhaseWidth : 4 * δ * m ≤ R.val :=
    ((le_max_right (2 * C.width) (4 * δ * m)).trans (le_max_right 16 _)).trans hR₀
  obtain ⟨b,c,hb,hc,hPart,hB,hForward,hReverse⟩ := hP R.property
  obtain ⟨Q,hQ,hQBound⟩ := hBase R.property
  let shift (i : Fin 3) : ℝ := (![(R : ℝ),0,-(R : ℝ)] : Fin 3 → ℝ) i
  have hSmallCut : (∑ i, ‖nativeFibrePatch 4 (shift i) (b i)‖ * (‖J i‖ * η)) ≤ 1/2 := by
    calc
      _ ≤ ∑ i, K * (‖J i‖ * η) := Finset.sum_le_sum (fun i _ ↦
        mul_le_mul_of_nonneg_right ((norm_nativeFibrePatch_le 4 (shift i) (b i)).trans (hB i).1)
          (mul_nonneg (norm_nonneg (J i)) hη.le))
      _ = c₀ * η := by
        dsimp [c₀]
        rw [Finset.mul_sum,Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 1/2 := hη₀.trans (by norm_num)
  obtain ⟨hFin,hDim⟩ := restoredKernel_bound_of_reverse_cutoffs W R.property X A shift b c J
    hJ hFd hKer hPart η hη.le hReverse hSmallCut
  have hReadL (z : Point) : (b 0).toFun z = threeStripSourceWeight R.val 0 z.1 •
      ((shiftedOn_left W Mo R.val R.property).align (-1)).symm.toContinuousLinearMap := by
    rw [hb 0]
    exact congrArg (fun A : Fibre →L[ℝ] Fibre ↦ threeStripSourceWeight R.val 0 z.1 • A)
      (hAl R.val R.property z)
  have hReadR (z : Point) : (b 2).toFun z = threeStripSourceWeight R.val 2 z.1 •
      ((shiftedOn_right W Mo R.val R.property).align 1).symm.toContinuousLinearMap := by
    rw [hb 2]
    exact congrArg (fun A : Fibre →L[ℝ] Fibre ↦ threeStripSourceWeight R.val 2 z.1 • A)
      (hAr R.val R.property z)
  obtain ⟨U,hU,hDU,hPhase⟩ := exists_ordinaryPhysicalColumns W C Mo R hRpos hWidth
    (b 0) (b 2) hReadL hReadR qL qR hQL hQR hqL hqR hK hη.le
    (hB 0).1 (hB 2).1 (hForward 0) (hForward 2)
  let Λ := scaledOrdinaryPhaseOnRestored W C R
  let L := spliceDerivative (B R)
  have hΛ : ‖Λ‖ ≤ Bc := hBound R hRpos.le
  have hErr : ‖Λ.comp U - ContinuousLinearMap.id ℝ Point‖ ≤ 1/4 := by
    refine hPhase.trans ?_
    change (δ / R.val) * m ≤ _
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hRpos).mpr (by linarith)
  have hDU' : ‖L.comp U‖ ≤ C₁ * η := hDU.trans_eq (by dsimp [C₁,q]; ring)
  have hSmall : ‖Λ.comp U - ContinuousLinearMap.id ℝ Point‖ +
      ‖Λ‖ * (‖Q‖ * ‖L.comp U‖) ≤ 1/2 := by
    have hh : ‖Λ‖ * (‖Q‖ * ‖L.comp U‖) ≤ c₁ * η := by
      calc
        _ ≤ Bc * (M₀ * (C₁ * η)) := by
          exact mul_le_mul hΛ (mul_le_mul hQBound hDU' (norm_nonneg (L.comp U)) hM₀.le)
            (mul_nonneg (norm_nonneg Q) (norm_nonneg (L.comp U))) hBc.le
        _ = _ := by dsimp [c₁]; ring
    exact (add_le_add hErr (hh.trans hη₁)).trans (by norm_num)
  let : CompleteSpace (StripW1p δ (Z R) 4) := Submodule.topologicalClosure.completeSpace _
  obtain ⟨I,hI,hIR,hInject,hAug,_,hIn⟩ :=
    exists_quantitative_physicalSliceInverse L Q Λ U hQ hFin hDim hSmall
  have hIbound : ‖I‖ ≤ M := by
    refine hIn.trans ?_
    have hDU'' : ‖L.comp U‖ ≤ C₁ := hDU'.trans (mul_le_of_le_one_right hC₁ hηle)
    have hProduct : ‖Q‖ * ‖L.comp U‖ ≤ M₀ * C₁ :=
      mul_le_mul hQBound hDU'' (norm_nonneg (L.comp U)) hM₀.le
    have hColumns : ‖U‖ ≤ C₀ := hU
    have hLift : 2 * (‖U‖ + ‖Q‖ * ‖L.comp U‖) * ‖Λ‖ ≤ 2 * (C₀ + M₀ * C₁) * Bc :=
      mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hColumns hProduct) (by norm_num))
        hΛ (norm_nonneg Λ) (by positivity)
    dsimp [M]
    exact mul_le_mul (add_le_add (show (1 : ℝ) ≤ 1 from le_rfl) hLift) hQBound (norm_nonneg Q) (by positivity)
  exact exists_literal_inverse_of_scaled W C R M I hI hIR hInject hAug hIbound

end JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.nonempty_ordinaryMemberPhaseSliceInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.nonempty_ordinaryMemberPhaseSliceInverse
