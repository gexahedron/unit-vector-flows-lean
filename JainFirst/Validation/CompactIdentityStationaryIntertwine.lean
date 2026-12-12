module

public import JainFirst.Validation.CompactIdentityStationaryTube
public import JainFirst.Validation.CompactIdentityNativeSymbol
public import JainFirst.Floer.V4.PairExistence.SpatialTubeHamiltonianIntertwining
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube

/-! Exact geometric first-order comparison of the two zero-state jets
under the legal clock-frame gauge. No coefficient drop or inverse claim.
Compiler not run. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CompactIdentityFace

open JainFirst.Pairwise Floer Floer.V4 NativeInterface.V2 Analysis
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationSection
  Unconditional.ContinuationIdentityFace Unconditional.RelativeIdentityRegularity
  Native.Slice.Block Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 6500000

local instance compactIdentityIntertwineFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)

variable {Edge : Type} [Fintype Edge]
local notation "D" => Dart Edge
local notation "Target" => D → UnitSphere
local notation "Model" => sphereProductModel D
local notation "Form" => sphereProductForm D
local notation "Fibre" => D → R²
local notation "Ambient" => D → Vec3
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {A B : StripData Form}
  {Qf : CompactContinuationFamily (E := Edge) A B}
  {Qr : CompactContinuationFamily (E := Edge) B A}
  {bf br c : HilbertParameters}
  {j₀ : SmoothEmbedding I₀ Model ∞ N₀ Target}
  {j₁ : SmoothEmbedding I₁ Model ∞ N₁ Target}
  {L₀ L₁ : Set Target} {input output : HamiltonianChord A L₀ L₁}
  {u : ContinuationStrip (selectedCompactRelativeData Qf Qr bf br 0 c)
    (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val}
  {δ : ℝ}


variable (P : RetainedCompactSectionConstruction Qf Qr bf br (0,c) j₀ j₁ u δ)
  (K : FixedSphereProductReadoutGeometry P.reference)
  (hMap : ∀ q : Square, u.map q = input.val q.2)

local notation "F" => K.ambientFrame
local notation "G" => compactIdentity_clockFrozenFrame P K hMap
local notation "T" => K.physicalCompactTube


local notation "T'" => compactIdentity_clockFrozenCompactTube P K hMap
local notation "S" => P.reference.tube
local notation "Trace" =>
  cobordismFixedBoundaryTracePlanes j₀ j₁ u.map G.frame u.atLower u.atUpper

/-- The first-jet comparison uses both actual derivative columns of each
field and the full Hamiltonian at the identical original physical zero. -/
theorem compactIdentity_clockFrozen_shiftedPairFirstJet
    (S' : SpatialStripTube Model (M := Target) δ Trace)
    (hT' : S'.compactTube = T'.tube)
    (hMap' : S'.map 0 = u.map)
    (hG₀ : ∀ w a (h0 : (0 : Fibre) ∈ ball 0 S'.radius),
      ((S'.tube_frame w 0 h0).symm a : Fibre) =
        (G.frame (stripParameter w.1,chordParameter w.2) a : Fibre))
    {z : Point} (hz : z ∈ Floer.openStrip) (j : Fibre × Fibre × Fibre) :
    S'.shiftedPairFirstJet A (fun _ ↦ (0 : Fibre)) z
      (stripFibreJetField (ambientFrameGauge F G) z j) =
      ambientFrameGauge F G z (S.shiftedPairFirstJet A (fun _ ↦ (0 : Fibre)) z j) := by
  have hSame (w : Point) (_ : w ∈ Floer.closedStrip) :
      S.tube (w, (0 : Fibre)) = S'.tube (w, (0 : Fibre)) := by
    rw [← S.compactTube_pullback, ← S'.compactTube_pullback, K.tube_compact_eq, hT',
      T.center_eq, T'.center_eq]
  have hFrame (w : Point) (_ : w ∈ Floer.closedStrip) :
      ambientFrameGauge F G w =
        (S'.tube_frame w 0 (mem_ball_self S'.radius_pos)).toContinuousLinearMap.comp
          (S.tube_frame w 0 (mem_ball_self S.radius_pos)).symm.toContinuousLinearMap := by
    let q : Square := (stripParameter w.1,chordParameter w.2)
    have hF' : (S.tube_frame w 0 (mem_ball_self S.radius_pos)).symm =
        (F.frame q : Fibre ≃L[ℝ] Fibre) := by
      ext a
      exact K.tube_frame_zero w a (mem_ball_self S.radius_pos)
    have hG' : (S'.tube_frame w 0 (mem_ball_self S'.radius_pos)).symm =
        (G.frame q : Fibre ≃L[ℝ] Fibre) := by
      ext a
      exact hG₀ w a (mem_ball_self S'.radius_pos)
    apply ContinuousLinearMap.ext
    intro a
    rw [ambientFrameGauge_apply, ContinuousLinearMap.comp_apply, hF', ← hG',
      ContinuousLinearEquiv.symm_symm]
  have hR : continuationNativeResidual (selectedCompactRelativeData Qf Qr bf br 0 c)
      (S'.map 0) z = 0 := by
    rw [hMap']
    exact u.equation z hz
  have hEq := S'.continuationZerothResidualInFrame_eq_framed_origin
    (selectedCompactRelativeData Qf Qr bf br 0 c) hz
  rw [hR, map_zero, selectedCompactRelativeData_identity, identity_zeroth] at hEq
  have hZero' : S'.shiftedPairResidual (fun _ ↦ (0 : Fibre)) A z 0 = 0 := by
    simpa only [SpatialStripTube.shiftedPairResidual, fderivWithin_const,
      ContinuousLinearMap.zero_apply, map_zero, zero_add, add_zero] using hEq
  have hN : Floer.closedStrip ∈ 𝓝 z :=
    Filter.mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
      (fun _ hw ↦ Ioo_subset_Icc_self hw)
  have hDiff : DifferentiableAt ℝ (ambientFrameGauge F G) z :=
    (((ambientFrameGauge_smooth F G) z (Ioo_subset_Icc_self hz)).contDiffAt hN).differentiableAt
      (by simp)
  exact S.shiftedPairFirstJet_intertwines S' A (fun _ ↦ (0 : Fibre)) (fun _ ↦ (0 : Fibre))
    (sphereProductForm_isSymplectic D).isNondegenerate contDiffOn_const contDiffOn_const
    (fun _ _ ↦ mem_ball_self S.radius_pos) (fun _ _ ↦ mem_ball_self S'.radius_pos)
    hSame (ambientFrameGauge F G) hz hDiff hFrame
    (compactIdentity_shiftedPairResidual_zero P hz) hZero' j

end JainFirst.Unconditional.CompactIdentityFace
