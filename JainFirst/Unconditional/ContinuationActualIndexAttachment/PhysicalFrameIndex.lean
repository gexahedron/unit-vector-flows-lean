module

public import JainFirst.Unconditional.ContinuationActualIndexAttachment.PhysicalFrameChange
import all JainFirst.Native.StripAnalysis.FibrePartition
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Index invariance for two physical readouts of one strip

A change of the original physical frames preserves the two trace
conditions and intertwines the completed operators.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField)
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 160000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "ν" => volume.restrict (Floer.openStrip : Set Point)

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ}
  {P Q : Bool → ℝ → Submodule ℝ E}

local instance : ProperSpace E := FiniteDimensional.proper ℝ E

open JainFirst.Pairwise.NativeSelectedContinuationSection

variable {A X Y : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A}
  {S : SpatialStripTube I (M := M) δ P} {U : SpatialStripTube I (M := M) δ Q}

local notation "Jet" => X × (Point →L[ℝ] X)

open JainFirst.Native.Slice.Block (stripFibreFieldTransport_ae)

variable (R : PhysicalReadout i S X) (R' : PhysicalReadout i U Y)

/-- At the same solution, both inverse frames read the original
linearized boundary conditions. -/
def SameTraces (S : SpatialStripTube I (M := M) δ P) (U : SpatialStripTube I (M := M) δ Q) : Prop :=
  ∀ s : ℝ, (∀ a, S.frame 0 (s,0) a ∈ P false s ↔ U.frame 0 (s,0) a ∈ Q false s) ∧
    (∀ a, S.frame 0 (s,1) a ∈ P true s ↔ U.frame 0 (s,1) a ∈ Q true s)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
theorem center_frame (z : Point) (hz : z ∈ closedStrip) :
    (S.frame 0 z : E ≃L[ℝ] E) = S.tube_frame z 0 (mem_ball_self S.radius_pos) := by
  classical
  let e (a : E) : E ≃L[ℝ] E :=
    if ha : a ∈ ball 0 S.radius then S.tube_frame z a ha else ContinuousLinearEquiv.refl ℝ E
  have he (a : E) (ha : a ∈ ball 0 S.radius) : e a = S.tube_frame z a ha := by
    simp only [e,dite_eq_left ha]
  have hz₀ : S.fullBoundedValue 0 z = 0 := by rw [_root_.map_zero]; rfl
  have h₀ : S.fullBoundedValue 0 z ∈ ball 0 S.radius := by rw [hz₀]; exact mem_ball_self S.radius_pos
  rw [S.frame_eq_tubeFrame_fullBoundedValue S.zero_mem_region hz h₀,
    ← he _ h₀,hz₀,he 0 (mem_ball_self S.radius_pos)]

omit [I.Boundaryless] [IsManifold I ∞ M] in
theorem frameChange_apply (h : S.map 0 = U.map 0) {z : Point} (hz : z ∈ closedStrip) (a : E) :
    frameChange R R' z a = U.frame 0 z ((S.frame 0 z).symm a) := by
  rw [frameChange_eq R R' h z hz,← center_frame z hz,← center_frame z hz]
  rfl

def physicalFibreMap (h : S.map 0 = U.map 0) (ht : SameTraces S U) : StripFibreMap P Q where
  toFun := frameChange R R'
  smooth := (frameChange_bounds R R').1
  valueBound := (frameChange_bounds R R').2.1
  jetBound := (frameChange_bounds R R').2.2
  mapsPlanes := by
    intro s
    constructor
    · intro a ha
      rw [frameChange_apply R R' h (show (s,(0 : ℝ)) ∈ closedStrip from left_mem_Icc.mpr zero_le_one)]
      exact ((ht s).1 _).mp (by rwa [ContinuousLinearEquiv.apply_symm_apply])
    intro a ha
    rw [frameChange_apply R R' h (show (s,(1 : ℝ)) ∈ closedStrip from right_mem_Icc.mpr zero_le_one)]
    exact ((ht s).2 _).mp (by rwa [ContinuousLinearEquiv.apply_symm_apply])

omit [I.Boundaryless] [IsManifold I ∞ M] in
theorem frameChange_leftInverse (h : S.map 0 = U.map 0) :
    ∀ᵐ z ∂ν, ∀ a, frameChange R' R z (frameChange R R' z a) = a := by
  filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz a
  have hc : z ∈ closedStrip := Ioo_subset_Icc_self hz
  rw [frameChange_apply R' R h.symm hc,frameChange_apply R R' h hc,
    ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.apply_symm_apply]

include R R' in
theorem physicalFrame_index (D : ContinuationData form) (hω : form.IsNondegenerate)
    {lower upper : ChordInterval → Set M} {x y : C(ChordInterval,M)}
    (u : ContinuationStrip D lower upper x y)
    (hS : S.map 0 = u.map) (hU : U.map 0 = u.map) (ht : SameTraces S U) (hδ : 0 ≤ δ)
    {L : StripW1p δ P 4 →L[ℝ] StripLp (E := E) 4}
    {L' : StripW1p δ Q 4 →L[ℝ] StripLp (E := E) 4}
    (hL : IsPhysicalState S D L) (hL' : IsPhysicalState U D L') (hFred : L.IsFredholm) :
    L'.IsFredholm ∧ L'.index = L.index := by
  have h := hS.trans hU.symm
  let F := physicalFibreMap R R' h ht
  let G := physicalFibreMap R' R h.symm
    (fun s ↦ ⟨fun a ↦ ((ht s).1 a).symm,fun a ↦ ((ht s).2 a).symm⟩)
  have hGF : ∀ᵐ z ∂ν, ∀ a, G.toFun z (F.toFun z a) = a := frameChange_leftInverse R R' h
  have hFG : ∀ᵐ z ∂ν, ∀ a, F.toFun z (G.toFun z a) = a := frameChange_leftInverse R' R h.symm
  let e := F.sourceEquiv G hGF hFG δ hδ 4
  let t := F.targetEquiv G hGF hFG 4
  refine physicalState_index S U D hω u hS hU F.toFun (frameChange_eq R R' h)
    F.smooth e t ?_ ?_ hL hL' hFred
  · intro b
    exact stripFibreFieldTransport_ae F.toFun F.smooth F.jetBound δ _ _ F.mapsPlanes 4 b
  intro f
  exact F.targetMap_ae 4 f

end JainFirst.Unconditional.ContinuationActualIndexAttachment
