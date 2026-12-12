module

public import JainFirst.Unconditional.ContinuationActualIndexAttachment.PhysicalStateJet
public import JainFirst.Pairwise.CobordismFixedBoundaryAmbientFrameGauge
import all JainFirst.Native.StripAnalysis.FibrePartition
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Index invariance for the completed state operators

Use the frame map on values and its product rule on the three weak
jet coordinates of each completed source vector.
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

variable (S : SpatialStripTube I (M := M) δ P) (U : SpatialStripTube I (M := M) δ Q)
  (D : ContinuationData form)

private theorem fredholm_index_of_equiv {E E' F F' : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup E'] [NormedAddCommGroup F] [NormedAddCommGroup F']
    [NormedSpace ℝ E] [NormedSpace ℝ E'] [NormedSpace ℝ F] [NormedSpace ℝ F']
    {T : E →L[ℝ] F} {S : E' →L[ℝ] F'} (e : E ≃L[ℝ] E') (e' : F ≃L[ℝ] F')
    (hc : e'.toContinuousLinearMap.comp T = S.comp e.toContinuousLinearMap) (hT : T.IsFredholm) :
    S.IsFredholm ∧ S.index = T.index := by
  have hS := (ContinuousLinearMap.isFredholm_iff_of_comp_eq e e' hc).1 hT
  have he₀ : e.toContinuousLinearMap.index = 0 := by
    simpa only [ContinuousLinearMap.index_def,
      ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap] using e.toLinearEquiv.index_eq_zero
  have he'₀ : e'.toContinuousLinearMap.index = 0 := by
    simpa only [ContinuousLinearMap.index_def,
      ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap] using e'.toLinearEquiv.index_eq_zero
  have hL : (e'.toContinuousLinearMap.comp T).index = e'.toContinuousLinearMap.index + T.index := by
    simpa only [ContinuousLinearMap.index_def] using e'.isFredholm.index_comp hT
  have hR : (S.comp e.toContinuousLinearMap).index = S.index + e.toContinuousLinearMap.index := by
    simpa only [ContinuousLinearMap.index_def] using hS.index_comp e.isFredholm
  have he := congrArg ContinuousLinearMap.index hc
  rw [hL, hR, he₀, he'₀, zero_add, add_zero] at he
  exact ⟨hS, he.symm⟩

theorem physicalState_index (hω : form.IsNondegenerate)
    {lower upper : ChordInterval → Set M} {x y : C(ChordInterval,M)}
    (u : ContinuationStrip D lower upper x y)
    (hS : S.map 0 = u.map) (hU : U.map 0 = u.map)
    (F : Point → E →L[ℝ] E)
    (hF : ∀ w ∈ closedStrip, F w =
      (U.tube_frame w 0 (mem_ball_self U.radius_pos)).toContinuousLinearMap.comp
        (S.tube_frame w 0 (mem_ball_self S.radius_pos)).symm.toContinuousLinearMap)
    (hsm : ContDiffOn ℝ ∞ F closedStrip)
    (e : StripW1p δ P 4 ≃L[ℝ] StripW1p δ Q 4)
    (t : StripLp (E := E) 4 ≃L[ℝ] StripLp (E := E) 4)
    (he : ∀ v, (e v).val =ᵐ[ν] fun z ↦ stripFibreJetField F z (v.val z))
    (ht : ∀ f, t f =ᵐ[ν] fun z ↦ F z (f z))
    {L : StripW1p δ P 4 →L[ℝ] StripLp (E := E) 4}
    {L' : StripW1p δ Q 4 →L[ℝ] StripLp (E := E) 4}
    (hL : IsPhysicalState S D L) (hL' : IsPhysicalState U D L') (hFred : L.IsFredholm) :
    L'.IsFredholm ∧ L'.index = L.index := by
  refine fredholm_index_of_equiv e t ?_ hFred
  apply ContinuousLinearMap.ext
  intro b
  change t (L b) = L' (e b)
  apply Lp.ext
  filter_upwards [he b,ht (L b),hL b,hL' (e b),
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z h₁ h₂ h₃ h₄ hz
  have hz' : z ∈ openStrip := hz
  have hd := ((hsm z (Ioo_subset_Icc_self hz')).contDiffAt
    (stripClosed_mem_nhds hz')).differentiableAt (by simp)
  rw [h₂,h₃,h₄,h₁]
  exact (physicalStateJet_intertwines S U D u hω hS hU F hF hz' hd (b.val z)).symm

end JainFirst.Unconditional.ContinuationActualIndexAttachment
