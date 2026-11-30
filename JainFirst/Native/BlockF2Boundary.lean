module

public import JainFirst.Native.BlockF2Trace
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Native.BlockF2Trace
import all Mathlib.Basic.Real.Basic
import all Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Actual curved boundary constraints in the V2 block completion

Each side trace is a bounded linear map with the exact V2 smooth-section
agreement. The trace of every completed section lies almost everywhere in its
declared curved plane. Finite-dimensional fibres make every individual plane
closed; no regularity or measurability of the plane assignment is assumed.
-/

public noncomputable section

open Filter Function MeasureTheory Module Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

open NativeInterface.V2

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private abbrev Edge := Lp CornerCoordinates 4 (volume : Measure ℝ)

private theorem isClosed_ae_mem_curved (planes : ℝ → Submodule ℝ CornerCoordinates) :
    IsClosed {f : Edge | ∀ᵐ s : ℝ ∂volume, f s ∈ planes s} := by
  apply isSeqClosed_iff_isClosed.mp
  intro f g hf hg
  obtain ⟨ns, -, hnae⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  filter_upwards [hnae, ae_all_iff.mpr hf] with s hs hmem
  exact (planes s).isClosed_of_finiteDimensional.mem_of_tendsto hs
    (Eventually.of_forall fun n ↦ hmem (ns n))

section Side

variable (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ CornerCoordinates) (hδ : 0 ≤ δ)

local notation "W" => StripW1p δ planes 4

include hδ

/-- The actual bounded V2 trace on either one of the two boundary lines. -/
def stripTraceFourGrowingSide (side : Bool) : W →L[ℝ]
    Lp CornerCoordinates 4 (volume : Measure ℝ) :=
  (if side then ContinuousLinearMap.snd ℝ Edge Edge
    else ContinuousLinearMap.fst ℝ Edge Edge).comp (stripTraceFourGrowing δ planes hδ)

/-- Each side trace has the same bound in the actual raw norm. -/
theorem norm_stripTraceFourGrowingSide_le (side : Bool) (v : W) :
    ‖stripTraceFourGrowingSide δ planes hδ side v‖ ≤ 2 * ‖v‖ := by
  cases side
  · exact (norm_fst_le _).trans (norm_stripTraceFourGrowing_le δ planes hδ v)
  · exact (norm_snd_le _).trans (norm_stripTraceFourGrowing_le δ planes hδ v)

/-- Every smooth represented section has its literal boundary value on the chosen side. -/
theorem stripTraceFourGrowingSide_realizes (side : Bool)
    (ξ : ℝ × ℝ → CornerCoordinates) (v : W)
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hreal : (v.val : ℝ × ℝ → CornerCoordinates × CornerCoordinates × CornerCoordinates)
      =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ) :
    stripTraceFourGrowingSide δ planes hδ side v =ᵐ[volume]
      (fun s ↦ ξ (s, if side then 1 else 0)) := by
  cases side
  · exact stripTraceFourGrowing_realizes δ planes hδ false ξ v hξ hreal
  · exact stripTraceFourGrowing_realizes δ planes hδ true ξ v hξ hreal

/-- Exactly the side-trace existence clause of V2 `StripChart.SectionRealized`,
on the literal block completion and with no unproved trace premise. -/
theorem strip_growing_trace_acceptance (side : Bool) :
    ∃ trace : W →L[ℝ] Lp CornerCoordinates 4 (volume : Measure ℝ),
      ∀ (ξ : ℝ × ℝ → CornerCoordinates) (v : W),
        ContDiffOn ℝ ∞ ξ Floer.closedStrip →
        (v.val : ℝ × ℝ → CornerCoordinates × CornerCoordinates × CornerCoordinates)
          =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ →
        (trace v : ℝ → CornerCoordinates) =ᵐ[volume]
          (fun s ↦ ξ (s, if side then 1 else 0)) :=
  ⟨stripTraceFourGrowingSide δ planes hδ side,
    stripTraceFourGrowingSide_realizes δ planes hδ side⟩

/-- The actual completed traces satisfy their possibly curved boundary planes. -/
theorem ae_stripTraceFourGrowingSide_mem (side : Bool) (v : W) :
    ∀ᵐ s : ℝ ∂volume, stripTraceFourGrowingSide δ planes hδ side v s ∈ planes side s := by
  let T := stripTraceFourGrowingSide δ planes hδ side
  let K : Submodule ℝ W :=
    { carrier := {w | ∀ᵐ s : ℝ ∂volume, T w s ∈ planes side s}
      zero_mem' := by
        change ∀ᵐ s : ℝ ∂volume, T 0 s ∈ planes side s
        rw [map_zero]
        filter_upwards [Lp.coeFn_zero CornerCoordinates 4 (volume : Measure ℝ)] with s hs
        rw [hs]
        exact (planes side s).zero_mem
      add_mem' := by
        intro a b ha hb
        filter_upwards [ha, hb, Lp.coeFn_add (T a) (T b)] with s hs ht hsum
        rw [map_add, hsum, Pi.add_apply]
        exact (planes side s).add_mem hs ht
      smul_mem' := by
        intro a b hb
        filter_upwards [hb, Lp.coeFn_smul a (T b)] with s hs hsmul
        rw [map_smul, hsmul, Pi.smul_apply]
        exact (planes side s).smul_mem a hs }
  have hK : IsClosed (K : Set W) := (isClosed_ae_mem_curved (planes side)).preimage T.continuous
  let R := K.map (StripW1p δ planes 4).subtype
  have hι : Topology.IsClosedEmbedding (Subtype.val : W →
      Lp (CornerCoordinates × CornerCoordinates × CornerCoordinates) 4
        (volume.restrict Floer.openStrip)) :=
    .subtypeVal (Submodule.isClosed_topologicalClosure _)
  have hR : IsClosed (R : Set (Lp (CornerCoordinates × CornerCoordinates × CornerCoordinates)
      4 (volume.restrict Floer.openStrip))) := by
    change IsClosed ((Subtype.val : W → _) '' (K : Set W))
    exact hι.isClosedMap _ hK
  have hspan : Submodule.span ℝ (stripCore δ planes 4) ≤ R := by
    apply Submodule.span_le.mpr
    rintro w ⟨ξ, hξ, hsupp, hplanes, hreal⟩
    have hw : w ∈ W := Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨ξ, hξ, hsupp, hplanes, hreal⟩)
    refine ⟨⟨w, hw⟩, ?_, rfl⟩
    have ht := stripTraceFourGrowingSide_realizes δ planes hδ side ξ ⟨w, hw⟩ hξ hreal
    filter_upwards [ht] with s hs
    rw [hs]
    cases side
    · exact (hplanes s).1
    · exact (hplanes s).2
  have hW : W ≤ R := Submodule.topologicalClosure_minimal _ hspan hR
  obtain ⟨w, hw, hwv⟩ := hW v.property
  have hwv' : w = v := Subtype.ext hwv
  subst w
  exact hw

end Side

end JainFirst.Native.Slice.Block
