module


public import JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometry
public import JainFirst.Analysis.RegionalReadoutJets
public import JainFirst.Unconditional.ContinuationBreakingFrames.Restored
public import JainFirst.Native.StripAnalysis.StripSourceTranslation
import all JainFirst.Analysis.RegionalReadoutJets
import all JainFirst.Native.StripAnalysis.StripSourceTranslation
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Native.BlockF2ClosedCore

public import JainFirst.Pairwise.NativeContinuationPreglueReadoutRegionalFrame
import all JainFirst.Pairwise.NativeContinuationPreglueReadoutUniformJets

/-! Compact control of physical frame changes, allowing translation of either argument. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip stripClosed_mem_nhds)

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E Amb F X H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  {δ : ℝ} {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}

local instance endImageFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance endImageJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance endImageJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))


variable {P Q : Bool → ℝ → Submodule ℝ E}
  {S : SpatialStripTube I (M := M) δ P}
  {U : SpatialStripTube I (M := M) δ Q}
  {x : StripW1p δ P 4} {y : StripW1p δ Q 4}

/-- The vertical differential in ambient coordinates on a compact set of features. -/
structure FrameImage (E Amb X : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
    [NormedAddCommGroup X] [NormedSpace ℝ X] where
  vertical : X → E →L[ℝ] Amb
  smooth : ContDiff ℝ ∞ vertical
  carrier : Set X
  compact : IsCompact carrier
  injective : ∀ a ∈ carrier, Injective (vertical a)
  bound : ℝ

namespace FrameImage

variable (g : FrameImage E Amb X) (h : FrameImage E Amb F)

def Admits (q : Point → X) : Prop :=
  ContDiffOn ℝ ∞ q Floer.closedStrip ∧ MapsTo q Floer.closedStrip g.carrier ∧
  ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ q Floer.closedStrip z‖ ≤ g.bound

def Represents (incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb)
    (S : SpatialStripTube I (M := M) δ P) (x : StripW1p δ P 4) (q : Point → X) : Prop :=
  g.Admits q ∧ ∀ z ∈ Floer.closedStrip, ∀ a : E,
    g.vertical (q z) a = mfderiv I 𝓘(ℝ, Amb) incl (stripMap (S.map x) z)
      ((S.frame x z).symm a)

def change (q : Point → X) (r : Point → F) (z : Point) : E →L[ℝ] E :=
  (cobordismFixedBoundary_smoothLeftInverse (g.vertical (q z))).comp (h.vertical (r z))

variable {g h} {q : Point → X} {r : Point → F}

theorem Admits.shift (hq : g.Admits q) (b : ℝ) :
    g.Admits (fun z ↦ q (z + (b,0))) := by
  have hc : MapsTo (fun z : Point ↦ z+(b,0)) Floer.closedStrip Floer.closedStrip := by
    intro z hz
    change (z + (b,0)).2 ∈ Icc (0:ℝ) 1
    rwa [Prod.snd_add,add_zero]
  refine ⟨hq.1.comp (contDiff_id.add contDiff_const).contDiffOn hc,
    hq.2.1.comp hc,fun z hz ↦ ?_⟩
  rw [fderivWithin_comp_add_right,JainFirst.Native.StripAnalysis.closedStrip_vadd]
  exact hq.2.2 _ (hc hz)

theorem Represents.change_eq (hq : g.Represents incl S x q) (hr : h.Represents incl U y r)
    {z w : Point} (hz : z ∈ Floer.closedStrip) (hw : w ∈ Floer.closedStrip)
    (he : stripMap (S.map x) z = stripMap (U.map y) w) :
    (cobordismFixedBoundary_smoothLeftInverse (g.vertical (q z))).comp (h.vertical (r w)) =
      (S.frame x z : E ≃L[ℝ] E).toContinuousLinearMap.comp
        (U.frame y w : E ≃L[ℝ] E).symm.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro a
  let v : E := (U.frame y w).symm a
  have heq : h.vertical (r w) a = g.vertical (q z) (S.frame x z v) := by
    rw [hr.2 w hw,hq.2 z hz,ContinuousLinearEquiv.symm_apply_apply,he]
  rw [ContinuousLinearMap.comp_apply,heq]
  exact cobordismFixedBoundary_smoothLeftInverse_left _ (g.injective _ (hq.1.2.1 hz)) _

theorem uniform_change (g : FrameImage E Amb X) (h : FrameImage E Amb F) :
    ∃ B ≥ (0 : ℝ), ∀ q r, g.Admits q → h.Admits r →
      ContDiffOn ℝ ∞ (g.change h q r) Floer.closedStrip ∧
      ∀ z ∈ Floer.closedStrip, ‖g.change h q r z‖ ≤ B ∧
        ‖fderivWithin ℝ (g.change h q r) Floer.closedStrip z‖ ≤ B := by
  let V := {a | Injective (g.vertical a)}
  let Φ (p : X × F) :=
    (cobordismFixedBoundary_smoothLeftInverse (g.vertical p.1)).comp (h.vertical p.2)
  have ho : IsOpen V :=
    (ContinuousLinearMap.isOpen_injective (𝕜 := ℝ) (E := E) (F := Amb)).preimage g.smooth.continuous
  have hs : ContDiffOn ℝ ∞ (fun a ↦ cobordismFixedBoundary_smoothLeftInverse (g.vertical a)) V :=
    contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp g.smooth.contDiffOn (fun _ ha ↦ ha)
  have hfst : MapsTo (Prod.fst : X × F → X) (V ×ˢ (univ : Set F)) V := fun _ hp ↦ hp.1
  have hΦ : ContDiffOn ℝ ∞ Φ (V ×ˢ (univ : Set F)) :=
    (hs.comp contDiff_fst.contDiffOn hfst).clm_comp
      ((h.smooth.comp contDiff_snd).contDiffOn)
  obtain ⟨B,hB,hc⟩ := exists_uniform_compactReader_firstJet Φ (g.compact.prod h.compact)
    (ho.prod isOpen_univ) (fun _ ha ↦ ⟨g.injective _ ha.1,mem_univ _⟩) hΦ (max g.bound h.bound)
  refine ⟨B,hB,fun q r hq hr ↦ hc (fun z ↦ (q z,r z)) (hq.1.prodMk hr.1)
    (fun z hz ↦ ⟨hq.2.1 hz,hr.2.1 hz⟩) ?_⟩
  intro z hz
  have hqd := (hq.1.differentiableOn (by simp) z hz).hasFDerivWithinAt
  have hrd := (hr.1.differentiableOn (by simp) z hz).hasFDerivWithinAt
  rw [(hqd.prodMk hrd).fderivWithin (uniqueDiffOn_closedStrip z hz),ContinuousLinearMap.opNorm_prod]
  exact max_le_max (hq.2.2 z hz) (hr.2.2 z hz)

end FrameImage

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
