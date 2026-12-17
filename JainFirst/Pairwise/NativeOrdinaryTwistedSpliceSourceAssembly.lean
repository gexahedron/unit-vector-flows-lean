module

public import JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSourceProfiles
public import JainFirst.Unconditional.StageGluing.Frames.Main
public import JainFirst.Unconditional.StageGluing.BaseCorrection.Assembly

/-! Exact all-stage action for the original ordinary members. The complete
carrier includes the empty stage. Finiteness is used solely to put one ray
past the starts of the original retained frames. The original chosen
twists and gauges are defined on each frame's entire original ray;
increasing the common threshold restricts them, never reselects them. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

open Floer Floer.V4 NativeInterface.V2
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageRegularity
open Unconditional.StageGluing.Frames Unconditional.StageGluing.Frames.NeckContinuity
open Unconditional.StageGluing.BaseCorrection (AllStageBrokenConfigurations
  finite_allStageBrokenConfigurations exists_ge_of_finite)
open NativeBaseStage (OriginalLocalPacket)
open TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

local instance allStageTwistedSourceFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}

local notation "D" => Dart E
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => D → Plane
local notation "Square" => ChordInterval × ChordInterval

section Restrict

variable {hw : StageWeight G φ P δ} {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  (W : RetainedFrames G φ hw u v)

local notation "T" R:max => W.frames.transport (R : ℝ) (Subtype.property R)

/-- Literal inclusion of any later common ray in a member's original ray. -/
def neckRayInclusion {N : ℝ} (hN : W.frames.start ≤ N) (R : Ici N) : NeckRay W :=
  ⟨R.val, hN.trans R.property⟩

theorem continuous_neckRayInclusion {N : ℝ} (hN : W.frames.start ≤ N) :
    Continuous (neckRayInclusion G φ W hN) :=
  continuous_subtype_val.subtype_mk _

/-- The selected threshold-relative gauge is the restriction of the
already chosen original-ray gauge. -/
def restrictedTwistedSourceGauge (hW : NeckContinuousFrames W)
    {N : ℝ} (hN : W.frames.start ≤ N) (a : Ici N) :
    ContinuousWeightedSourceGaugeFamily (twistedPlanes W ∘ neckRayInclusion G φ W hN) a :=
  restrictGaugeAlong (neckRayInclusion G φ W hN) (continuous_neckRayInclusion G φ W hN) a
    (retainedTwistedSourceGauge G φ W hW (neckRayInclusion G φ W hN a))

/-- The actual weighted Sobolev equivalence, using the same two constant
twists as the original ray at the actual two chart endpoints. -/
def restrictedLiteralSourceGauge (hW : NeckContinuousFrames W)
    {N : ℝ} (hN : W.frames.start ≤ N) (a : Ici N)
    (R : (restrictedTwistedSourceGauge G φ W hW hN a).neighborhood) :
    StripW1p δ (literalPlanes W (neckRayInclusion G φ W hN a)) 4 ≃L[ℝ]
      StripW1p δ (literalPlanes W (neckRayInclusion G φ W hN R.val)) 4 :=
  ((literalSourceTwist W (neckRayInclusion G φ W hN a)).symm.trans
    (((restrictedTwistedSourceGauge G φ W hW hN a).gauge R).sourceEquiv δ hw.1.le 4)).trans
    (literalSourceTwist W (neckRayInclusion G φ W hN R.val))

/-- Ambient reading through the exact restored frames on a restricted ray.
No literal chart coordinates are asserted continuous in this statement. -/
theorem continuous_restrictedTwistedAmbient (hW : NeckContinuousFrames W)
    {N : ℝ} (hN : W.frames.start ≤ N) (x : Fibre) :
    Continuous (fun p : Ici N × Square ↦ restoredTwistedAmbient W
      (neckRayInclusion G φ W hN p.1) p.2 x) :=
  (continuous_restoredTwistedAmbient W hW x).comp
    (((continuous_neckRayInclusion G φ W hN).comp continuous_fst).prodMk continuous_snd)

end Restrict

section AllStages

variable (hw : StageWeight G φ P δ)

local notation "B" => AllStageBrokenConfigurations G φ P

def allStageRetainedFrames (b : B) :=
  retainedFrames G φ hw b.left.val b.right.val

theorem allStageRetainedFrames_neckContinuous (b : B) :
    NeckContinuousFrames (allStageRetainedFrames G φ hw b) :=
  retainedFrames_neckContinuous G φ hw b.left.val b.right.val

local notation "W" b:max => (allStageRetainedFrames G φ hw b)
local notation "neckContinuous" b:max => (allStageRetainedFrames_neckContinuous G φ hw b)
local notation "ray" b:max h:max => neckRayInclusion G φ (W b) h

/-- Only the common start is stored; the twists, ambient readers and
source gauges below are the fixed literal constructions, not witnesses
independently chosen for different base necks or for later rays. -/
structure AllStageTwistedSourceThreshold where
  start : ℝ
  start_mem : ∀ b : B, (W b).frames.start ≤ start

namespace AllStageTwistedSourceThreshold

variable {G φ hw}
  (S : AllStageTwistedSourceThreshold G φ hw)

/-- One real orthogonal product map per member and neck, available before
a base neck or a gauge is supplied. -/
def twist (b : B) (R : Ici S.start) : Fibre ≃ₗᵢ[ℝ] Fibre :=
  let r := (ray b (S.start_mem b)) R
  cornerTwist ((W b).frames.transport r.val r.property)

theorem twist_apply_dart (b : B) (R : Ici S.start) (x : Fibre) (d : D) :
    S.twist b R x d =
      let r := (ray b (S.start_mem b)) R
      (dartCornerRead ((W b).frames.transport r.val r.property) d).symm (x d) :=
  cornerTwist_apply _ x d

/-- The ambient direction through the actual restored chart with the
twist just defined. -/
def ambientReader (b : B) (R : Ici S.start) (q : Square) (x : Fibre) : D → Vec3 :=
  restoredTwistedAmbient (W b) ((ray b (S.start_mem b)) R) q x

theorem continuous_ambientReader (b : B) (x : Fibre) :
    Continuous (fun p : Ici S.start × Square ↦ S.ambientReader b p.1 p.2 x) :=
  continuous_restrictedTwistedAmbient G φ (W b) (neckContinuous b) (S.start_mem b) x

/-- Six bounded coefficient fields continuous in their native norm,
including at the first allowable neck and at arbitrary later bases. -/
def weightedGauge (b : B) (a : Ici S.start) :
    ContinuousWeightedSourceGaugeFamily (twistedPlanes (W b) ∘ ray b (S.start_mem b)) a :=
  restrictedTwistedSourceGauge G φ (W b) (neckContinuous b) (S.start_mem b) a

/-- The exact original weighted norms are preserved by the constant twist.
The non-constant local gauge is a bounded isomorphism, not asserted
isometric in that norm. -/
theorem norm_twist (b : B) (R : Ici S.start)
    (x : StripW1p δ (twistedPlanes (W b) ((ray b (S.start_mem b)) R)) 4) :
    ‖literalSourceTwist (W b) ((ray b (S.start_mem b)) R) x‖ = ‖x‖ :=
  norm_literalSourceTwist (W b) ((ray b (S.start_mem b)) R) x

/-- The required composite `Θ_R g♯_{a,R} Θ_a⁻¹` on the actual original
restored sources, at the retained weight. -/
def sourceIdentification (b : B) (a : Ici S.start)
    (R : (S.weightedGauge b a).neighborhood) :
    StripW1p δ (literalPlanes (W b) ((ray b (S.start_mem b)) a)) 4 ≃L[ℝ]
      StripW1p δ (literalPlanes (W b) ((ray b (S.start_mem b)) R.val)) 4 :=
  restrictedLiteralSourceGauge G φ (W b) (neckContinuous b) (S.start_mem b) a R

/-- A later threshold has the exact same fixed ambient twists and gauges,
read on the smaller ray by the foregoing literal restriction. -/
def later {N : ℝ} (hN : S.start ≤ N) : AllStageTwistedSourceThreshold G φ hw :=
  ⟨N, fun b ↦ (S.start_mem b).trans hN⟩

theorem later_twist {N : ℝ} (hN : S.start ≤ N) (b : B) (R : Ici N) :
    (S.later hN).twist b R = S.twist b ⟨R.val, hN.trans R.property⟩ := rfl

theorem later_gauge_forwardField {N : ℝ} (hN : S.start ≤ N) (b : B)
    (a : Ici N) (R : ((S.later hN).weightedGauge b a).neighborhood) :
    ((S.later hN).weightedGauge b a).forwardField R =
      (S.weightedGauge b ⟨a.val, hN.trans a.property⟩).forwardField
        ⟨⟨R.val.val, hN.trans R.val.property⟩, R.property⟩ := rfl

end AllStageTwistedSourceThreshold

/-- Common threshold from precisely the complete finite carrier. No
Newton correction, right inverse, or selected correction is used. -/
theorem nonempty_allStageTwistedSourceThreshold_of_finite (hFinite : Finite B) :
    Nonempty (AllStageTwistedSourceThreshold G φ hw) := by
  let : Finite B := hFinite
  obtain ⟨N, hN⟩ := exists_ge_of_finite (fun b : B ↦ (W b).frames.start)
  exact ⟨⟨N, hN⟩⟩

/-- The exact graph ordinary-stage action, including the original base
stage, from the existing isolated-carrier and chord finiteness theorems. -/
theorem nonempty_allStageTwistedSourceThreshold {hε : 0 < ε} {hπ : ε < Real.pi} {rate : ℝ}
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL) (hreg : AllStripsRegular G φ P hw) :
    Nonempty (AllStageTwistedSourceThreshold G φ hw) :=
  nonempty_allStageTwistedSourceThreshold_of_finite G φ hw
    (finite_allStageBrokenConfigurations G φ hPacket P hw hreg)

end AllStages

end JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource

/-- info: 'JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.nonempty_allStageTwistedSourceThreshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource.nonempty_allStageTwistedSourceThreshold
