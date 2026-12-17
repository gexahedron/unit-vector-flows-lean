module

public import JainFirst.Unconditional.MovingHomotopyLevels.Prescribed
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.CylindricalTailRealization
import JainFirst.Unconditional.CrossBlock.Mass.AreaPositivity
import all JainFirst.StripCompactnessRescaling

/-! Exteriors have the same complete starting brane. Between the two comparisons the autonomous equation has the opposite lower label. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.MovingHomotopyLevels

open ContinuationCentralEquationPassage ContinuationHomotopySmallEnergy

open Floer StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 800000

local notation "R2" => (ℝ × ℝ)

local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, R2)

open Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Unconditional.ContinuationCentralSmallEnergy

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a Uref}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  {forward : Bool}

local notation "RD" => RemainingDart edge
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "Bret" => NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB
local notation "CylFamily" => Family G φ edge hRef upper hUpper hR WB s a Aret forward

set_option quotPrecheck false
local notation "Lfix" => cobordismFixedBoundaryLower (WB).outgoingProfile
  (compactSupport edge (originalMovedLower G hRef upper hUpper a))
local notation "Lend" => (fun b' : Bool ↦ Lret (if b' then chordFinish else chordStart))
local notation "M" => CobordismFixedBoundaryAmbient (RD → UnitSphere)

open Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationMoving

variable
  (Kfirst : Family G φ edge hRef upper hUpper hR (NativeCylindricalAdmissible.bufferedWindow W)
    s a (retainedData hQ W p s b) forward)
  (Ksecond : Family G φ edge hRef upper hUpper hR (NativeCylindricalAdmissible.bufferedWindow W)
    s a (retainedData hQ W p s b) (!forward))
  (bfirst bsecond : HilbertParameters) (c : HilbertParameters × HilbertParameters)

local notation "datum" => (fun t ↦ translatedData Kfirst.family Ksecond.family bfirst bsecond t c)
local notation "track" => lowerTrack G edge hRef upper hUpper WB a forward
local notation "Lrev" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a (!forward)

variable {T : ℕ → ℝ}

omit [Fintype V] [Fact (R < 1 / 8)] in
theorem lower_endpoint (positive : Bool) :
    ∃ r, Lend positive = planarGaugeMotion WB r '' Lfix := by
  let t := if positive then chordFinish else chordStart
  exact ⟨movingBoundaryClock forward t,planarGaugeMotion_lower_image WB (movingBoundaryClock forward t)
    (compactSupport edge (originalMovedLower G hRef upper hUpper a))⟩

theorem autonomous_reading (hT : ∀ n, 0 ≤ T n) {t : ℕ → ℝ} {middle : Bool}
    (h : Region T t middle) :
    AutonomousAt (datum ∘ T) (track ∘ T) t Aret (Lend middle) := by
  intro K hK
  obtain ⟨C,hC⟩ := (hK.image continuous_fst).bddAbove
  obtain ⟨c₀,hc₀⟩ := (hK.image continuous_fst).bddBelow
  have he (n : ℕ) (z : R2) (hz : z.1 + t n ∈ Iic (-(T n)) ∪ Ici (T n+1)) :
      AgreesAt (datum (T n)) (ContinuationData.ofStripData Aret) (z+(t n,0)) z := by
    rw [show z+(t n,0) = (z.1+t n,z.2) by ext <;> simp]
    exact agreesAt_of_exact
      (translatedData_exact_tails Kfirst.family Ksecond.family bfirst bsecond (hT n) c) hz z.1 z.2
  cases middle
  · change Tendsto (fun n ↦ t n + T n) atTop atBot ∨ Tendsto (fun n ↦ t n - T n) atTop atTop at h
    rcases h with hl | hr
    · filter_upwards [hl.eventually (eventually_le_atBot (-C))] with n hn z hz
      have hzC : z.1 ≤ C := hC (mem_image_of_mem Prod.fst hz)
      change t n + T n ≤ -C at hn
      have h' : z.1 + t n ≤ -T n := by linarith
      exact ⟨he n z (.inl h'),translatedTrack_negative_tail G edge hRef upper hUpper WB a forward
        (hT n) h'⟩
    filter_upwards [hr.eventually (eventually_ge_atTop (1-c₀))] with n hn z hz
    have hzc : c₀ ≤ z.1 := hc₀ (mem_image_of_mem Prod.fst hz)
    change 1-c₀ ≤ t n - T n at hn
    have h' : T n + 1 ≤ z.1 + t n := by linarith
    exact ⟨he n z (.inr h'),translatedTrack_positive_tail G edge hRef upper hUpper WB a forward
      (hT n) h'⟩
  · change Tendsto (fun n ↦ t n + T n) atTop atTop ∧ Tendsto (fun n ↦ t n - T n) atTop atBot at h
    filter_upwards [h.1.eventually (eventually_ge_atTop (1-c₀)),
      h.2.eventually (eventually_le_atBot (-C))] with n hn hm z hz
    change 1-c₀ ≤ t n + T n at hn
    change t n - T n ≤ -C at hm
    have hzC : z.1 ≤ C := hC (mem_image_of_mem Prod.fst hz)
    have hzc : c₀ ≤ z.1 := hc₀ (mem_image_of_mem Prod.fst hz)
    have h' : z.1 + t n ∈ Icc (1-T n) (T n) := ⟨by linarith, by linarith⟩
    refine ⟨?_,lowerTrack_middle G edge hRef upper hUpper WB a forward h'⟩
    rw [show z+(t n,0) = (z.1+t n,z.2) by ext <;> simp]
    exact agreesAt_of_exact
      (translatedData_exact_middle Kfirst.family Ksecond.family bfirst bsecond (T n) c) h' z.1 z.2

end JainFirst.Unconditional.MovingHomotopyLevels
