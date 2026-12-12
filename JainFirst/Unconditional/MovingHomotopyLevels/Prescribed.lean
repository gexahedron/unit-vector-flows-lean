module

public import JainFirst.Unconditional.MovingHomotopyLevels.Native
public import JainFirst.Unconditional.MovingHomotopyLevels.Region
public import JainFirst.Pairwise.NativeRelativeContinuationCompact
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.CylindricalTailRealization
import JainFirst.Unconditional.CrossBlock.Mass.AreaPositivity
import all JainFirst.StripCompactnessRescaling

/-! The finite centre uses the actual round trip. On the two prescribed long-neck windows
the affine parameters retain their exact finite-neck factors and tend separately to zero. -/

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

theorem finite_reading {t : ℝ} (h : Tendsto T atTop (𝓝 t)) :
    Reading WB Lfix (datum ∘ T) (track ∘ T) (fun _ ↦ 0) (datum t)
      (fun r ↦ track t (stripParameter r)) := by
  refine ⟨translatedMovingSmoothFamily Kfirst.family Ksecond.family bfirst bsecond c,
    translatedClockExtended forward 0,T,t,translatedClockExtended_smooth _ _,
    fun r _ hz ↦ translatedClockExtended_upper _ _ r hz,h,?_,?_,?_⟩
  · intro A _
    refine Eventually.of_forall fun n z _ ↦ ?_
    constructor
    · rw [translatedMovingSmoothFamily_data,Prod.mk_zero_zero,add_zero]
      exact ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩
    exact fun hz ↦ translatedTrack_gauge_image G edge hRef upper hUpper WB a forward (T n) 0 hz
  · exact (translatedMovingSmoothFamily_data _ _ _ _ _ _).symm
  intro z hz
  simpa only [add_zero] using translatedTrack_gauge_image G edge hRef upper hUpper WB a forward t 0 hz

theorem first_reading (h : Tendsto T atTop atTop) :
    Reading WB Lfix (datum ∘ T) (track ∘ T) (transition T false) (Kfirst.family.data bfirst)
      (fun r ↦ Lret (stripParameter r)) := by
  refine ⟨affineSmoothFamily Kfirst.family bfirst c.1,affineClockExtended forward,
    relativeScale ∘ T,0,affineClockExtended_smooth _,
    fun r _ hz ↦ affineClockExtended_upper _ r hz,tendsto_relativeScale_zero.comp h,?_,?_,?_⟩
  · intro A hA
    obtain ⟨C,hC⟩ := (hA.image continuous_fst).bddAbove
    filter_upwards [h.eventually (eventually_ge_atTop (1:ℝ)),
      h.eventually (eventually_ge_atTop C)] with n hn hm z hz
    have hzC : z.1 ≤ C := hC (mem_image_of_mem Prod.fst hz)
    constructor
    · rw [affineSmoothFamily_data]
      exact translatedData_left_source_reading Kfirst.family Ksecond.family bfirst bsecond c hn z
        (by linarith)
    intro h0
    change track (T n) (stripParameter (z.1 + -T n)) = _
    rw [lowerTrack_left G edge hRef upper hUpper WB a forward (s := z.1 + -T n) (T := T n) (by linarith),show z.1 + -T n + T n = z.1 by ring]
    exact affineTrack_gauge_image G edge hRef upper hUpper WB a forward _ h0
  · rw [affineSmoothFamily_data]
    simp [affineMember,affineParameter]
  exact fun _ hz ↦ affineTrack_gauge_image G edge hRef upper hUpper WB a forward _ hz

theorem second_reading (h : Tendsto T atTop atTop) :
    Reading WB Lfix (datum ∘ T) (track ∘ T) (transition T true) (Ksecond.family.data bsecond)
      (fun r ↦ Lrev (stripParameter r)) := by
  refine ⟨affineSmoothFamily Ksecond.family bsecond c.2,affineClockExtended (!forward),
    relativeScale ∘ T,0,affineClockExtended_smooth _,
    fun r _ hz ↦ affineClockExtended_upper _ r hz,tendsto_relativeScale_zero.comp h,?_,?_,?_⟩
  · intro A hA
    obtain ⟨C,hC⟩ := (hA.image continuous_fst).bddBelow
    filter_upwards [h.eventually (eventually_ge_atTop (1:ℝ)),
      h.eventually (eventually_ge_atTop (-C))] with n hn hm z hz
    have hzC : C ≤ z.1 := hC (mem_image_of_mem Prod.fst hz)
    constructor
    · rw [affineSmoothFamily_data]
      exact translatedData_right_source_reading Kfirst.family Ksecond.family bfirst bsecond c hn z
        (by linarith)
    intro h0
    change track (T n) (stripParameter (z.1 + T n)) = _
    rw [lowerTrack_right G edge hRef upper hUpper WB a forward (s := z.1 + T n) (T := T n) (by linarith),add_sub_cancel_right]
    exact affineTrack_gauge_image G edge hRef upper hUpper WB a (!forward) _ h0
  · rw [affineSmoothFamily_data]
    simp [affineMember,affineParameter]
  exact fun _ hz ↦ affineTrack_gauge_image G edge hRef upper hUpper WB a (!forward) _ hz

end JainFirst.Unconditional.MovingHomotopyLevels
