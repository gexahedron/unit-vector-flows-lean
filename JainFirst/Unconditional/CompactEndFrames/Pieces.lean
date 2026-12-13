module

public import JainFirst.Unconditional.CompactEndFrames.Shift
public import JainFirst.Unconditional.CompactEndResidual.Breaking
public import JainFirst.Unconditional.ContinuationEndJets.ConsumerFit

/-! Identify the two pieces and the translating coordinate using the original orientation. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactEndResidual
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.CompactCompositionError
  JainFirst.Unconditional.CompactCompositionInverse
  JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.ContinuationNearbyCoordinates
  JainFirst.Unconditional.HomotopyEndBreakingPreglue
  JainFirst.Pairwise.NativeRelativeContinuationSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
variable {E : Type} [Fintype E]
local notation "J" => cobordismFixedBoundary_sphereProductInclusion (Dart E)
local notation "Target" => (Dart E → UnitSphere)
local notation "hND" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))

variable {R : RoundTrip E} {δ : ℝ} (m : NondegenerateEnd R.base R.lower R.upper)


open JainFirst.Unconditional.CompactEndFrames

namespace Breaking

local notation "Iₛ" => sphereProductModel (Dart E)
local notation "S₀" => Floer.closedStrip

def chord : Breaking R → R.Outer
  | .neg _ _ _ x _ _ _ => x
  | .pos _ _ _ x _ _ _ => x

def input : Breaking R → R.Outer
  | .neg _ _ i _ _ _ _ => i
  | .pos _ _ _ _ y _ _ => y

def output : Breaking R → R.Outer
  | .neg _ _ _ _ y _ _ => y
  | .pos _ _ o _ _ _ _ => o

def left : Breaking R → C(Square,Target)
  | .neg _ _ _ _ _ _ u => u.map
  | .pos _ _ _ _ _ w _ => w.map

def right : Breaking R → C(Square,Target)
  | .neg _ _ _ _ _ w _ => w.map
  | .pos _ _ _ _ _ _ u => u.map

def translation (e : Breaking R) (L : ℝ) : ℝ :=
  match e with
  | .neg .. => L/2
  | .pos .. => -(L/2)

def chart (e : Breaking R) := CompactCompositionError.coordinates m e.chord

variable (e : Breaking R)

theorem piece_bounds (hb : BaseWeight R δ) :
    ∃ B₁ B₂ : ℝ,
      (∀ z ∈ S₀, ‖fderivWithin ℝ (J ∘ stripMap e.left) S₀ z‖ ≤ B₁) ∧
      (∀ z ∈ S₀, ‖fderivWithin ℝ (J ∘ stripMap e.right) S₀ z‖ ≤ B₂) := by
  obtain ⟨hv,hu⟩ := jets hb
  cases e with
  | neg t ht i x y w u =>
    obtain ⟨Bw,_,hw⟩ := global_firstJet_bound_of_continuationStripFullEndJets (hv w) J (J).contMDiff
    obtain ⟨Bu,_,hu'⟩ := global_firstJet_bound_of_continuationStripFullEndJets (hu u) J (J).contMDiff
    exact ⟨Bu,Bw,hu',hw⟩
  | pos t ht o x y w u =>
    obtain ⟨Bw,_,hw⟩ := global_firstJet_bound_of_continuationStripFullEndJets (hv w) J (J).contMDiff
    obtain ⟨Bu,_,hu'⟩ := global_firstJet_bound_of_continuationStripFullEndJets (hu u) J (J).contMDiff
    exact ⟨Bw,Bu,hw,hu'⟩

theorem pieces :
    ContMDiffOn 𝓘(ℝ,Point) Iₛ ∞ (stripMap e.left) S₀ ∧
    ContMDiffOn 𝓘(ℝ,Point) Iₛ ∞ (stripMap e.right) S₀ ∧
    (∀ t, e.left (chordFinish,t) = e.chord.val t) ∧
    (∀ t, e.right (chordStart,t) = e.chord.val t) ∧
    (∀ s, e.left (s,chordStart) ∈ R.lower) ∧
    (∀ s, e.left (s,chordFinish) ∈ R.upper) ∧
    (∀ s, e.right (s,chordStart) ∈ R.lower) ∧
    (∀ s, e.right (s,chordFinish) ∈ R.upper) := by
  cases e with
  | neg t ht i x y w u =>
    exact ⟨u.smooth,w.smooth,u.atInput,w.atOutput,u.atLower,u.atUpper,w.atLower,w.atUpper⟩
  | pos t ht o x y w u =>
    exact ⟨w.smooth,u.smooth,w.atInput,u.atOutput,w.atLower,w.atUpper,u.atLower,u.atUpper⟩

theorem preglue_geometry :
    ∀ᶠ L in atTop,
      e.preglue m L = compactStripShift (e.translation L) (splice (e.chart m) e.left e.right (L/2)) ∧
      ContMDiffOn 𝓘(ℝ,Point) Iₛ ∞ (stripMap (e.preglue m L)) S₀ ∧
      (∀ t, e.preglue m L (chordStart,t) = e.output.val t ∧
        e.preglue m L (chordFinish,t) = e.input.val t) ∧
      (∀ z ∈ Floer.openStrip, z.1 ∉ Icc (-e.translation L-1) (-e.translation L+1) →
        continuationNativeResidual (R.datum e.length) (e.preglue m L) z = 0) := by
  obtain ⟨ha,hb,he,hf,-⟩ := e.pieces
  have hd : Tendsto (fun L : ℝ ↦ L/2) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
  have hg := hd.eventually (eventually_good (e.chart m) e.left e.right ha hb he hf)
  cases e with
  | neg t ht i x y w u =>
    let C := CompactCompositionError.coordinates m x
    obtain ⟨L₀,_,h⟩ := exists_negativeBreakingPreglueAt_of_tail C w u (|t|+2)
      (by positivity) (tails R t).1
    filter_upwards [eventually_ge_atTop L₀,hg] with L hL hG
    have H := h.at_length L hL
    refine ⟨negative_shift C w u H hG,H.smooth,fun t ↦ ⟨H.atOutput t,H.atInput t⟩,?_⟩
    intro z hz hn
    apply H.off_splice z hz
    change z.1 ∉ Icc (-(L/2)-1) (-(L/2)+1) at hn
    exact lt_of_not_ge fun h' ↦ hn ⟨by have h₁ := (abs_le.mp h').1; change _ ≤ z.1; linarith,by have h₂ := (abs_le.mp h').2; change z.1 ≤ _; linarith⟩
  | pos t ht o x y w u =>
    let C := CompactCompositionError.coordinates m x
    obtain ⟨L₀,_,h⟩ := exists_positiveBreakingPreglueAt_of_tail C w u (|t|+2)
      (by positivity) (tails R t).2
    filter_upwards [eventually_ge_atTop L₀,hg] with L hL hG
    have H := h.at_length L hL
    refine ⟨positive_shift C w u H hG,H.smooth,fun t ↦ ⟨H.atOutput t,H.atInput t⟩,?_⟩
    intro z hz hn
    apply H.off_splice z hz
    change z.1 ∉ Icc (- -(L/2)-1) (- -(L/2)+1) at hn
    exact lt_of_not_ge fun h' ↦ hn ⟨by have h₁ := (abs_le.mp h').1; change _ ≤ z.1; linarith,by have h₂ := (abs_le.mp h').2; change z.1 ≤ _; linarith⟩

end Breaking

end JainFirst.Unconditional.CompactEndResidual
