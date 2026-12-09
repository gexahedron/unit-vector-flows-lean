module

public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscSectionTrine
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceControlledActualTransport

/-! Choose the controlled original ordinary and local-S lifts exactly once
before choosing sections. Preserve the fixed compact fields together with
their native transport family and the same selected face data. -/

public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient NativeInterface.V2 NativeDiscFacePreglue
open JainFirst.Analysis
open JainFirst.Unconditional.DiscNonlinear.TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Point" => (ℝ × ℝ)
local notation "K" => (Icc (0 : ℝ) 1 ×ˢ (closedDisc : Set ℂ))

section LocalTrine

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {x : HamiltonianChord (F.data aL) globalTrine globalEquators} {side : Bool}

variable (b : RetainedOriginalTrineFaceFibre F aL x side)

/-- One literal fixed local-S time/disc field before every original
attaching node and gluing scale. -/
structure RetainedTrineDiscActualTransport where
  fixedLift : Fin 3 → ℝ × ℂ → M₃
  fixedLift_smooth : ∀ i, ContDiffOn ℝ ∞ (fixedLift i) K
  transport : ∀ (node ε : ℝ) (hε : 0 < ε),
    StripProductTransport (trineSpatialIndexedMap (TrineFace.preglue b node hε))
  matrix_identity_off_cutoff : ∀ (node ε : ℝ) (hε : 0 < ε) (i : Fin 3) (p : Point),
    p ∈ Floer.closedStrip → 1/4 ≤ |p.1-node| →
      ((transport node ε hε).coords i).matrix (stripParameter p.1, chordParameter p.2) = 1
  matrix_readback : ∀ (node ε : ℝ) (hε : 0 < ε) (i : Fin 3),
    EqOn (fun p : Point ↦ ((transport node ε hε).coords i).matrix
        (stripParameter p.1, chordParameter p.2))
      (fun p : Point ↦ fixedLift i (p.2, discCoordinate side node ε p)) Floer.closedStrip

/-- The actual accepted trine endpoints and literal original fibre supply
the fixed marked field. No new geometry is chosen at different scales. -/
theorem exists_retained_trineDiscActualTransport (hεL : 0 < εL) (hπ : εL < Real.pi) :
    Nonempty (RetainedTrineDiscActualTransport b) := by
  obtain ⟨P, hPs, hT⟩ :=
    _root_.JainFirst.Unconditional.DiscNonlinear.TrineFace.exists_native_trine_face_transport_field hεL hπ
    (show TrineFace.Fibre F aL x side (trineNativeBoundaryMaslov side) from b)
  have hT' (node ε : ℝ) (hε : 0 < ε) := hT node hε
  choose T hTail hRead using hT'
  exact ⟨⟨P, hPs, T, hTail, hRead⟩⟩

end LocalTrine

/-- info: 'JainFirst.Unconditional.DiscNonlinear.exists_retained_trineDiscActualTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_retained_trineDiscActualTransport

end JainFirst.Unconditional.DiscNonlinear
