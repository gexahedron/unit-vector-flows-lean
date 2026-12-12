module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactMaslov
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeRegularSelection
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedCollaredClass
public import JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.Class

/-! A compact selected zero retains the normalised index of its own centre.
The radial chart homotopy relates their actual signed square classes. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge

open Floer Floer.V4 Floer.V4.StripProductTransport NativeInterface.V2 Analysis Native.StripAnalysis
open JainFirst.Pairwise JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => (D → R²)
local notation "Target" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "ωD" => sphereProductForm D
local notation "hωD" => sphereProductForm_isSymplectic D
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "face" d:max => (ite (d = true) chordFinish chordStart)
local notation "Endo" => (Fibre →L[ℝ] Fibre)


open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Unconditional.ContinuationActualIndexAttachment
open ContinuationNativeClassLocalConstancy ContinuationData

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Λ" => HilbertParameters
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  {D₀ : ContinuationData (sphereProductForm D)} {Pminus Pplus : StripData (sphereProductForm D)}
  {O K : Set (D → UnitSphere)}

def IndexedAt (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K) (δ : ℝ)
    (lower upper : ChordInterval → Set Target)
    (low high : ChordInterval → BraneData Iₛ Target)
    (input output : C(ChordInterval,Target)) (q : Λ × C(Square,Target)) : Prop :=
  (low chordStart).Valid (hωD).isNondegenerate ∧
  (high chordStart).Valid (hωD).isNondegenerate ∧
  ∃ C : RetainedNativeChart (Z := Z) family δ lower upper low high input output,
    HasIndex (low chordStart) (high chordStart) Pminus Pplus input output
      C.centre.map C.stateLinearization.index ∧ RetainedNativeRegularAt C q

variable {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K} {δ : ℝ}
  {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lo hi : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {input output : C(ChordInterval,D → UnitSphere)}

theorem IndexedAt.regular {q : Λ × C(Square,Target)}
    (h : IndexedAt (Z := Z) family δ lower upper lo hi input output q) :
    NativeRegularAt (Z := Z) family δ lower upper lo hi input output q := by
  obtain ⟨_,_,C,_,hC⟩ := h
  exact hC.nativeRegularAt

variable (low high : BraneData (sphereProductModel D) (D → UnitSphere))
  {L₀ L₁ : Set (D → UnitSphere)}

theorem class_readout
    (C : RetainedNativeChart (Z := Z) family δ (fun _ ↦ L₀) (fun _ ↦ L₁)
      (fun _ ↦ low) (fun _ ↦ high) input output)
    {c : Λ} (u : ContinuationStrip (family.data c) (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (x : StripW1p δ C.planes 4) (hx : x ∈ C.tube.core) (hm : C.tube.map x = u.map)
    (h₀ : ∀ t, C.centre.map (t,chordStart) ∈ low.support)
    (h₁ : ∀ t, C.centre.map (t,chordFinish) ∈ high.support)
    (h₂ : ∀ t, u.map (t,chordStart) ∈ low.support)
    (h₃ : ∀ t, u.map (t,chordFinish) ∈ high.support) :
    signedSquareClass (Y := Target) (stripLabels low.support high.support)
      false true C.centre.map h₀ h₁ =
    signedSquareClass (Y := Target) (stripLabels low.support high.support)
      false true u.map h₂ h₃ :=
  signedSquareClass_eq_of_regional_native_readout C.tube
    (lo := fun _ ↦ L₀) (hi := fun _ ↦ L₁)
    (fun t ↦ (C.lower_support t).symm.subset) (fun t ↦ (C.upper_support t).symm.subset)
    C.full_ends (retainedNativeChart_fullSides C) (C.tube.core_subset_region hx)
    C.centre_map hm h₀ h₁ h₂ h₃

end JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
