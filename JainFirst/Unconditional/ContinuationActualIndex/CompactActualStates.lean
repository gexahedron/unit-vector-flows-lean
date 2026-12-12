module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactState

/-! The actual fixed-parameter derivative at a represented zero. A witness
chooses a single chart for that zero before any comparison is made. -/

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

variable (low high : BraneData (sphereProductModel D) (D → UnitSphere))
  {L₀ L₁ : Set (D → UnitSphere)} {input output : C(ChordInterval,D → UnitSphere)}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K} {δ : ℝ} {a : HilbertParameters}

local notation "Strip" fam:max c:max => ContinuationStrip (AdmissibleContinuationFamily.data fam c)
  (fun _ ↦ L₀) (fun _ ↦ L₁) input output

def AtIndex (weight : ℝ) (u : Strip family a) (k : ℤ) : Prop :=
  ∃ (C : RetainedNativeChart (Z := Z) family weight (fun _ ↦ L₀) (fun _ ↦ L₁)
    (fun _ ↦ low) (fun _ ↦ high) input output) (x : StripW1p weight C.planes 4),
    HasIndex low high Pminus Pplus input output C.centre.map C.stateLinearization.index ∧
    (x,a) ∈ C.stateDomain ∧ x ∈ C.tube.core ∧ C.tube.map x = u.map ∧
    C.sectionMap (x,a) = 0 ∧
    (fderiv ℝ (fun y ↦ C.sectionMap (y,a)) x).IsFredholm ∧
    Surjective (fderiv ℝ (fun y ↦ C.sectionMap (y,a)) x) ∧
    (fderiv ℝ (fun y ↦ C.sectionMap (y,a)) x).index = k ∧ k = C.stateLinearization.index

theorem state_index (u : Strip family a)
    (h : IndexedAt (Z := Z) family δ (fun _ ↦ L₀) (fun _ ↦ L₁)
      (fun _ ↦ low) (fun _ ↦ high) input output (a,u.map)) :
    ∃ k, AtIndex (Z := Z) (family := family) (a := a) low high δ u k := by
  obtain ⟨_,_,C,hC,x,hD,hx,hm,hz,hf,hi,hs⟩ := h
  exact ⟨_,C,x,hC,hD,hx,hm,hz,hf,hs,rfl,hi⟩

theorem state_index_difference [Nonempty D]
    (hLow : low.Valid (hωD).isNondegenerate) (hHigh : high.Valid (hωD).isNondegenerate)
    {D₁ : ContinuationData ωD} {O' K' : Set Target}
    {other : AdmissibleContinuationFamily D₁ Pminus Pplus O' K'} {b : Λ}
    (u : Strip family a) (v : Strip other b)
    (hu₀ : ∀ t, u.map (t,chordStart) ∈ low.support)
    (hu₁ : ∀ t, u.map (t,chordFinish) ∈ high.support)
    (hv₀ : ∀ t, v.map (t,chordStart) ∈ low.support)
    (hv₁ : ∀ t, v.map (t,chordFinish) ∈ high.support)
    {k l : ℤ}
    (hu : AtIndex (Z := Z) (family := family) (a := a) low high δ u k)
    (hv : AtIndex (Z := Z) (family := other) (a := b) low high δ v l) :
    k - l = compactMaslov low high hLow hHigh
      (closedSignedSquareDifference (X := TopCat.of Target)
        (stripLabels low.support high.support) false true u.map v.map hu₀ hu₁ hv₀ hv₁
        (fun t ↦ (u.atOutput t).trans (v.atOutput t).symm)
        (fun t ↦ (u.atInput t).trans (v.atInput t).symm)) := by
  obtain ⟨C,x,hC,_,hx,hm,_,_,_,_,hk⟩ := hu
  obtain ⟨T,y,hT,_,hy,hn,_,_,_,_,hl⟩ := hv
  have hc₀ (s) : C.centre.map (s,chordStart) ∈ low.support :=
    (C.lower_support s).symm ▸ C.centre.atLower s
  have hc₁ (s) : C.centre.map (s,chordFinish) ∈ high.support :=
    (C.upper_support s).symm ▸ C.centre.atUpper s
  have ht₀ (s) : T.centre.map (s,chordStart) ∈ low.support :=
    (T.lower_support s).symm ▸ T.centre.atLower s
  have ht₁ (s) : T.centre.map (s,chordFinish) ∈ high.support :=
    (T.upper_support s).symm ▸ T.centre.atUpper s
  rw [hk,hl]
  refine (compact_difference low high hLow hHigh Pminus Pplus input output
    hc₀ hc₁ ht₀ ht₁
    (fun t ↦ (C.centre.atOutput t).trans (T.centre.atOutput t).symm)
    (fun t ↦ (C.centre.atInput t).trans (T.centre.atInput t).symm) hC hT).trans ?_
  apply congrArg (compactMaslov low high hLow hHigh)
  apply Subtype.ext
  exact congrArg₂ (· - ·)
    (class_readout low high C u x hx hm hc₀ hc₁ hu₀ hu₁)
    (class_readout low high T v y hy hn ht₀ ht₁ hv₀ hv₁)

end JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
