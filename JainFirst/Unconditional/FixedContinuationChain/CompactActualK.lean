module

public import JainFirst.Unconditional.FixedContinuationChain.CompactSummation
public import JainFirst.Unconditional.FixedContinuationChain.Caps

/-! Use the state derivative of the retained fixed compact member and allow any common choice of end caps. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationChain.Compact

open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
open scoped Matrix.Norms.Elementwise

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


local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "Gauges" => Bool → ℝ → Fibre ≃L[ℝ] Fibre
local notation "Ends" => Bool → Bool → Submodule ℝ Fibre
local notation "Planes" => Bool → ℝ → Submodule ℝ Fibre
local notation "edge" b:max => (ite (b = true) (1 : ℝ) 0)

open Native.Slice.Block (stripConstantPrincipal)
open Pairwise.NativeCylindricalSelectedComparison
open scoped unitInterval
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "Model" n:max => EuclideanSpace ℂ (Fin (n+1))
local instance compactActualKFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct


open Pairwise.TrineAmbient Pairwise.NativeSelectedStageChainFredholm
open Matrix Matrix.UnitaryGroup
variable {n : ℕ}



open Bundle CategoryTheory
open scoped TauCeti.ComplexManifold

local notation "FC" => (D → ℂ)
local notation "Core" => sphereProductComplexTangentCore D
local notation "Det" => squaredDeterminantCore (sphereProductComplexTangentCore D)
local notation "V" => H (n+1)
local notation "RealV" => realSubspace (Fin (n+1))
local notation "CF" => V ≃L[ℂ] V
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "Key" => (I → Target) × (ℝ → Fibre → Fibre)
local notation "Brane" => BraneData (sphereProductModel D) (D → UnitSphere)

open JainFirst.Unconditional.ContinuationActualIndex JainFirst.Unconditional.CrossBlock GraphTrace

open Pairwise.TrineThomChain

variable (low high : BraneData (sphereProductModel D) (D → UnitSphere))
  (h₀ : low.Valid (sphereProductForm_isSymplectic D).isNondegenerate)
  (h₁ : high.Valid (sphereProductForm_isSymplectic D).isNondegenerate)
local notation "labels" => stripLabels low.support high.support
local notation "pair" => sides low high
local notation "edges" => sides_support low high
local notation "Cl" => PolygonClass (TopCat.of Target) labels



theorem matched_indices_with_caps
    {N : ℕ} {o i : Key} {left right : Fin (N+1) → Key}
    {A : Cl} {B : Fin (N+1) → Cl} {k : ℤ} {l : Fin (N+1) → ℤ}
    (ho : left 0 = o) (hi : right (Fin.last N) = i)
    (hm : ∀ t : Fin N, right t.castSucc = left t.succ)
    (hu : Represents low high o i A k)
    (hv : ∀ t, Represents low high (left t) (right t) (B t) (l t)) :
    ∃ Z : (PolygonClass.boundary (X := TopCat.of Target) labels).ker,
      Z.val = A - ∑ t, B t ∧
      (∀ cap : Key → Cl, Z.val =
        (A + cap i - cap o) - ∑ t, (B t + cap (right t) - cap (left t))) ∧
      k - ∑ t, l t = compactMaslov low high h₀ h₁ Z := by
  obtain ⟨Z,hZ,hI⟩ := matched_indices low high h₀ h₁ ho hi hm hu hv
  refine ⟨Z,hZ,?_,hI⟩
  intro cap
  rw [matched_cap_difference cap A B ho hi hm,hZ]

open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Unconditional.ContinuationActualIndexAttachment
open ContinuationNativeClassLocalConstancy ContinuationData

local notation "Λ" => HilbertParameters
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  {D₀ : ContinuationData (sphereProductForm D)} {Pminus Pplus : StripData (sphereProductForm D)}
  {O K : Set (D → UnitSphere)}

variable
  {L₀ L₁ : Set (D → UnitSphere)} {input output : C(ChordInterval,D → UnitSphere)}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K} {δ : ℝ} {a : HilbertParameters}

local notation "Strip" fam:max c:max => ContinuationStrip (AdmissibleContinuationFamily.data fam c)
  (fun _ ↦ L₀) (fun _ ↦ L₁) input output

theorem fixed_member [Nonempty D]
    (u : Strip family a)
    (hu₀ : ∀ t, u.map (t,chordStart) ∈ low.support)
    (hu₁ : ∀ t, u.map (t,chordFinish) ∈ high.support)
    {k : ℤ} (hu : AtIndex (Z := Z) (family := family) (a := a) low high δ u k) :
    Represents low high (endKey Pminus output) (endKey Pplus input)
      (signedSquareClass labels false true u.map hu₀ hu₁) k := by
  obtain ⟨C,x,hC,_,hx,hm,_,_,_,_,hk⟩ := hu
  have hc₀ (s) : C.centre.map (s,chordStart) ∈ low.support :=
    (C.lower_support s).symm ▸ C.centre.atLower s
  have hc₁ (s) : C.centre.map (s,chordFinish) ∈ high.support :=
    (C.upper_support s).symm ▸ C.centre.atUpper s
  rw [hk,← class_readout low high C u x hx hm hc₀ hc₁ hu₀ hu₁]
  exact of_index low high Pminus Pplus input output C.centre.map hc₀ hc₁
    C.centre.atOutput C.centre.atInput hC

end JainFirst.Unconditional.FixedContinuationChain.Compact
