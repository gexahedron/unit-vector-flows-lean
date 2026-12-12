module

public import JainFirst.Unconditional.FixedContinuationChain.CompactOrdinary

/-! Match the actual fixed member with a single occurrence of that same member and arbitrary autonomous endpoint strips. -/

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
local instance compactFixedLevelsFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local notation "O" n:max => Matrix.unitaryGroup (Fin n) ℝ
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "Key" => (I → Target) × (ℝ → Fibre → Fibre)
local notation "Brane" => BraneData (sphereProductModel D) (D → UnitSphere)

open JainFirst.Unconditional.ContinuationActualIndex JainFirst.Unconditional.CrossBlock GraphTrace

open ContinuationData ContinuationEndJets ContinuationNearbyCoordinates
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Unconditional.ContinuationActualIndexAttachment




variable (low high : BraneData (sphereProductModel D) (D → UnitSphere))
  (h₀ : low.Valid (sphereProductForm_isSymplectic D).isNondegenerate)
  (h₁ : high.Valid (sphereProductForm_isSymplectic D).isNondegenerate)
local notation "labels" => stripLabels low.support high.support
local notation "pair" => sides low high
local notation "edges" => sides_support low high
local notation "Cl" => PolygonClass (TopCat.of Target) labels



variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  {D₀ : ContinuationData (sphereProductForm D)} {Pminus Pplus : StripData (sphereProductForm D)}
  {region K : Set (D → UnitSphere)}
  (family : AdmissibleContinuationFamily D₀ Pminus Pplus region K)
  (a : HilbertParameters) (δ : ℝ)
  {L₀ L₁ : Set (D → UnitSphere)} (hl : low.support = L₀) (hh : high.support = L₁)

def FixedLevel (o i : Key) (A : Cl) (k : ℤ) : Prop :=
  ∃ (x : HamiltonianChord Pplus L₀ L₁) (y : HamiltonianChord Pminus L₀ L₁)
    (u : ContinuationStrip (family.data a) (fun _ ↦ L₀) (fun _ ↦ L₁) x.val y.val),
    AtIndex (Z := Z) (family := family) (a := a) low high δ u k ∧
    o = endKey Pminus y.val ∧ i = endKey Pplus x.val ∧
    A = signedSquareClass labels false true u.map (fun t ↦ hl.symm ▸ u.atLower t)
      (fun t ↦ hh.symm ▸ u.atUpper t)

def AutonomousLevel (P : StripData ωD) (o i : Key) (A : Cl) (k : ℤ) : Prop :=
  ∃ (x y : HamiltonianChord P L₀ L₁) (u : Strip P x y),
    AutonomousAt low high δ u k ∧ o = endKey P y.val ∧ i = endKey P x.val ∧
    A = signedSquareClass labels false true u.map (fun t ↦ hl.symm ▸ u.atLower t)
      (fun t ↦ hh.symm ▸ u.atUpper t)

theorem represents_fixed [Nonempty D] {o i : Key} {A : Cl} {k : ℤ}
    (hu : FixedLevel (Z := Z) low high family a δ hl hh o i A k) :
    Represents low high o i A k := by
  obtain ⟨x,y,u,h,rfl,rfl,rfl⟩ := hu
  exact fixed_member low high u _ _ h

theorem represents_autonomous [Nonempty D] (P : StripData ωD) {o i : Key} {A : Cl} {k : ℤ}
    (hu : AutonomousLevel low high δ hl hh P o i A k) : Represents low high o i A k := by
  obtain ⟨x,y,u,h,rfl,rfl,rfl⟩ := hu
  exact autonomous_member low high u hl hh h

theorem compact_fixed_chain [Nonempty D] {N : ℕ} (j : Fin (N+1))
    {o i : Key} {left right : Fin (N+1) → Key}
    {A : Cl} {B : Fin (N+1) → Cl} {k : ℤ} {l : Fin (N+1) → ℤ}
    (ho : left 0 = o) (hi : right (Fin.last N) = i)
    (hm : ∀ t : Fin N, right t.castSucc = left t.succ)
    (hu : FixedLevel (Z := Z) low high family a δ hl hh o i A k)
    (hw : FixedLevel (Z := Z) low high family a δ hl hh (left j) (right j) (B j) (l j))
    (hv : ∀ t, t ≠ j → AutonomousLevel low high δ hl hh (if t < j then Pminus else Pplus)
       (left t) (right t) (B t) (l t)) :
    ∃ Z : (PolygonClass.boundary (X := TopCat.of Target) labels).ker,
      Z.val = A - ∑ t, B t ∧
      (∀ cap : Key → Cl, Z.val =
        (A + cap i - cap o) - ∑ t, (B t + cap (right t) - cap (left t))) ∧
      k - ∑ t, l t = compactMaslov low high h₀ h₁ Z := by
  refine matched_indices_with_caps low high h₀ h₁ ho hi hm
    (represents_fixed low high family a δ hl hh hu) ?_
  intro t
  by_cases h : t = j
  · subst t
    exact represents_fixed low high family a δ hl hh hw
  exact represents_autonomous low high δ hl hh _ (hv t h)

end JainFirst.Unconditional.FixedContinuationChain.Compact
