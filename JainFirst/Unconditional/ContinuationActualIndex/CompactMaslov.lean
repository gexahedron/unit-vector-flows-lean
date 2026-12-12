module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactAttached
public import JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.Class

/-! The actual brane labels and squared determinant character for compact comparisons, with a fixed pair of Hamiltonian end paths. -/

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


local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "Gauges" => Bool → ℝ → Fibre ≃L[ℝ] Fibre
local notation "Ends" => Bool → Bool → Submodule ℝ Fibre
local notation "Planes" => Bool → ℝ → Submodule ℝ Fibre
local notation "edge" b:max => (ite (b = true) (1 : ℝ) 0)

variable {u v : C(ChordInterval × ChordInterval,D → UnitSphere)}
  (T : StripProductTransport u) (S : StripProductTransport v)

open Native.Slice.Block (stripConstantPrincipal)
open Pairwise.NativeCylindricalSelectedComparison
open scoped unitInterval
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "Model" n:max => EuclideanSpace ℂ (Fin (n+1))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct


open Bundle Pairwise.TrineAmbient
open scoped TauCeti.ComplexManifold
local notation "FC" => (D → ℂ)
local notation "Core" => sphereProductComplexTangentCore D
variable {n : ℕ}


variable (low high : BraneData (sphereProductModel D) (D → UnitSphere))

def sides (j : Bool) : BraneData Iₛ Target := if j then high else low

theorem sides_support (j : Bool) :
    (sides low high j).support = stripLabels low.support high.support j := by cases j <;> rfl

theorem sides_valid (h₀ : low.Valid (hωD).isNondegenerate)
    (h₁ : high.Valid (hωD).isNondegenerate) (j : Bool) :
    (sides low high j).Valid (hωD).isNondegenerate := by
  cases j
  · exact h₀
  exact h₁

local notation "Det" => squaredDeterminantCore (sphereProductComplexTangentCore D)
local notation "labels" => stripLabels low.support high.support
local notation "pair" => sides low high
local notation "edges" => sides_support low high

def flowFields (Pminus Pplus : StripData ωD) (input output : C(ChordInterval,Target))
    (d : Bool) (t : ℝ) (w : Fibre) : Fibre :=
  if d then mfderiv Iₛ Iₛ (chordFlow Pplus 0 t) (input chordStart) w
  else mfderiv Iₛ Iₛ (chordFlow Pminus 0 t) (output chordStart) w

variable (h₀ : low.Valid (sphereProductForm_isSymplectic D).isNondegenerate)
  (h₁ : high.Valid (sphereProductForm_isSymplectic D).isNondegenerate)

def fixedSection (i : Bool) (p : Target) : (Det).Fiber p :=
  (exists_sphereProductBraneDeterminantSquareSection (pair i)
    (sides_valid low high h₀ h₁ i)).choose p

theorem fixedSection_continuous (i : Bool) :
    Continuous (fun p ↦ (⟨p,fixedSection low high h₀ h₁ i p⟩ : (Det).TotalSpace)) :=
  (exists_sphereProductBraneDeterminantSquareSection (pair i)
    (sides_valid low high h₀ h₁ i)).choose_spec.1

theorem fixedSection_ray (i : Bool) (x : labels i) :
    fixedSection low high h₀ h₁ i x.val ∈
      determinantSquareRay (sphereProductComplexRealReference_isComplexRealForm D)
        (plane_real labels pair (sides_valid low high h₀ h₁) edges i x) :=
  (exists_sphereProductBraneDeterminantSquareSection (pair i)
    (sides_valid low high h₀ h₁ i)).choose_spec.2 ⟨x.val,(edges i).symm ▸ x.property⟩

abbrev compactMaslov : (PolygonClass.boundary (X := TopCat.of Target) labels).ker →+ ℤ :=
  closedLabelledThomWinding (X := TopCat.of Target) labels Det
    (fixedSection low high h₀ h₁) (fixedSection_continuous low high h₀ h₁)
    (fun i x ↦ ne_zero_of_mem_determinantSquareRay (fixedSection_ray low high h₀ h₁ i x))

def HasIndex (Pminus Pplus : StripData ωD) (input output : C(ChordInterval,Target))
    (u : C(Square,Target)) (k : ℤ) : Prop :=
  Attached labels pair edges false true (flowFields Pminus Pplus input output) u k

theorem compact_difference [Nonempty D]
    (Pminus Pplus : StripData ωD) (input output : C(ChordInterval,Target))
    (hu₀ : ∀ t, u (t,chordStart) ∈ low.support) (hu₁ : ∀ t, u (t,chordFinish) ∈ high.support)
    (hv₀ : ∀ t, v (t,chordStart) ∈ low.support) (hv₁ : ∀ t, v (t,chordFinish) ∈ high.support)
    (hl : ∀ t, u (chordStart,t) = v (chordStart,t))
    (hr : ∀ t, u (chordFinish,t) = v (chordFinish,t))
    {k l : ℤ} (hu : HasIndex low high Pminus Pplus input output u k)
    (hv : HasIndex low high Pminus Pplus input output v l) :
    k - l = compactMaslov low high h₀ h₁
      (closedSignedSquareDifference (X := TopCat.of Target) labels false true u v hu₀ hu₁ hv₀ hv₁ hl hr) := by
  have he (d : Bool) : ∀ t, u (face d,t) = v (face d,t) := by
    cases d
    · exact hl
    exact hr
  exact attached_difference labels pair (sides_valid low high h₀ h₁) edges
    (fixedSection low high h₀ h₁) (fixedSection_continuous low high h₀ h₁)
    (fixedSection_ray low high h₀ h₁) false true hu₀ hu₁ hv₀ hv₁ he
    (flowFields Pminus Pplus input output) hu hv


end JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
