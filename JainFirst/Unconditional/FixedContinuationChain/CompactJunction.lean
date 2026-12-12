module

public import JainFirst.Unconditional.FixedContinuationChain.CompactMeasure

/-! At a matched chord one of the two faces can be an input and the other an output. Compare the actual transported derivative of the full path, including the two different corners. -/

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
local instance compactJoinFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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


namespace Measured

variable (m l : Measured D n) (d j : Bool)

def turn : Fibre ≃L[ℝ] Fibre :=
  modelComparison m.T l.T (face d,chordStart) (face j,chordStart)

theorem flow_eq (h : m.key d = l.key j) (t : I) (w : Fibre) :
    (l.T.tangentFromModel (face j,t) (l.g j t (turn m l d j w)) : Fibre) =
      (m.T.tangentFromModel (face d,t) (m.g d t w) : Fibre) := by
  have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
  have h₀ := m.flow d t t.property w
  have h₁ := l.flow j t t.property (turn m l d j w)
  have he : m.F d = l.F j := congrArg Prod.snd h
  rw [ht] at h₀ h₁
  rw [h₁,h₀,he,turn,tangentFromModel_modelComparison]

theorem planes_eq (B : Bool → Brane)
    (hm : m.SameTraces B) (hl : l.SameTraces B) (h : m.key d = l.key j)
    (b : Bool) (w : Fibre) :
    turn m l d j w ∈ ends l.g l.Q j b ↔ w ∈ ends m.g m.Q d b := by
  change l.g j (edge b) (turn m l d j w) ∈ l.Q j b ↔ m.g d (edge b) w ∈ m.Q d b
  have ht : edge b = (face b : ChordInterval).val := by cases b <;> rfl
  have he : m.map (face d,face b) = l.map (face j,face b) :=
    congrFun (congrArg Prod.fst h) (face b)
  rw [ht,hl j b,hm d b]
  have hw := flow_eq m l d j h (face b) w
  generalize (l.T.tangentFromModel (face j,face b) (l.g j (face b : ChordInterval)
    (turn m l d j w)) : Fibre) = y at hw ⊢
  generalize (m.T.tangentFromModel (face d,face b) (m.g d (face b : ChordInterval)
    w) : Fibre) = x at hw ⊢
  change (B b).TangentAt (l.map (face j,face b)) y ↔ (B b).TangentAt (m.map (face d,face b)) x
  rw [hw,he]

theorem rotation (h : m.key d = l.key j) :
    ∃ W : U (n+1), ∀ x, toLinearIsometryEquiv W (m.e x) = l.e (turn m l d j x) :=
  exists_unitary_modelComparison m.T l.T m.e l.e m.hermitian.1 l.hermitian.1
    m.hermitian.2 l.hermitian.2
    (show m.map (face d,chordStart) = l.map (face j,chordStart) from
      congrFun (congrArg Prod.fst h) chordStart)

theorem matching_rotation (B : Bool → Brane)
    (hm : m.SameTraces B) (hl : l.SameTraces B) (h : m.key d = l.key j) :
    ∃ W : U (n+1), ∀ b, (m.plane d b).map
      ((stripUnitaryComplexFrame W).toLinearMap.restrictScalars ℝ) = l.plane j b := by
  obtain ⟨W,hW⟩ := rotation m l d j h
  refine ⟨W,?_⟩
  intro b
  ext x
  have hmem := planes_eq m l d j B hm hl h b
  constructor
  · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
    exact ⟨turn m l d j w,(hmem w).2 hw,(hW w).symm⟩
  rintro ⟨y,hy,rfl⟩
  obtain ⟨w,rfl⟩ := (turn m l d j).surjective y
  exact ⟨m.e w,⟨w,(hmem w).1 hy,rfl⟩,hW w⟩

end Measured

end JainFirst.Unconditional.FixedContinuationChain.Compact
