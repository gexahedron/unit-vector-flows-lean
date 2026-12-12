module

public import JainFirst.Unconditional.FixedContinuationChain.CompactJunction
public import JainFirst.Pairwise.NativeSelectedStageChainFredholmGauge

/-! Use one physical end frame for every occurrence of the same chord. The two prescribed unitary rotations extend on each single square without changing its horizontal boundary angle. -/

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
local instance compactAxesFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

variable (m : Measured D n)

def atEnd (d : Bool) (t : I) (x : V) : Fibre :=
  m.T.tangentFromModel (face d,t) (m.g d t (m.e.symm x))

def chart (C : C(I,U (n+1))) : Square → V ≃L[ℝ] Fibre :=
  fromCoordinates m.gauge m.e C

def Agrees (C : C(I,U (n+1))) (ref : Key → I → V → Fibre) : Prop :=
  ∀ d t x, (m.T.tangentFromModel (face d,t) (m.chart C (face d,t) x) : Fibre) =
    ref (m.key d) t x

theorem atEnd_rotation (l : Measured D n) (d j : Bool) (h : m.key d = l.key j) :
    ∃ W : U (n+1), ∀ t x,
      m.atEnd d t ((stripUnitaryRealEquiv W).symm x) = l.atEnd j t x := by
  obtain ⟨W,hW⟩ := rotation m l d j h
  refine ⟨W,?_⟩
  intro t x
  let Z := stripUnitaryRealEquiv W
  obtain ⟨y,rfl⟩ := (m.e.trans Z).surjective x
  have he : Z (m.e y) = l.e (turn m l d j y) := hW y
  unfold atEnd
  change (m.T.tangentFromModel _ (m.g d t (m.e.symm (Z.symm (Z (m.e y))))) : Fibre) =
    l.T.tangentFromModel _ (l.g j t (l.e.symm (Z (m.e y))))
  rw [Z.symm_apply_apply,m.e.symm_apply_apply,he,l.e.symm_apply_apply]
  exact (flow_eq m l d j h t y).symm

theorem simultaneous_axes :
    ∃ ref : Key → I → V → Fibre, ∀ T : Measured D n, ∃ C : C(I,U (n+1)), T.Agrees C ref := by
  have hex (x : Key) : ∃ f : I → V → Fibre, ∀ (T : Measured D n) d,
      T.key d = x → ∃ W : U (n+1), ∀ t z,
        T.atEnd d t ((stripUnitaryRealEquiv W).symm z) = f t z := by
    by_cases h : ∃ T : Measured D n, ∃ d, T.key d = x
    · obtain ⟨T,d,rfl⟩ := h
      exact ⟨T.atEnd d,fun S j hS ↦ atEnd_rotation S T j d hS⟩
    exact ⟨0,fun T d hT ↦ False.elim (h ⟨T,d,hT⟩)⟩
  choose ref href using hex
  refine ⟨ref,?_⟩
  intro T
  choose W hW using fun d ↦ href (T.key d) T d rfl
  obtain ⟨C,hC⟩ := exists_compactAxialGauge W
  refine ⟨C,?_⟩
  intro d t x
  have hd : C (face d) = W d := hC d
  change (T.T.tangentFromModel (face d,t)
    (T.gauge (face d,t) (T.e.symm ((stripUnitaryRealEquiv (C (face d))).symm x))) : Fibre) = _
  rw [hd,T.coherent.2.2.2]
  exact hW d t x

end Measured

end JainFirst.Unconditional.FixedContinuationChain.Compact
