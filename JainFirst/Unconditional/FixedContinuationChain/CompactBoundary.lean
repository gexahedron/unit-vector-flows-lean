module

public import JainFirst.Unconditional.FixedContinuationChain.CompactFraming

/-! Read every horizontal tangent plane in the same determinant reference without changing the boundary angle. -/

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
local instance compactBoundaryFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

open Pairwise.NativeSelectedStageChainMaslovGeometry
local notation "NatFrame" => FC ≃L[ℂ] FC
local notation "Reference" => sphereProductComplexRealReference D
local notation "RefKey" => ((I → D → UnitSphere) × (ℝ → (D → EuclideanSpace ℝ (Fin 2)) →
    (D → EuclideanSpace ℝ (Fin 2))))

namespace Measured.Framing

variable {m : Measured D n}
  {ref : ((I → D → UnitSphere) × (ℝ → (D → EuclideanSpace ℝ (Fin 2)) →
    (D → EuclideanSpace ℝ (Fin 2)))) → I → EuclideanSpace ℂ (Fin (n+1)) → D → EuclideanSpace ℝ (Fin 2)}
  {cost : ((I → D → UnitSphere) × (ℝ → (D → EuclideanSpace ℝ (Fin 2)) →
    (D → EuclideanSpace ℝ (Fin 2)))) → ℝ}
  (X : m.Framing ref cost)
  (a : EuclideanSpace ℂ (Fin (n+1)) ≃L[ℂ] (D → ℂ)) (Q : (D → ℂ) ≃L[ℂ] (D → ℂ))

def boundary (b : Bool) (t : I) : NatFrame :=
  Q.trans (complexFrameConjugate a (X.E b t))

theorem boundary_continuous (b : Bool) :
    Continuous fun t ↦ (X.boundary a Q b t : FC →L[ℂ] FC) := by
  change Continuous fun t ↦ (complexFrameConjugate a (X.E b t) : FC →L[ℂ] FC).comp
    (Q : FC →L[ℂ] FC)
  exact (continuous_complexFrameConjugate a (X.E b) (X.hE b)).clm_comp continuous_const

theorem boundary_angle :
    boundaryAngle (X.boundary a Q) (X.boundary_continuous a Q) = complexBoundaryAngle X.E X.hE := by
  unfold boundary
  rw [boundaryAngle_constReference Q _
    (fun b ↦ continuous_complexFrameConjugate a (X.E b) (X.hE b))]
  rw [boundaryAngle_conjugate a X.E X.hE]
  rfl

theorem boundary_planes
    (hQ : (Reference).map (Q.toLinearMap.restrictScalars ℝ) =
      (RealV).map (a.toLinearMap.restrictScalars ℝ)) (b : Bool) (t : I) :
    (Reference).map ((X.boundary a Q b t).toLinearMap.restrictScalars ℝ) =
      ((RealV).map (a.toLinearMap.restrictScalars ℝ)).map
        ((complexFrameConjugate a (X.E b t)).toLinearMap.restrictScalars ℝ) := by
  rw [boundary,complexFramePlane_trans,hQ]

end Measured.Framing

end JainFirst.Unconditional.FixedContinuationChain.Compact
