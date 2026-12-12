module

public import JainFirst.Unconditional.FixedContinuationChain.CompactRestoreAngle
public import JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometryBoundary

/-! Make one choice of endpoint costs on all the strips with these two branes. The squared determinant frames agree through each internal chord. -/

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
local instance compactFramingFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

namespace Measured

structure Framing (m : Measured D n) (ref : Key → I → V → Fibre) (cost : Key → ℝ) where
  C : C(I,U (n+1))
  agrees : m.Agrees C ref
  E : Bool → I → CF
  hE : ∀ b, Continuous fun t ↦ (E b t : V →L[ℂ] V)
  reads : Reads m.map (m.corrected C) m.P E
  angle : (m.index : ℝ) * (2 * Real.pi) = complexBoundaryAngle E hE +
    cost (m.key false) - cost (m.key true)

theorem simultaneous_framing (B : Bool → Brane) :
    ∃ (ref : Key → I → V → Fibre) (cost : Key → ℝ), ∀ m : Measured D n,
      m.SameTraces B → Nonempty (m.Framing ref cost) := by
  obtain ⟨ref,hf⟩ := simultaneous_axes (D := D) (n := n)
  obtain ⟨q,hq⟩ := common_angles (n := n) B
  obtain ⟨r,hr⟩ := common_sweep B ref
  refine ⟨ref,fun x ↦ modal (q x) + r x,?_⟩
  intro m hm
  obtain ⟨C,hC⟩ := hf m
  obtain ⟨E,hE,α,hR,hS,hI⟩ := m.restore_angle C (fun d ↦ q (m.key d)) (fun d ↦ hq m d hm)
  rw [hr m C false hm hC _ (hS false),hr m C true hm hC _ (hS true)] at hI
  exact ⟨⟨C,hC,E,hE,hR,hI⟩⟩

namespace Framing

theorem determinant_eq {m l : Measured D n} {ref : Key → I → V → Fibre} {cost : Key → ℝ}
    (X : m.Framing ref cost) (Y : l.Framing ref cost) (a : V ≃L[ℂ] FC)
    {d j : Bool} (he : m.key d = l.key j) (t : I) :
    squaredDeterminantFrame Core m.map (physical m.T a X.reads) (continuous_physical m.T a X.reads)
      (face d,t) = squaredDeterminantFrame Core l.map (physical l.T a Y.reads)
        (continuous_physical l.T a Y.reads) (face j,t) := by
  have hp : m.map (face d,t) = l.map (face j,t) := congrFun (congrArg Prod.fst he) _
  have h : physical m.T a X.reads (face d,t) = physical l.T a Y.reads (face j,t) := by
    apply ContinuousLinearEquiv.ext
    funext x
    rw [physical_apply,physical_apply,X.agrees.corrected_eq Y.agrees he,hp]
  apply TotalSpace.ext
  · exact hp
  · apply heq_of_eq
    change LinearMap.det ((physical m.T a X.reads (face d,t)).toLinearEquiv : FC →ₗ[ℂ] FC) ^ 2 =
      LinearMap.det ((physical l.T a Y.reads (face j,t)).toLinearEquiv : FC →ₗ[ℂ] FC) ^ 2
    rw [h]

end Framing
end Measured

end JainFirst.Unconditional.FixedContinuationChain.Compact
