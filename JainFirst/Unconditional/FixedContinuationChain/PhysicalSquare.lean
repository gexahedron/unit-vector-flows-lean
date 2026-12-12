module

public import JainFirst.Unconditional.FixedContinuationChain.PieceChain
public import JainFirst.Pairwise.MixedStageCobordismRelativeTracePlanes
public import JainFirst.Unconditional.CrossBlock.Energy.StripIndexFormula

/-! Lift the restored analytic boundary frames into the actual squared
determinant line. The branes at the two labels may differ. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped unitInterval ENNReal ContDiff Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationChain

open JainFirst.Pairwise JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 GraphTrace NativeInterface.V2
open Native.StripAnalysis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Raw" => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Square" => ChordInterval × ChordInterval
local notation "face" d:max => ite (d = true) chordFinish chordStart
local notation "mid" => stripTransportMidpoint
local notation "ωE" => NativeCylindricalEdgeFirst.edgeForm D
local notation "H" n:max => EuclideanSpace ℂ (Fin n)

local instance physicalSquareRank : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance physicalSquareAnalytic : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance physicalSquareSmooth : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le («I» := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
attribute [local instance] complexEuclideanRealInnerProduct
local instance physicalSquareFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {R : ℝ} {hR : 0 < R} {n : ℕ}
local notation "Key" => ℝ × (I → Target)
local notation "V" => H (n+1)
local notation "Brane" => BraneData Model Target

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

local notation "RealV" => realSubspace (Fin (n+1))

open JainFirst.Unconditional.CrossBlock

theorem physical_square
    (j₀ : SmoothEmbedding I₀ Model ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ Model ∞ N₁ Target)
    {L₀ L₁ : Set Target}
    (C : MixedStageCobordismRelativeSections D (stripLabels L₀ L₁))
    (hC₀ : ∀ x (hx : j₀ x ∈ L₀), C.plane false ⟨j₀ x,hx⟩ =
      mixedStageCobordismRelativeEmbeddedTangent D j₀ x)
    (hC₁ : ∀ x (hx : j₁ x ∈ L₁), C.plane true ⟨j₁ x,hx⟩ =
      mixedStageCobordismRelativeEmbeddedTangent D j₁ x)
    (v : C(Square,Target)) (F : CobordismFixedBoundaryAmbientFrame incl v)
    (hv₀ : ∀ t, v (t,chordStart) ∈ range j₀) (hv₁ : ∀ t, v (t,chordFinish) ∈ range j₁)
    (hl : ∀ t, v (t,chordStart) ∈ L₀) (hu : ∀ t, v (t,chordFinish) ∈ L₁)
    (P : Bool → ℝ → Submodule ℝ Fibre)
    (hP : P = cobordismFixedBoundaryTracePlanes j₀ j₁ v F.frame hv₀ hv₁)
    (e : Fibre ≃L[ℝ] V) (a : V ≃L[ℂ] Raw) (r : Fibre ≃L[ℝ] Raw)
    (hr : r = e.trans (mixedStageCobordismRelativeEndpointRealReadout D a))
    (hR : mixedStageCobordismRelativeRoundReadout D F r)
    (hEnd : ∀ d t, mixedStageCobordismRelativeComplexFrame D F r hR (face d,t) =
      mixedStageCobordismRelativeComplexFrame D F r hR (face d,mid))
    (k : ℤ) (cost : Bool → ℝ)
    (B : Bool → I → V ≃L[ℂ] V) (hB : ∀ b, Continuous fun t ↦ (B b t : V →L[ℂ] V))
    (hB' : ∀ b s, (RealV).map ((B b (stripParameter s)).toLinearMap.restrictScalars ℝ) =
      (P b s).map e.toLinearMap)
    (hi : (k : ℝ) * (2 * Real.pi) = complexBoundaryAngle B hB + cost false - cost true) :
    SquareIndex C v (fun d t ↦ v (face d,t))
      (fun d ↦ cost d + endAngle C (fun t ↦ v (face d,t))) k := by
  let Φ := mixedStageCobordismRelativeComplexFrame D F r hR
  have hc := continuous_mixedStageCobordismRelativeComplexFrame D F r hR
  let N (b : Bool) (s : ℝ) := (P b s).map e.toLinearMap
  have hp (b : Bool) (s : ℝ) (hm : v (stripParameter s,face b) ∈ stripLabels L₀ L₁ b) :
      ((N b s).map (a.toLinearMap.restrictScalars ℝ)).map
        ((Φ (stripParameter s,face b)).toLinearMap.restrictScalars ℝ) =
        C.plane b ⟨v (stripParameter s,face b),hm⟩ := by
    have hh := mixedStageCobordismRelativeComplexFrame_map_tracePlane D F r hR j₀ j₁ C hC₀ hC₁
      hl hu hv₀ hv₁ b s
    have ht : (P b s).map r.toLinearMap = (N b s).map (a.toLinearMap.restrictScalars ℝ) := by
      rw [hr]
      change (P b s).map
        ((mixedStageCobordismRelativeEndpointRealReadout D a).toLinearMap.comp e.toLinearMap) = _
      rw [Submodule.map_comp]
      rfl
    rw [← hP,ht] at hh
    exact hh
  exact square_index C v (fun d t ↦ v (face d,t)) cost k (fun _ ↦ rfl) (fun _ ↦ rfl)
    Φ hc (fun t ↦ (hEnd false t).trans (hEnd false 0).symm)
    (fun t ↦ (hEnd true t).trans (hEnd true 0).symm) a B hB N hl hu hB'
    (fun s ↦ hp false s _) (fun s ↦ hp true s _) hi

end JainFirst.Unconditional.FixedContinuationChain
