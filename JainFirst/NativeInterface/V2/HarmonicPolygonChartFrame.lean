module

public import JainFirst.NativeInterface.V2.HarmonicPolygonChartStructure
public import JainFirst.Floer.V4.PairExistence.StationaryAdaptedCharts
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart

/-! In an adapted boundary chart, the actual graph polygon principal
coefficient has the literal chart differential and standard edge value. -/

public noncomputable section

open Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 1950000

variable {D W O : Type} [Fintype D] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {n : ℕ} (hn : 2 ≤ n) (d₀ : NormalizedDomain n)

local notation "B" => (Fin (n-2) → ℝ)
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "I𝓌" => 𝓘(ℝ,W)
local notation "Chart" => PartialDiffeomorph Iₛ I𝓌 P W ∞
local notation "Src" => harmonicNormalizedSource hn d₀

variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {L : O → Set (D → UnitSphere)} (pair : O → O → StripData form) (X : Fin (n + 1) → O)
  (J : SmoothAlmostComplexStructure (sphereProductModel D) (D → UnitSphere)) (hJ : form.Compatible J)
  (degree : ∀ a b, HamiltonianChord (pair a b) (L a) (L b) → ZMod 2)

local notation "Geom" => blockFloerGeometry (L := L) pair J hJ degree

theorem harmonicPolygonChartStructure_intertwines (ψ : Chart)
    {p : B} (hp : p ∈ (Src).transportParameters) {w : ℂ} (hw : w ∈ d₀.val.surface)
    {x : P} (hx : x ∈ ψ.source) (v : TangentSpace Iₛ x) :
    let Q := (Geom).polygonData n X ((Src).domain p)
    let z := (Src).discTransport p w
    let Jz := (Q.complexStructure z).toEndomorphism x
    let D := mfderiv Iₛ I𝓌 ψ x
    harmonicPolygonChartStructure hn d₀ pair X J hJ ψ ((p,w),ψ x) (D v) = D (Jz v) := by
  dsimp only
  unfold harmonicPolygonChartStructure
  rw [harmonicBlockTransportedStructure_eq_native hn d₀ pair J hJ degree X hp hw]
  let Z := ((Geom).polygonData n X ((Src).domain p)).complexStructure ((Src).discTransport p w)
  let Z' := Z.toContMDiff (⊤ : ℕ∞)
  have hZ := Z.toContMDiff_chartPushforward (⊤ : ℕ∞) ψ.toOpenPartialHomeomorph
  let D := mfderiv Iₛ I𝓌 ψ x
  change Z.chartPushforward ψ.toOpenPartialHomeomorph (ψ x) (D v) = D (Z.toEndomorphism x v)
  rw [← hZ]
  have h := Z'.mfderiv_comp_toEndomorphism ψ.toOpenPartialHomeomorph hx
    (ψ.mdifferentiableAt (by simp) hx)
    (ψ.symm.mdifferentiableAt (by simp) (ψ.map_source hx))
  have hEval := (DFunLike.congr_fun h v).symm
  change Z'.chartPushforward ψ.toOpenPartialHomeomorph (ψ x) (D v) = D (Z'.toEndomorphism x v) at hEval
  dsimp only [Z'] at hEval
  rwa [SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply] at hEval

theorem harmonicPolygonChartStructure_square (ψ : Chart) (q : (B × ℂ) × W)
    (hq : q.2 ∈ ψ.target) :
    harmonicPolygonChartStructure hn d₀ pair X J hJ ψ q *
      harmonicPolygonChartStructure hn d₀ pair X J hJ ψ q = -1 := by
  let Z := (harmonicBlockTransportedStructure hn d₀ pair J hJ X q.1).toContMDiff (⊤ : ℕ∞)
  have hZ : Z.chartPushforward ψ.toOpenPartialHomeomorph q.2 =
      harmonicPolygonChartStructure hn d₀ pair X J hJ ψ q :=
    congrFun (SmoothAlmostComplexStructure.toContMDiff_chartPushforward _ _ _) _
  rw [← hZ]
  apply ContinuousLinearMap.ext
  intro v
  exact Z.chartPushforward_apply_chartPushforward_apply ψ.toOpenPartialHomeomorph hq
    (ψ.mdifferentiableAt (by simp) (ψ.map_target hq)) (ψ.symm.mdifferentiableAt (by simp) hq) v

end JainFirst.NativeInterface.V2
