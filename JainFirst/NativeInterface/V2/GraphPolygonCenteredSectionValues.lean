module

public import JainFirst.NativeInterface.V2.GraphPolygonCenteredResidual
public import JainFirst.NativeInterface.PolygonValueTubeWeightedFrame
import all JainFirst.NativeInterface.V2.GraphPolygonCenteredResidual
import all JainFirst.NativeInterface.PolygonValueTubeWeightedFrame

/-! On the marked central fibre the transported affine equation is the
literal original physical equation in its positive weighted frame. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.V2

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 1800000

variable {V E O Y : Type} [Fintype E] {n : ℕ}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n+1) → Option Floer.V2.Label)
  (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
  {u : ℂ → Dart E → UnitSphere} (A : GraphPolygonReferenceField d₀.val u)
  {form : SmoothTwoForm (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {L : O → Set (Dart E → UnitSphere)} (data : Y → FloerGeometry (form := form) L) (X : Fin (n+1) → O)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : Fin (n + 1) → ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}
  (T : PolygonValueTube (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
    d₀.val (harmonicPolygonSobolevData d₀.val hn δ) F p)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "S" => harmonicPolygonSobolevData d₀.val hn δ
local notation "Src" => harmonicNormalizedSource hn d₀
local notation "a" => harmonicNormalizedSourceCenter hn d₀
local notation "A₀" => PolygonLp (V := Fibre) (S) p
local notation "τ" => MovingAffineEnds.discTransport (Src) (a)
local notation "N" => graphPolygonTransportedTubeMap G φ labels hn d₀ A (a) (fun _ ↦ (0 : Fibre))

/-- Read a completed section already expressed by the actual moving chart
on its marked centre, with the original source and physical perturbation. -/
theorem graphPolygonCenteredSectionValues_ae (value : Y → (A₀))
    (hValue : ∀ y, value y =ᵐ[(S).measure] fun w ↦ (S).weight w • T.frame 0 w
      ((tangentSpaceCastModel Iₛ (T.map 0 w)).symm (tangentSpaceCastModel Iₛ ((N) ((τ) w))
        (cylindricalPolygonResidual (S) d₀.val ((data y).polygonData n X ((Src).domain (a))) (τ) (N) w)))) :
    ∀ y, value y =ᵐ[(S).measure] fun w ↦ T.weightedFrame 0 u w
      (((data y).polygonData n X d₀.val).residualAlong u w ((S).first w)) := by
  intro y
  have hS := harmonicPolygonSobolevData_valid d₀.val hn δ
  have hDom : (Src).domain (a) = d₀.val := harmonicNormalizedSource_center hn d₀
  filter_upwards [hValue y,ae_mem_polygonOpenDisc (S)] with w hY hw
  have hwS := DiscBoundaryExpansion.openDisc_subset_surface d₀.val hw
  have h : (cylindricalPolygonResidual (S) d₀.val ((data y).polygonData n X ((Src).domain (a))) (τ) (N) w : Fibre) =
      ((data y).polygonData n X d₀.val).residualAlong u w ((S).first w) :=
    (graphPolygon_cylindricalResidual_center_zero G φ labels hn d₀ δ A _ hw).trans
      (congrArg (fun d : PolygonDomain n ↦ ((data y).polygonData n X d).residualAlong u w ((S).first w)) hDom)
  rw [hY,T.weightedFrame_apply hS 0 u hwS]
  exact congrArg (fun k : Fibre ↦ (S).weight w • T.frame 0 w k) h

end JainFirst.NativeInterface.V2
