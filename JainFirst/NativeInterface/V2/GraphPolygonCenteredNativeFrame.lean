module

public import JainFirst.NativeInterface.V2.GraphPolygonPhysicalResidual
public import JainFirst.NativeInterface.PolygonValueTubeVertical
import all JainFirst.NativeInterface.V2.GraphPolygonPhysicalResidual
import all JainFirst.NativeInterface.V2.GraphPolygonResidualModel
import all JainFirst.NativeInterface.PolygonValueTube
import all JainFirst.Floer.V4.PolygonCharts.GraphPolygonReferenceTube

/-! Exact weighted fibre readout and ambient structure at a marked reference
polygon. The frame uses the genuine sphere-product inclusion. -/

public noncomputable section

open Function Manifold Matrix Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.NativeInterface.V2

open MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

variable {V E O : Type} [Fintype E] {n : ℕ}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n+1) → Option Floer.V2.Label)
  (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
  {u : ℂ → Dart E → UnitSphere} (A : GraphPolygonReferenceField d₀.val u)
  {L : O → Set (Dart E → UnitSphere)} (P : O → O → StripData (sphereProductForm (Dart E)))
  (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hJ : (sphereProductForm (Dart E)).Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (L a) (L b) → ZMod 2) (X : Fin (n+1) → O)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : Fin (n+1) → ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}
  (T : PolygonValueTube (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
    d₀.val (harmonicPolygonSobolevData d₀.val hn δ) F p)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Raw" => (D → Vec3)
local notation "Iᵣ" => 𝓘(ℝ,Raw)
local notation "S" => harmonicPolygonSobolevData d₀.val hn δ
local notation "Src" => harmonicNormalizedSource hn d₀
local notation "a" => harmonicNormalizedSourceCenter hn d₀
local notation "R" => harmonicAffineEndRadii d₀.val hn
local notation "Tube" => A.tube G φ labels
local notation "Q" => FloerGeometry.polygonData (blockFloerGeometry (L := L) P J hJ degree) n X (Subtype.val d₀)

theorem exists_graphPolygon_center_nativeWeightedFrame
    (hTube : T.tube = (Tube)) (hu : ContMDiffOn 𝓘(ℝ,ℂ) Iₛ ∞ u d₀.val.surface) :
    ∃ R' : ℂ → Raw →L[ℝ] Fibre, ∃ J' : ℂ → Raw →L[ℝ] Raw,
      ContDiffOn ℝ ∞ R' d₀.val.surface ∧ ContDiffOn ℝ ∞ J' d₀.val.surface ∧
      ∀ w ∈ d₀.val.surface,
        (R' w).comp (mfderiv Iₛ Iᵣ (sphereProductInclusion D) (u w)) =
          (S).weight w • (T.frame 0 w).toContinuousLinearMap ∧
        ∀ k : TangentSpace Iₛ (u w),
          J' w (mfderiv Iₛ Iᵣ (sphereProductInclusion D) (u w) k) =
            mfderiv Iₛ Iᵣ (sphereProductInclusion D) (u w) (((Q).complexStructure w).toEndomorphism (u w) k) := by
  let R' (w : ℂ) := (S).weight w • graphPolygonAmbientRead G φ labels (u 0) (A.features w,0)
  let f (w : ℂ) := (((a),(R).clippedSource 0 w),sphereProductInclusion D (u w))
  let J' := harmonicBlockAmbientStructure D hn d₀ P X J hJ ∘ f
  obtain ⟨U,r,hU,hr,hCompact,hGuard⟩ := exists_graphPolygonAmbientCoefficientGuard G φ labels (u 0)
  have hRm : MapsTo (fun w ↦ (A.features w,(0 : Fibre))) d₀.val.surface
      (graphPolygonAmbientCoefficientGuard G φ labels (u 0)) := fun w _ ↦
    hGuard ⟨hCompact (A.features_range_subset (mem_range_self w)),mem_ball_self hr⟩
  have hRC : ContDiffOn ℝ ∞ R' d₀.val.surface :=
    (harmonicPolygonSobolevData_valid d₀.val hn δ).2.2.1.smul
      ((contDiffOn_graphPolygonAmbientRead G φ labels (u 0)).comp
        (A.contDiffOn_features.prodMk contDiffOn_const) hRm)
  have hC : ContDiffOn ℝ ∞ ((R).clippedSource 0) d₀.val.surface :=
    fun w hw ↦ ((R).clippedSource_contDiffAt 0 hw).contDiffWithinAt
  have hf : ContDiffOn ℝ ∞ f d₀.val.surface :=
    (contDiffOn_const.prodMk hC).prodMk
      (((sphereProductInclusion_contMDiff D).comp_contMDiffOn hu).contDiffOn)
  have hPa := harmonicNormalizedSource_center_mem hn d₀
  have hJC : ContDiffOn ℝ ∞ J' d₀.val.surface :=
    (harmonicBlockAmbientStructure_contDiffOn D hn d₀ δ P X J hJ).comp hf
      (fun w hw ↦ ⟨harmonicBlockCoefficientGuard_of_surface hn d₀ δ hPa
        ((R).clippedSource_mapsTo_surface le_rfl hw),sphereProductInclusion_mem_ambientOpen D _⟩)
  refine ⟨R',J',hRC,hJC,?_⟩
  intro w hw
  have hτ : (Src).discTransport (a) w = w := harmonicNormalizedSource_center_id hn d₀ hw
  have hDom : (Src).domain (a) = d₀.val := harmonicNormalizedSource_center hn d₀
  have hi : T.valueAt (0 : PolygonW1p (S) d₀.val F p) w = 0 := by
    rw [T.valueAt_eq hw,map_zero]
    rfl
  have hBall : T.valueAt (0 : PolygonW1p (S) d₀.val F p) w ∈ ball (0 : Fibre) T.radius := by
    rw [hi]
    exact mem_ball_self T.radius_pos
  have hMap : T.map 0 w = u w := by
    rw [PolygonValueTube.map, hTube, hi]
    exact A.tube_zero G φ labels hw
  refine ⟨?_,?_⟩
  · let G₁ := T.vertical w (T.valueAt 0 w) hBall
    have hG₁ := T.vertical_eq w (T.valueAt 0 w) hBall
    have hFrame := T.frame_eq (v := 0) (w := w) hBall
    let e₀ := graphPolygonAmbientRead G φ labels (u 0) (A.features w,0)
    let I (x : D → UnitSphere) := mfderiv Iₛ Iᵣ (sphereProductInclusion D) x
    have hDerivative : fiberDerivative (graphPolygonTransportAmbient G φ labels (u 0)) (A.features w,0) =
        (I (T.map 0 w)).comp G₁.toContinuousLinearMap := by
      rw [show G₁.toContinuousLinearMap = _ from hG₁]
      change _ = (I (T.tube (w,T.valueAt 0 w))).comp _
      rw [hi,hTube]
      exact graphPolygonAmbientVertical_eq_native G φ labels (u 0) (A.parameters w) 0
    apply ContinuousLinearMap.ext
    intro k
    let q := G₁.symm k
    have hi : I (u w) k = fiberDerivative (graphPolygonTransportAmbient G φ labels (u 0)) (A.features w,0) q := by
      rw [hDerivative]
      change I (u w) k = I (T.map 0 w) (G₁ (G₁.symm k))
      rw [G₁.apply_symm_apply,hMap]
    change (S).weight w • e₀ (I (u w) k) = (S).weight w • T.frame 0 w k
    rw [hi, graphPolygonAmbientRead_apply G φ labels (u 0) (hRm hw), hFrame]
    rfl
  · intro k
    let I := mfderiv Iₛ Iᵣ (sphereProductInclusion D) (u w)
    change harmonicBlockAmbientStructure D hn d₀ P X J hJ (((a),(R).clippedSource 0 w),sphereProductInclusion D (u w))
      (I k) = I (((Q).complexStructure w).toEndomorphism (u w) k)
    rw [harmonicBlockAmbientStructure_apply_inclusion,
      harmonicBlockTransportedStructure_clipped_eq hn d₀ P J hJ degree X hPa le_rfl hw,
      harmonicBlockTransportedStructure_eq_native hn d₀ P J hJ degree X hPa hw,hτ,hDom]

end JainFirst.NativeInterface.V2
