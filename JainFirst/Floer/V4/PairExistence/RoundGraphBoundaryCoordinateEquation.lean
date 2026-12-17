module

public import JainFirst.Floer.V4.PairExistence.RoundGraphBoundaryChartCoefficients
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialNonlinearStructure
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# Exact target-chart derivative and Hamiltonian equation in a displaced tube
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace H] [MetricSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)

variable (S : SpatialStripTube I (M := M) δ planes)
  (ψ : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞)

/-- The differential of the genuine target-chart readout has the horizontal
derivative of the tube and the literal inverse frame in its two slots. -/
theorem fderiv_targetChart_tube (z : Point) (hz : z ∈ openStrip)
    (x : E) (hx : x ∈ ball 0 S.radius) (hy : S.tube (z, x) ∈ ψ.source)
    (k : ℝ) (q : Point) (v : E) :
    fderiv ℝ (ψ ∘ S.tube) (z, x) (k • q, v) =
      mfderiv I 𝓘(ℝ, W) ψ (S.tube (z, x))
        (k • (show E from mfderiv 𝓘(ℝ, Point) I (fun w ↦ S.tube (w, x)) z q) +
          (show E from (S.tube_frame z x hx).symm v)) := by
  let y := S.tube (z, x)
  let B : (Point × E) →L[ℝ] E := mfderiv 𝓘(ℝ, Point × E) I S.tube (z, x)
  let L : E →L[ℝ] W := mfderiv I 𝓘(ℝ, W) ψ y
  have hT : MDifferentiableAt 𝓘(ℝ, Point × E) I S.tube (z, x) :=
    (S.tube_smooth.mdifferentiableOn (by simp) _ ⟨Ioo_subset_Icc_self hz, hx⟩).mdifferentiableAt
      (prod_mem_nhds (stripClosed_mem_nhds hz) (isOpen_ball.mem_nhds hx))
  have hψ := ψ.mdifferentiableAt (by simp) hy
  have hbase : HasFDerivAt (fun w ↦ (w, x)) (ContinuousLinearMap.inl ℝ Point E) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const x z)
  have hfib : HasFDerivAt (fun w ↦ (z, w)) (ContinuousLinearMap.inr ℝ Point E) x :=
    (hasFDerivAt_const z x).prodMk (hasFDerivAt_id x)
  have ha : (show E from mfderiv 𝓘(ℝ, Point) I (fun w ↦ S.tube (w, x)) z q) = B (q, 0) := by
    have h := mfderiv_comp z hT hbase.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hbase.fderiv] at h
    exact DFunLike.congr_fun h q
  have hv : (show E from (S.tube_frame z x hx).symm v) = B (0, v) := by
    rw [S.tube_frame_symm]
    have h := mfderiv_comp x hT hfib.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hfib.fderiv] at h
    exact DFunLike.congr_fun h v
  have h := mfderiv_comp (z, x) hψ hT
  rw [mfderiv_eq_fderiv] at h
  refine (DFunLike.congr_fun h (k • q, v)).trans ?_
  change L (B (k • q, v)) = L (k • _ + _)
  rw [ha, hv]
  exact congrArg L (by
    rw [show (k • q, v) = k • (q, (0 : E)) + (0, v) by simp]
    rw [map_add, map_smul])

end JainFirst.NativeInterface.V2.SpatialStripTube

namespace JainFirst.Floer.V4

open Floer NativeInterface NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E W : Type} [Fintype V] [Fintype E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))
  {δ : ℝ}

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "σ" => sphereProductForm D

variable (S : JainFirst.NativeInterface.V2.SpatialStripTube
  (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ (roundGraphSpatialPlanes G φ u T))
variable (hTube : SpatialStripTube.compactTube S = roundGraphSpatialCompactTube G φ u T)

include hTube in
/-- Exact pointwise covariance of the actual displaced residual. A real
source scale multiplies its height right-hand side. -/
theorem roundGraphSpatial_chartEquation
    (A : Floer.StripData (I := Iₛ) (M := P) σ)
    (hHeight : chordVectorField A =
      fun _ ↦ (σ).hamiltonianVectorField (sphereProductHeight (roundGraphHeightAxes G φ X Y)))
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, W) P W ∞)
    (z : Point) (hz : z ∈ openStrip) (x : Fibre) (hx : x ∈ ball 0 S.radius)
    (hy : S.tube (z, x) ∈ ψ.source) (k : ℝ) (a b : Fibre)
    (he : a + roundGraphSpatialPrincipal G φ u A.complexStructure
      (roundGraphSpatialJetAt G φ u T z, x) b =
        k • -roundGraphSpatialZerothResidual G φ u A.complexStructure
          (roundGraphSpatialJetAt G φ u T z, x)) :
    fderiv ℝ (ψ ∘ S.tube) (z, x) (k • ((1, 0) : Point), a) +
        roundSpatialChartPrincipal ψ A (z.2, ψ (S.tube (z, x)))
          (fderiv ℝ (ψ ∘ S.tube) (z, x) (k • ((0, 1) : Point), b)) =
      k • roundSpatialChartPrincipal ψ A (z.2, ψ (S.tube (z, x)))
        (roundSpatialChartHeightField ψ (roundGraphHeightAxes G φ X Y) (ψ (S.tube (z, x)))) := by
  let y := S.tube (z, x)
  let i : Fibre ≃L[ℝ] Fibre := S.tube_frame z x hx
  let J : Fibre →L[ℝ] Fibre := A.complexStructure.tangentEndomorphism (z.2, y)
  let E' : W →L[ℝ] W := roundSpatialChartPrincipal ψ A (z.2, ψ y)
  let L : Fibre →L[ℝ] W := mfderiv Iₛ 𝓘(ℝ, W) ψ y
  let ds : Fibre := mfderiv 𝓘(ℝ, Point) Iₛ (fun w ↦ S.tube (w, x)) z (1, 0)
  let dt : Fibre := mfderiv 𝓘(ℝ, Point) Iₛ (fun w ↦ S.tube (w, x)) z (0, 1)
  let Xh : Fibre := (σ).hamiltonianVectorField
    (sphereProductHeight (roundGraphHeightAxes G φ X Y)) y
  have hdom := roundGraphSpatialCoefficientDomain_mem_of_tube G φ u T S hTube z x hx
  rw [roundGraphSpatialPrincipal_eq_pair G φ u T S hTube A z (Ioo_subset_Icc_self hz) x hx hdom,
    roundGraphSpatialZerothResidual_eq_pair G φ u T S hTube A hHeight z hz x hx hdom] at he
  simp only [SpatialStripTube.pairPrincipalInFrame, SpatialStripTube.pairZerothResidualInFrame,
    dite_eq_left hx, ContinuousLinearMap.comp_apply] at he
  have hX : (show Fibre from chordVectorField A z.2 y) = Xh :=
    congrFun (congrFun hHeight z.2) y
  have he' : a + i (J (i.symm b)) = k • -i (ds + J (dt - Xh)) := by
    have hh := he
    change a + i (J (i.symm b)) =
      k • -i (ds + J (dt - (show Fibre from chordVectorField A z.2 y))) at hh
    rwa [hX] at hh
  have hv : i.symm a + J (i.symm b) = k • -(ds + J (dt - Xh)) := by
    have h := congrArg i.symm he'
    simpa only [map_add, map_smul, map_neg, ContinuousLinearEquiv.symm_apply_apply] using h
  have hnative : k • ds + i.symm a + J (k • dt + i.symm b) = k • J Xh := by
    calc
      _ = (i.symm a + J (i.symm b)) + (k • ds + k • J dt) := by
        rw [map_add, map_smul]
        abel
      _ = _ := by
        rw [hv]
        simp only [map_sub, smul_neg, smul_add, smul_sub]
        abel
  let K := A.complexStructure.freeze z.2
  have htransfer (p : Fibre) : L (J p) = E' (L p) := by
    have h := K.mfderiv_comp_toEndomorphism ψ.toOpenPartialHomeomorph hy
      (ψ.mdifferentiableAt (by simp) hy)
      (ψ.symm.mdifferentiableAt (by simp) (ψ.map_source hy))
    exact (congrArg L (A.complexStructure.freeze_apply z.2 y p)).symm.trans
      (DFunLike.congr_fun h p)
  have hHeightChart : roundSpatialChartHeightField ψ (roundGraphHeightAxes G φ X Y) (ψ y) = L Xh := by
    let R (p : P) : W := mfderiv Iₛ 𝓘(ℝ, W) ψ p
      ((σ).hamiltonianVectorField (sphereProductHeight (roundGraphHeightAxes G φ X Y)) p)
    exact congrArg R (ψ.left_inv (show y ∈ ψ.source from hy))
  rw [S.fderiv_targetChart_tube ψ z hz x hx hy k (1, 0) a,
    S.fderiv_targetChart_tube ψ z hz x hx hy k (0, 1) b]
  change L (k • ds + i.symm a) + E' (L (k • dt + i.symm b)) =
    k • E' (roundSpatialChartHeightField ψ (roundGraphHeightAxes G φ X Y) (ψ y))
  rw [hHeightChart, ← htransfer, ← htransfer, ← map_add, hnative, map_smul]

end JainFirst.Floer.V4
