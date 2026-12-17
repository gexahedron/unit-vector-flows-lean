module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialHeightField
public import JainFirst.Floer.V4.PairExistence.RoundGraphStripSpatialFormula
public import JainFirst.Floer.V4.PairExistence.HeightGraphStripMap
public import JainFirst.Floer.V4.PairExistence.StripProductTransport
public import JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
public import JainFirst.Floer.V4.PairExistence.StationaryAdaptedCharts
public import JainFirst.Native.StripAnalysis.TailC1Composition
import all JainFirst.Floer.V4.PairExistence.RoundGraphStripSpatialFormula
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-!
# Exact transition from the physical rotation frame to a native end chart

Radial normalization supplies a smooth ambient chart extension at the
actual centre. Its genuine displacement derivative is exactly the rotation
frame transported by the chart derivative.
-/

public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000
set_option maxRecDepth 1800
set_option autoImplicit false

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Raw" => (D → Fin 3 → ℝ)
local notation "Rot" => (D → Matrix (Fin 3) (Fin 3) ℝ)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "v" => heightGraphStripStraightenedMap G X Y φ u

private def readAmbient : Raw →L[ℝ] Ambient :=
  ContinuousLinearMap.pi fun d ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ Fin 3 → ℝ) d)

private def directionCLM (R : Rot) : Fibre →L[ℝ] Raw :=
  ContinuousLinearMap.pi fun d ↦ ((R d).mulVecLin.toContinuousLinearMap).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D ↦ Fin 3 → ℝ) d).comp
      (fixedRawDirection G φ u))

private theorem directionCLM_apply (R : Rot) (a : Fibre) :
    directionCLM G φ u R a = roundGraphSpatialDirection G φ u R a := rfl

local notation "Param" => (Raw × Rot)

private def ambientChartFamily (p : Param × Fibre) : Ambient :=
  readAmbient (p.1.1 + roundGraphSpatialDirection G φ u p.1.2 p.2)

private theorem contDiff_ambientChartFamily :
    ContDiff ℝ ∞ (ambientChartFamily G φ u) :=
  (readAmbient (E := E)).contDiff.comp
    ((contDiff_fst.comp contDiff_fst).add
      ((contDiff_roundGraphSpatialDirection G φ u).comp
        ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)))

/-- The physically realized ambient coordinates on the compact square. -/
@[expose] def roundGraphRotationChartParameter
    (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u)) (q : Square) : Param :=
  ((fun d ↦ ofLp (v q d : Vec3)), T.matrixMap q)

variable (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

private theorem ambientChartFamily_zero (q : Square) :
    ambientChartFamily G φ u (roundGraphRotationChartParameter G φ u T q, 0) =
      sphereProductInclusion D (v q) := by
  let R := T.matrixMap q
  have h0 : roundGraphSpatialDirection G φ u R 0 = 0 := by rw [← directionCLM_apply, map_zero]
  change readAmbient ((fun d ↦ ofLp (v q d : Vec3)) + roundGraphSpatialDirection G φ u R 0) = _
  rw [h0, add_zero]
  funext d
  exact toLp_ofLp _ (v q d : Vec3)

include G φ u in
private def rotationChartFamily
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) P Fibre ∞) (p : Param × Fibre) : Fibre := by
  exact ψ.toPartialEquiv (sphereProductNormalize D (ambientChartFamily G φ u p))

private theorem contDiffAt_rotationChartFamily
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) P Fibre ∞) (q : Square) (hq : v q ∈ ψ.source) :
    ContDiffAt ℝ ∞ (rotationChartFamily G φ u ψ)
      (roundGraphRotationChartParameter G φ u T q, 0) := by
  let p := (roundGraphRotationChartParameter G φ u T q, (0 : Fibre))
  let y := ambientChartFamily G φ u p
  have hy : y = sphereProductInclusion D (v q) := ambientChartFamily_zero G φ u T q
  have hMem : y ∈ sphereProductAmbientOpen D := hy.symm ▸ sphereProductInclusion_mem_ambientOpen D (v q)
  have hN := ((contMDiffOn_sphereProductNormalize D) y hMem).contMDiffAt
    ((sphereProductAmbientOpen D).isOpen.mem_nhds hMem)
  have hNq : sphereProductNormalize D y = v q := hy.symm ▸ sphereProductNormalize_inclusion D (v q)
  have hψ := (ψ.contMDiffOn _ (hNq.symm ▸ hq)).contMDiffAt (ψ.open_source.mem_nhds (hNq.symm ▸ hq))
  exact (hψ.comp p (hN.comp p (contDiff_ambientChartFamily G φ u).contDiffAt.contMDiffAt)).contDiffAt

include G φ u in
/-- The same finite physical feature realizes the transition fibre matrix. -/
def roundGraphRotationChartTransition
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) P Fibre ∞) (a : Param) : Fibre →L[ℝ] Fibre :=
  (fderiv ℝ (rotationChartFamily G φ u ψ) (a, (0 : Fibre))).comp
    (ContinuousLinearMap.inr ℝ Param Fibre)

/-- Smoothness at any actual compactified parameter in the chart, also at
the limiting chord parameter. -/
theorem contDiffAt_roundGraphRotationChartTransition
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) P Fibre ∞) (q : Square) (hq : v q ∈ ψ.source) :
    ContDiffAt ℝ ∞ (roundGraphRotationChartTransition G φ u ψ)
      (roundGraphRotationChartParameter G φ u T q) := by
  let a := roundGraphRotationChartParameter G φ u T q
  let K := rotationChartFamily G φ u ψ
  have hK : ContDiffAt ℝ ∞ K (a, 0) :=
    contDiffAt_rotationChartFamily G φ u T ψ q hq
  have hK' : ContDiffAt ℝ ∞ (fderiv ℝ K) (a, 0) :=
    hK.fderiv_right (m := ∞) (by simp)
  have hread : ContDiffAt ℝ ∞ (fun p : Param ↦ (p, (0 : Fibre))) a :=
    contDiffAt_id.prodMk contDiffAt_const
  exact ((hK'.comp a hread).clm_comp contDiffAt_const)

/-- At the actual compactified parameter the finite coefficient is exactly
the geometric normalized chart derivative on the physical frame. -/
theorem roundGraphRotationChartTransition_eq
    (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) P Fibre ∞) (q : Square) (hq : v q ∈ ψ.source) (a : Fibre) :
    roundGraphRotationChartTransition G φ u ψ (roundGraphRotationChartParameter G φ u T q) a =
      partialChartFrame ψ (v q) hq (T.tangentFromModel q a) := by
  let p := roundGraphRotationChartParameter G φ u T q
  let H := fun x : Fibre ↦ ambientChartFamily G φ u (p, x)
  let L := (readAmbient (E := E)).comp (directionCLM G φ u p.2)
  let y := sphereProductInclusion D (v q)
  have hy : H 0 = y := ambientChartFamily_zero G φ u T q
  have hH : HasFDerivAt H L 0 := by
    have hEq : (fun x ↦ readAmbient p.1 + L x) = H := by
      funext x
      unfold H ambientChartFamily L
      change readAmbient p.1 + readAmbient (directionCLM G φ u p.2 x) =
        readAmbient (p.1 + roundGraphSpatialDirection G φ u p.2 x)
      rw [map_add, directionCLM_apply]
    rw [← hEq]
    exact L.hasFDerivAt.const_add _
  have hV : L a = mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D) (v q) (T.tangentFromModel q a) := by
    funext d
    apply ofLp_injective (p := 2)
    change roundGraphSpatialDirection G φ u (T.matrixMap q) a d = _
    rw [roundGraphSpatialDirection_eq_native G φ u T, sphereProductInclusion_mfderiv_apply]
    rfl
  have hY : H 0 ∈ sphereProductAmbientOpen D := hy.symm ▸ sphereProductInclusion_mem_ambientOpen D (v q)
  have hNm : MDifferentiableAt 𝓘(ℝ, Ambient) Iₛ (sphereProductNormalize D) (H 0) :=
    (((contMDiffOn_sphereProductNormalize D) _ hY).contMDiffAt
      ((sphereProductAmbientOpen D).isOpen.mem_nhds hY)).mdifferentiableAt (by simp)
  have hv₀ : sphereProductNormalize D (H 0) = v q := hy.symm ▸ sphereProductNormalize_inclusion D (v q)
  have hψ := ψ.mdifferentiableAt (by simp) (hv₀.symm ▸ hq)
  have hComp := hNm.hasMFDerivAt.comp (0 : Fibre) hH.hasMFDerivAt
  have hd := (hψ.hasMFDerivAt.comp (0 : Fibre) hComp).mfderiv
  have hb := hasFDerivAt_fiberDerivative (rotationChartFamily G φ u ψ)
    ((contDiffAt_rotationChartFamily G φ u T ψ q hq).differentiableAt (by simp))
  have hread := hb.hasMFDerivAt.mfderiv
  have he := DFunLike.congr_fun (hread.symm.trans hd) a
  change roundGraphRotationChartTransition G φ u ψ p a = _ at he
  change _ = (mfderiv Iₛ 𝓘(ℝ, Fibre) ψ (sphereProductNormalize D (H 0)))
    (mfderiv 𝓘(ℝ, Ambient) Iₛ (sphereProductNormalize D) (H 0) (L a)) at he
  rw [hV] at he
  have hN := sphereProductNormalize_mfderiv_inclusion D (v q) (T.tangentFromModel q a)
  change (_ : Fibre) = (T.tangentFromModel q a : Fibre) at hN
  erw [hy, hN] at he
  erw [sphereProductNormalize_inclusion, ← partialChartFrame_toContinuousLinearMap ψ (v q) hq] at he
  exact he

end JainFirst.Floer.V4
