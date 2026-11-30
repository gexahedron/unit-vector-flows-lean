module

public import JainFirst.Analysis.SpatialChartHamiltonianDifferential
import all JainFirst.Analysis.SpatialChartMixedDifferential
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Longitudinal translation solves the actual differentiated equation

At a zero of the physical equation, differentiating in its translation
direction gives the linearized equation in a spatial fibre frame. The
derivative formula uses only a left inverse of the vertical derivative.
-/

public noncomputable section

open Filter Function
open scoped ContDiff Topology

namespace JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "Point" => (ℝ × ℝ)
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)

/-- The exact spatial linearization annihilates the centre translation
field, by differentiating the genuine time-dependent physical equation
in the longitudinal direction. -/
theorem spatialChartPerturbedCR_translation_eq_zero
    {Φ : Point × V → W} {J : ℝ × W → W →L[ℝ] W} {X : ℝ × W → W}
    {H : Point × V → W →L[ℝ] V} {ξ : Point → V} {z : Point}
    (hΦ : ContDiffAt ℝ 2 Φ (z, 0)) (hJ : DifferentiableAt ℝ J (z.2, Φ (z, 0)))
    (hX : DifferentiableAt ℝ X (z.2, Φ (z, 0)))
    (hH : DifferentiableAt ℝ (fun q ↦ H (z, q)) 0)
    (hξ : DifferentiableAt ℝ ξ z)
    (hInv : LeftInverse (H (z, 0)) (chartFibreFDeriv Φ z 0))
    (hVel : ∀ᶠ y in 𝓝 z, chartFibreFDeriv Φ y 0 (ξ y) = chartBaseFDeriv Φ y 0 ds)
    (hSolution : ∀ᶠ y in 𝓝 z, spatialChartPerturbedCRResidual Φ
      (fun y w ↦ J (y.2, w)) (fun y w ↦ X (y.2, w)) ds dt y 0 = 0) :
    fderiv ℝ ξ z ds + H (z, 0) (J (z.2, Φ (z, 0))
      (chartFibreFDeriv Φ z 0 (fderiv ℝ ξ z dt))) +
      fderiv ℝ (fun q ↦ H (z, q) (spatialChartPerturbedCRResidual Φ
        (fun y w ↦ J (y.2, w)) (fun y w ↦ X (y.2, w)) ds dt z q)) 0 (ξ z) = 0 := by
  let w := fun y : Point ↦ Φ (y, (0 : V))
  let d := fderiv ℝ w
  let d' := fderiv ℝ d z
  let G := fun y : Point ↦ chartFibreFDeriv Φ y 0
  let p := fun y : Point ↦ (y.2, w y)
  let P := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (d z)
  let A := fun y : Point ↦ J (p y)
  let A' := (fderiv ℝ J (p z)).comp P
  let B := fun y : Point ↦ X (p y)
  let B' := (fderiv ℝ X (p z)).comp P
  let Y := fun y : Point ↦ d y dt - B y
  let v := ξ z
  let dξ := fderiv ℝ ξ z
  let G' := fderiv ℝ G z
  let A₀ := fun q : W ↦ J (z.2, q)
  let B₀ := fun q : W ↦ X (z.2, q)
  let R := fun y : Point ↦ spatialChartPerturbedCRResidual Φ
    (fun y w ↦ J (y.2, w)) (fun y w ↦ X (y.2, w)) ds dt y 0
  have hw : ContDiffAt ℝ 2 w z := hΦ.comp z (contDiffAt_id.prodMk contDiffAt_const)
  have hd : HasFDerivAt d d' z :=
    ((hw.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hDir (a : Point) : HasFDerivAt (fun y ↦ d y a) (d'.flip a) z := by
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using hd.clm_apply (hasFDerivAt_const a z)
  have hG : HasFDerivAt G G' z :=
    (hasFDerivAt_chartFibreFDeriv_base hΦ).differentiableAt.hasFDerivAt
  have hP : HasFDerivAt p P z :=
    hasFDerivAt_snd.prodMk (hw.differentiableAt (by simp)).hasFDerivAt
  have hA : HasFDerivAt A A' z := hJ.hasFDerivAt.comp z hP
  have hB : HasFDerivAt B B' z := hX.hasFDerivAt.comp z hP
  have hY : HasFDerivAt Y (d'.flip dt - B') z := (hDir dt).sub hB
  have hR : HasFDerivAt R (d'.flip ds + (A z).comp (d'.flip dt - B') + A'.flip (Y z)) z := by
    have he : R = (fun y ↦ d y ds) + fun y ↦ A y (Y y) := rfl
    rw [he, add_assoc]
    exact (hDir ds).add (hA.clm_apply hY)
  have hZero : fderiv ℝ R z ds = 0 := by
    have he : R =ᶠ[𝓝 z] (fun _ ↦ 0) := hSolution
    rw [he.fderiv_eq]
    change fderiv ℝ (Function.const Point (0 : W)) z ds = 0
    simp only [fderiv_const, Pi.zero_apply, zero_apply]
  rw [hR.fderiv] at hZero
  have hZero' : d' ds ds + A z (d' ds dt - B' ds) + A' ds (Y z) = 0 := hZero
  have hVelEq : (fun y ↦ G y (ξ y)) =ᶠ[𝓝 z] (fun y ↦ d y ds) := hVel
  have hVal : G z v = d z ds := hVelEq.eq_of_nhds
  have hDirProd (a : Point) : d' a ds = G' a v + G z (dξ a) := by
    have hEq : (d'.flip ds) =
        (G z).comp dξ + G'.flip v :=
      (hDir ds).fderiv.symm.trans (hVelEq.fderiv_eq.symm.trans (hG.clm_apply hξ.hasFDerivAt).fderiv)
    have h := congrArg (fun L : Point →L[ℝ] W ↦ L a) hEq
    change d' a ds = G z (dξ a) + G' a v at h
    exact h.trans (add_comm _ _)
  have hSymm : d' ds dt = d' dt ds := hw.isSymmSndFDerivAt (by simp) ds dt
  have hIn (q : W) : HasFDerivAt (fun y : W ↦ (z.2, y)) (ContinuousLinearMap.inr ℝ ℝ W) q :=
    (hasFDerivAt_const z.2 q).prodMk (hasFDerivAt_id q)
  have hJ₀ : HasFDerivAt A₀ ((fderiv ℝ J (p z)).comp (ContinuousLinearMap.inr ℝ ℝ W)) (w z) :=
    hJ.hasFDerivAt.comp (w z) (hIn (w z))
  have hX₀ : HasFDerivAt B₀ ((fderiv ℝ X (p z)).comp (ContinuousLinearMap.inr ℝ ℝ W)) (w z) :=
    hX.hasFDerivAt.comp (w z) (hIn (w z))
  have hJdir : A' ds = fderiv ℝ A₀ (w z) (G z v) := by
    rw [hJ₀.fderiv, hVal]
    rfl
  have hXdir : B' ds = fderiv ℝ B₀ (w z) (G z v) := by
    rw [hX₀.fderiv, hVal]
    rfl
  let C := fderiv ℝ A₀ (w z) (G z v) (Y z) -
      A z (fderiv ℝ B₀ (w z) (G z v)) + G' ds v + A z (G' dt v)
  have hSum : (G z (dξ ds) + A z (G z (dξ dt))) + C = 0 := by
    calc
      _ = d' ds ds + A z (d' ds dt - B' ds) + A' ds (Y z) := by
        rw [hSymm, hDirProd ds, hDirProd dt, hJdir, hXdir]
        simp only [C, map_add, map_sub]
        abel
      _ = 0 := hZero'
  have hCentral : R z = 0 := (show R =ᶠ[𝓝 z] (fun _ ↦ 0) from hSolution).eq_of_nhds
  have hVert := fderiv_spatialChartPerturbedCRResidual_in_frame
    (A := fun y w ↦ J (y.2, w)) (X := fun y w ↦ X (y.2, w)) (H := H) hΦ
    hJ₀.differentiableAt hX₀.differentiableAt hH ds dt hCentral v
  have hVert' :
      fderiv ℝ (fun q ↦ H (z, q) (spatialChartPerturbedCRResidual Φ
        (fun y w ↦ J (y.2, w)) (fun y w ↦ X (y.2, w)) ds dt z q)) 0 v = H (z, 0) C := hVert
  rw [hVert']
  change dξ ds + H (z, 0) (A z (G z (dξ dt))) + H (z, 0) C = 0
  calc
    _ = H (z, 0) ((G z (dξ ds) + A z (G z (dξ dt))) + C) := by
      have h0 : H (z, 0) (G z (dξ ds)) = dξ ds := hInv _
      rw [map_add (H (z, 0)) (G z (dξ ds) + A z (G z (dξ dt))) C,
        map_add (H (z, 0)) (G z (dξ ds)) (A z (G z (dξ dt))), h0]
    _ = 0 := by rw [hSum, map_zero]

end JainFirst.Analysis

