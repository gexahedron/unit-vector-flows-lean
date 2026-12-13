module

public import JainFirst.Unconditional.DiscPhysicalNormalization.OriginalRetuneCompactFeature
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Tactic

/-! The ordinary positive-scale clocks have an exact factorisation through
the within derivative in the disc argument on the closed product. This
is the same original full-Hamiltonian finite ambient centre, not a
separate derivative at a zero-scale strip. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscPhysicalNormalization

open Analysis Floer Floer.V4 NativeDiscFacePreglue NativeInterface.V2
open DiscNonlinear DiscNonlinear.TrineFace
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Pt" => (ℝ × ℝ)
local notation "Ambient" => (Fin 3 → Vec3)
local notation "Fibre" => TrineArcFibre
local notation "K" => (Icc (0 : ℝ) 1 ×ˢ (closedDisc : Set ℂ))

variable {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {x : HamiltonianChord (F.data aL) globalTrine globalEquators} {side : Bool}
  {b : RetainedOriginalTrineFaceFibre F aL x side}
  (R : RetainedTrineDiscActualTransport b)

theorem originalRetuneCompact_uniqueDiff : UniqueDiffOn ℝ K := by
  apply uniqueDiffOn_Icc_zero_one.prod
  change UniqueDiffOn ℝ (closedBall (0 : ℂ) 1)
  apply uniqueDiffOn_convex (convex_closedBall (0 : ℂ) (1 : ℝ))
  exact ⟨0, ball_subset_interior_closedBall (mem_ball_self zero_lt_one)⟩

/-- The exact common-midpoint ambient formula used by the original clocks. -/
def originalRetuneCompactAmbient (q : ℝ × ℂ) : Ambient :=
  trineSpatialResidualAmbient (discClockReference b) (originalRetuneCompactFeature R q, 0)

theorem contDiffOn_originalRetuneCompactAmbient :
    ContDiffOn ℝ ∞ (originalRetuneCompactAmbient R) K :=
  (contDiff_trineSpatialResidualAmbient (discClockReference b)).comp_contDiffOn
    ((contDiffOn_originalRetuneCompactFeature R).prodMk contDiffOn_const)

/-- This is only the second (marked-disc coordinate) slot. The first,
physical time, stays fixed when the clock is differentiated. -/
def originalRetuneCompactDiscSlot (q : ℝ × ℂ) : ℂ →L[ℝ] Ambient :=
  (fderivWithin ℝ (originalRetuneCompactAmbient R) K q).comp
    (ContinuousLinearMap.inr ℝ ℝ ℂ)

theorem continuousOn_originalRetuneCompactDiscSlot :
    ContinuousOn (originalRetuneCompactDiscSlot R) K :=
  ((contDiffOn_originalRetuneCompactAmbient R).continuousOn_fderivWithin
    originalRetuneCompact_uniqueDiff (by simp)).clm_comp continuousOn_const

private theorem hasFDerivAt_original_clock_parameters (node ε : ℝ) :
    HasFDerivAt (fun u : ℝ × ℝ ↦ (node + ε * u.1, ε * Real.exp u.2))
      (ε • ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 := by
  let X := ContinuousLinearMap.fst ℝ ℝ ℝ
  let Y := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hNode : HasFDerivAt (fun u : ℝ × ℝ ↦ node + ε * u.1) (ε • X) 0 := by
    simpa only [X, ContinuousLinearMap.coe_fst', Pi.smul_def, smul_eq_mul] using
      (X.hasFDerivAt.const_smul ε).const_add node
  have hExp : HasFDerivAt (fun u : ℝ × ℝ ↦ Real.exp u.2) Y 0 := by
    simpa only [Real.exp_zero, one_smul, Y, ContinuousLinearMap.coe_snd',
      Function.comp_def] using
      (Real.hasDerivAt_exp 0).comp_hasFDerivAt_of_eq (0 : ℝ × ℝ)
        Y.hasFDerivAt (by simp [Y])
  have hScale : HasFDerivAt (fun u : ℝ × ℝ ↦ ε * Real.exp u.2) (ε • Y) 0 := by
    simpa only [Pi.smul_def, smul_eq_mul] using hExp.const_smul ε
  have hColumns : (ε • X).prod (ε • Y) = ε • ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    apply ContinuousLinearMap.ext
    intro u
    rfl
  simpa only [hColumns] using hNode.prodMk hScale


/-- Exact equality *before* the rank argument, including at irregular
points of the disc. There is no need to assume an immersion on the probe. -/
theorem discClockAmbientOperator_rescaledPoint_scale_eq
    (node a : ℝ) (ha : 0 < a) (z : ℂ) (hz : 0 < z.im)
    (hcore : ‖(a : ℂ) * z‖ < 1 / 8) :
    (discClockAmbientOperator R ((node, a), rescaledPoint side node a z)).comp
        (a • ContinuousLinearMap.id ℝ Pt) =
      (originalRetuneCompactDiscSlot R ((rescaledPoint side node a z).2,
        standardCayley z)).comp (discClockSlopes side z) := by
  let p := rescaledPoint side node a z
  let κ (u : Pt) : Pt := (node + a * u.1, a * Real.exp u.2)
  let q (u : Pt) : ℝ × ℂ := (p.2, discCoordinate side (κ u).1 (κ u).2 p)
  have hp : p ∈ Floer.openStrip :=
    rescaledPoint_mem_openStrip_of_clockCore side node ha z hz hcore
  have hκ : HasFDerivAt κ (a • ContinuousLinearMap.id ℝ Pt) 0 :=
    hasFDerivAt_original_clock_parameters node a
  have hκ0 : κ 0 = (node, a) := by simp [κ]
  have hq0 : q 0 = (p.2, standardCayley z) := by
    change (p.2, discCoordinate side (κ 0).1 (κ 0).2 p) = _
    rw [hκ0, discCoordinate_rescaled_core side node ha z hcore.le]
  have hqK (u : Pt) : q u ∈ K := by
    refine ⟨Ioo_subset_Icc_self hp, ?_⟩
    rw [mem_closedBall_zero_iff]
    exact discCoordinate_norm_le_one side (κ u).1 (mul_pos ha (Real.exp_pos _))
      (Ioo_subset_Icc_self hp)
  have hslot : HasFDerivAt (fun u : Pt ↦ discCoordinate side (κ u).1 (κ u).2 p)
      (discClockSlopes side z) 0 :=
    hasFDerivAt_discCoordinate_rescaledPoint_clock side node ha z hz hcore
  let L := ContinuousLinearMap.inr ℝ ℝ ℂ
  have ht : HasFDerivAt (fun _ : Pt ↦ p.2) (0 : Pt →L[ℝ] ℝ) 0 :=
    hasFDerivAt_const p.2 0
  have hProd : (0 : Pt →L[ℝ] ℝ).prod (discClockSlopes side z) =
      L.comp (discClockSlopes side z) := by
    apply ContinuousLinearMap.ext
    intro u
    simp [L]
  have hqD : HasFDerivAt q (L.comp (discClockSlopes side z)) 0 := by
    rw [← hProd]
    exact ht.prodMk hslot
  have hA := ((contDiffOn_originalRetuneCompactAmbient R).differentiableOn
      (by simp) (q 0) (hqK 0)).hasFDerivWithinAt
  have hG := hA.comp_hasFDerivAt (0 : Pt) hqD (Filter.Eventually.of_forall hqK)
  have hEq : (fun u : Pt ↦ discClockAmbientCentre R (κ u, p)) =
      originalRetuneCompactAmbient R ∘ q := by
    funext u
    unfold discClockAmbientCentre
    rw [discClockFeatures_eq_joint]
    rfl
  rw [← hEq] at hG
  have hBase : ((node, a), p) ∈ discClockDomain := ⟨⟨mem_univ _, ha⟩, hp⟩
  have hD : HasFDerivAt (fun c : Pt ↦ discClockAmbientCentre R (c, p))
      (discClockAmbientOperator R ((node, a), p)) (κ 0) := by
    rw [hκ0]
    exact discClockAmbientCentre_hasFDerivAt_parameters R hBase
  have hSame := (hD.comp (0 : Pt) hκ).unique hG
  rw [hq0] at hSame
  simpa only [L, originalRetuneCompactDiscSlot, ContinuousLinearMap.comp_assoc] using hSame

/-- The original two coordinate axes, not two newly chosen probe directions. -/
def originalRetuneClockAxis (j : Fin 2) : Pt :=
  if j = 0 then (1, 0) else (0, 1)

/-- The full same-frame native column at a positive scale, using the
compact within derivative and the actual Gram reader. -/
theorem discClockField_rescaledPoint_scale_eq
    (node a : ℝ) (ha : 0 < a) (z : ℂ) (hz : 0 < z.im)
    (hcore : ‖(a : ℂ) * z‖ < 1 / 8) (j : Fin 2) :
    a • discClockField R j ((node, a), rescaledPoint side node a z) =
      trineSpatialResidualRead (discClockReference b)
        (originalRetuneCompactFeature R ((rescaledPoint side node a z).2, standardCayley z), 0)
        (originalRetuneCompactDiscSlot R ((rescaledPoint side node a z).2, standardCayley z)
          (discClockSlopes side z (originalRetuneClockAxis j))) := by
  let p := rescaledPoint side node a z
  let P := ((node, a), p)
  let u := originalRetuneClockAxis j
  have hCol : discClockOperator R P u = discClockField R j P := by
    rw [discClockOperator_apply]
    fin_cases j <;> simp [u, originalRetuneClockAxis]
  have hv := DFunLike.congr_fun
    (discClockAmbientOperator_rescaledPoint_scale_eq R node a ha z hz hcore) u
  change discClockAmbientOperator R P (a • u) =
    originalRetuneCompactDiscSlot R (p.2, standardCayley z) (discClockSlopes side z u) at hv
  have hApply := congrArg (discClockRead R P) hv
  rw [map_smul, map_smul] at hApply
  change a • discClockOperator R P u = _ at hApply
  rw [hCol] at hApply
  simpa only [discClockRead, P, p, u, discClockFeatures_rescaledPoint_literal R node a ha z
    hcore.le] using hApply

end JainFirst.Unconditional.DiscPhysicalNormalization

/-- info: 'JainFirst.Unconditional.DiscPhysicalNormalization.discClockField_rescaledPoint_scale_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscPhysicalNormalization.discClockField_rescaledPoint_scale_eq
