module

public import JainFirst.Floer.AffineNeckHamiltonian
public import JainFirst.NativeInterface.V2.AffineParentFrame
public import JainFirst.NativeInterface.V2.AffineTreePath
import all JainFirst.Floer.AffineNeckHamiltonian
import all JainFirst.NativeInterface.V2.AffineTreePath
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineTreePatches
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-! The actual affine gauge transports intrinsic half-plane distances and strip times. -/

public noncomputable section

open Complex Function Metric Set TauCeti

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer Floer.UnaryStrip MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} (T : DomainTree O) (hT : T.Valid) {b : ℕ}
  (p : SewingParameters T.edges b) (hp : SewingPositive p)

local notation "hn" => (fun e ↦ le_of_lt (hp e))
local notation "A" => T.affineContract hT p hn
local notation "Fibre" => EdgeSetContraction.tree (AffineContraction.contraction (A))
local notation "DP" => DomainTree.domain (Fibre) 0

/-- The actual source-to-parent map in intrinsic output frames is the
positive affine path map, including on the edges of the punctured disc. -/
theorem affineContract_parent_outputCoordinate (v : Fin (T.edges + 1)) {z : ℂ} (hz : z ∈ (T.domain v).surface) :
    outputHalfPlaneCoordinate DP (((A).gauge v).toFun z) =
      ((T.affinePathCoefficients hT p.1 v).1 : ℂ) * outputHalfPlaneCoordinate (T.domain v) z +
        ((T.affinePathCoefficients hT p.1 v).2 : ℂ) := by
  let d := T.domain v
  let g := (A).gauge v
  let P := T.affinePathCoefficients hT p.1 v
  let W := outputHalfPlaneCoordinate d z
  have hw : 0 ≤ W.im := outputHalfPlaneCoordinate_im_nonneg d hz
  have hCan : (outputFrame d).invFun (cayley W) = z := by
    change (outputFrame d).invFun (cayley (inverseCayley ((outputFrame d).toFun z))) = z
    rw [cayley_inverseCayley (outputFrame_on_surface hz).2, (outputFrame d).inverse.1 hz.1]
  have hU : 0 ≤ (((P.1 : ℝ) : ℂ) * W + (P.2 : ℂ)).im := by
    simpa only [add_im, mul_im, ofReal_im, ofReal_re, zero_mul, add_zero] using
      mul_nonneg (T.affinePathScale_nonneg hT p.1 hn v) hw
  have hPath := affinePath_framedGauge T hT p hp v hw
  rw [hCan] at hPath
  unfold outputHalfPlaneCoordinate
  change inverseCayley ((outputFrame DP).toFun (g.toFun z)) = _
  rw [hPath, inverseCayley_cayley hU]
  rfl

/-- The output anchor of the root is the first actual finite mark of the parent. -/
theorem affineContract_root_firstInput_mark :
    let i : Fin (T.arity 0) := ⟨0, (by decide : (1 : ℕ) ≤ 2).trans (hT.1 0)⟩
    let j : Fin ((Fibre).arity 0) := ⟨0,(by decide : (1 : ℕ) ≤ 2).trans ((A).contraction.valid.1 0)⟩
    ((A).gauge 0).toFun ((T.domain 0).puncture i.succ) = (DP).puncture j.succ := by
  intro i j
  let g := (A).gauge 0
  let d := T.domain 0
  have hCoord : finiteCoordinate DP j = finiteCoordinate d i := by
    have h := T.affineContract_origin_first hT p hn 0
    change (Fibre).firstFiniteCoordinate (A).contraction.valid 0 =
      T.firstFiniteCoordinate hT ((A).contraction.origin 0) at h
    rw [(A).contraction.origin_zero] at h
    exact h
  have hz : d.puncture i.succ ∈ closedDisc := sphere_subset_closedBall (d.puncture_mem_discBoundary i.succ)
  have hInv : (outputFrame d).invFun (realBoundaryPoint (finiteCoordinate d i)) = d.puncture i.succ := by
    rw [← outputFrame_input d i, (outputFrame d).inverse.1 hz]
  have h := T.affinePath_framedGauge_real hT p hp 0 (finiteCoordinate d i)
  change (outputFrame DP).toFun (g.toFun ((outputFrame d).invFun (realBoundaryPoint (finiteCoordinate d i)))) =
    realBoundaryPoint ((T.affinePathCoefficients hT p.1 0).1 * finiteCoordinate d i +
      (T.affinePathCoefficients hT p.1 0).2) at h
  rw [hInv, affinePathCoefficients_zero, one_mul, add_zero, ← hCoord, ← outputFrame_input DP j] at h
  exact (outputFrame DP).inverse.1.injOn (g.mapsTo_closed hz)
    (sphere_subset_closedBall ((DP).puncture_mem_discBoundary j.succ)) h

private theorem affineContract_parent_neck_marks (v : Fin (T.edges + 1)) (i : Fin (T.arity v)) (j : Fin ((Fibre).arity 0))
    (hmark : ((A).gauge v).toFun ((T.domain v).puncture i.succ) = (DP).puncture j.succ)
    (k : Fin 2) :
    ((A).gauge v).toFun ((affineNeckDomain (T.domain v) i).puncture k) = (affineNeckDomain DP j).puncture k := by
  have hOut := (A).outputPoint_eq v
  rw [affinePositiveVertex_eq_zero T hT p hp ((A).contraction.vertex v)] at hOut
  fin_cases k
  · change ((A).gauge v).toFun ((affineNeckDomain (T.domain v) i).puncture 0) = (affineNeckDomain DP j).puncture 0
    rwa [affineNeckDomain_output, affineNeckDomain_output]
  · change ((A).gauge v).toFun ((affineNeckDomain (T.domain v) i).puncture 1) = (affineNeckDomain DP j).puncture 1
    rwa [affineNeckDomain_input, affineNeckDomain_input]

/-- The transverse profiles agree under any actual component gauge aligning the
two finite inputs and the shared output. -/
theorem affineContract_parent_neckTime (v : Fin (T.edges + 1)) (i : Fin (T.arity v)) (j : Fin ((Fibre).arity 0))
    (hmark : ((A).gauge v).toFun ((T.domain v).puncture i.succ) = (DP).puncture j.succ)
    {z : ℂ} (hz : z ∈ (T.domain v).surface) :
    affineNeckTime DP j (((A).gauge v).toFun z) = affineNeckTime (T.domain v) i z :=
  unaryTime_automorphism _ _ _ (T.affineContract_parent_neck_marks hT p hp v i j hmark)
    (surface_subset_affineNeck (T.domain v) i hz)

/-- The same marked affine gauge pulls back the transverse differential exactly. -/
theorem affineContract_parent_neckDifferential (v : Fin (T.edges + 1)) (i : Fin (T.arity v))
    (j : Fin ((Fibre).arity 0))
    (hmark : ((A).gauge v).toFun ((T.domain v).puncture i.succ) = (DP).puncture j.succ)
    {z : ℂ} (hz : z ∈ (T.domain v).surface) (τ : ℂ) :
    fderiv ℝ (affineNeckTime DP j) (((A).gauge v).toFun z)
      (fderivWithin ℝ ((A).gauge v).toFun closedDisc z τ) = fderiv ℝ (affineNeckTime (T.domain v) i) z τ :=
  unaryTime_differential_automorphism _ _ _ (T.affineContract_parent_neck_marks hT p hp v i j hmark)
    (surface_subset_affineNeck (T.domain v) i hz) τ

end JainFirst.NativeInterface.V2.DomainTree

