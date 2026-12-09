module

public import JainFirst.Floer.AffineCenteredEndZones
public import JainFirst.Floer.AffineHarmonicRadiusMonotonicity
public import JainFirst.Floer.AffineTreePlateauCoordinates
public import JainFirst.NativeInterface.V2.AffineTreeFibreEnds
import all JainFirst.Floer.AffineCenteredEndZones
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineTreePatches
import all JainFirst.NativeInterface.V2.AffineTreeFibreEnds
import all JainFirst.NativeInterface.V2.SubsetContraction
import JainFirst.Floer.V4.RelativeRescaling

/-! Every new harmonic plateau pulls back into its original full plateau. -/

public noncomputable section

open Complex Function Metric Set TauCeti

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer Floer.V4 MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} (T : DomainTree O) (hT : T.Valid) {b : ℕ}
  (p : SewingParameters T.edges b) (hp : SewingPositive p)

local notation "hn" => (fun e ↦ le_of_lt (hp e))
local notation "A" => T.affineContract hT p hn
local notation "Fibre" => EdgeSetContraction.tree (AffineContraction.contraction (A))
local notation "DP" => DomainTree.domain (Fibre) 0
local notation "R" => (fun v ↦ harmonicAffineEndRadii (T.domain v) (And.left hT v))
local notation "RP" => harmonicAffineEndRadii DP (And.left (EdgeSetContraction.valid (AffineContraction.contraction (A))) 0)

variable (hB : ∀ e, T.edgeDilation hT p.1 e * (harmonicAffineEndRadii (T.domain e.succ) (hT.1 e.succ)).output <
  T.affineEdgeOuterRadius hT (fun v ↦ harmonicAffineEndRadii (T.domain v) (hT.1 v)) e)

local notation "C" => T.affineCenteredCutFamily hT R p hp hB

set_option maxHeartbeats 850000 in
/-- The full new input cap is in its owning image and retains the original
pair time, label and prescribed cap under the actual inverse gauge. -/
theorem affineCentered_inputPlateau_transport (j : Fin ((Fibre).arity 0)) {y : ℂ}
    (hy : y ∈ (DP).surface)
    (hY : ‖outputHalfPlaneCoordinate DP y - (finiteCoordinate DP j : ℂ)‖ ≤ (RP).input j) :
    let x := (A).contraction.inputs.symm ⟨0,j⟩
    let v := x.val.1
    let i := x.val.2
    let z := ((A).gauge v).invFun y
    y ∈ (C).exclusiveImage v ∧ z ∈ (C).region v ∧
    ‖outputHalfPlaneCoordinate (T.domain v) z - (finiteCoordinate (T.domain v) i : ℂ)‖ ≤ ((R) v).input i ∧
    affineNeckTime DP j y = affineNeckTime (T.domain v) i z ∧
    T.punctureLabels v i.succ = (Fibre).punctureLabels 0 j.succ ∧
    ((A).gauge v).toFun ((T.domain v).puncture i.succ) = (DP).puncture j.succ := by
  intro x v i z
  let g := (A).gauge v
  let d := T.domain v
  let a := (T.affinePathCoefficients hT p.1 v).1
  let c := (T.affinePathCoefficients hT p.1 v).2
  have ha : 0 < a := T.affinePathScale_pos hT p hp v
  have hv : (A).contraction.vertex v = 0 := affinePositiveVertex_eq_zero T hT p hp _
  have hS : z ∈ d.surface := T.affineContract_inverse_maps_surface hT p hn v (by rwa [hv])
  have hInv : g.toFun z = y := g.inverse.2 hy.1
  have hx : (A).contraction.inputs x = ⟨0,j⟩ := (A).contraction.inputs.apply_symm_apply _
  have hMark := (A).inputPoint_eq x
  rw [hx] at hMark
  change g.toFun (d.puncture i.succ) = (DP).puncture j.succ at hMark
  obtain ⟨f,hf,hCoord,hR,_⟩ := T.affineContract_harmonicRadius_bounds hT p hp v
  have hEq : f i = j := Fin.succ_injective _ (polygonDomain_puncture_injective DP ((hf i).symm.trans hMark))
  have hI := hR i
  rw [hEq] at hI
  have hCj := hCoord i
  rw [hEq] at hCj
  have hW := T.affineContract_parent_outputCoordinate hT p hp v hS
  change outputHalfPlaneCoordinate DP (g.toFun z) = (a : ℂ) * outputHalfPlaneCoordinate d z + (c : ℂ) at hW
  rw [hInv] at hW
  have hDist : outputHalfPlaneCoordinate DP y - (finiteCoordinate DP j : ℂ) =
      (a : ℂ) * (outputHalfPlaneCoordinate d z - (finiteCoordinate d i : ℂ)) := by
    rw [hW,hCj,Complex.ofReal_add,Complex.ofReal_mul]
    ring
  have hCap : ‖outputHalfPlaneCoordinate d z - (finiteCoordinate d i : ℂ)‖ ≤ ((R) v).input i := by
    rw [hDist,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha] at hY
    exact le_of_mul_le_mul_left (hY.trans hI) ha
  have hOwn := T.centeredOriginalInputCap_exclusive hT R p hp hB x hS hCap
  change g.toFun z ∈ (C).exclusiveImage v at hOwn
  rw [hInv] at hOwn
  have hTime := T.affineContract_parent_neckTime hT p hp v i j hMark hS
  change affineNeckTime DP j (g.toFun z) = _ at hTime
  rw [hInv] at hTime
  have hLabels := (A).contraction.input_labels x
  rw [hx] at hLabels
  exact ⟨hOwn,(C).inv_mem_region_of_mem_image ((C).exclusiveImage_subset_image v hOwn),hCap,hTime,hLabels.symm,hMark⟩

set_option maxHeartbeats 850000 in
/-- The new harmonic output region lies entirely in the root's exclusive
image and retains its complete prescribed outgoing time and label. -/
theorem affineCentered_outputPlateau_transport {y : ℂ} (hy : y ∈ (DP).surface)
    (hY : (RP).output ≤ ‖outputHalfPlaneCoordinate DP y -
      (affineOutputAnchor DP ((by decide : (1 : ℕ) ≤ 2).trans ((A).contraction.valid.1 0)) : ℂ)‖) :
    let z := ((A).gauge 0).invFun y
    let i : Fin (T.arity 0) := ⟨0, (by decide : (1 : ℕ) ≤ 2).trans (hT.1 0)⟩
    let j : Fin ((Fibre).arity 0) := ⟨0,(by decide : (1 : ℕ) ≤ 2).trans ((A).contraction.valid.1 0)⟩
    y ∈ (C).exclusiveImage 0 ∧ z ∈ (C).region 0 ∧
    ((R) 0).output ≤ ‖outputHalfPlaneCoordinate (T.domain 0) z -
      (affineOutputAnchor (T.domain 0) ((by decide : (1 : ℕ) ≤ 2).trans (hT.1 0)) : ℂ)‖ ∧
    affineNeckTime DP j y = affineNeckTime (T.domain 0) i z ∧
    T.punctureLabels 0 0 = (Fibre).punctureLabels 0 0 := by
  intro z i j
  let g := (A).gauge 0
  let d := T.domain 0
  have hS : z ∈ d.surface := T.affineContract_inverse_maps_surface hT p hn 0 (by rwa [(A).contraction.vertex_zero])
  have hInv : g.toFun z = y := g.inverse.2 hy.1
  have hW := T.affineContract_parent_outputCoordinate hT p hp 0 hS
  change outputHalfPlaneCoordinate DP (g.toFun z) = _ at hW
  rw [hInv, affinePathCoefficients_zero] at hW
  simp only [ofReal_one,ofReal_zero,one_mul,add_zero] at hW
  have hAnchor : finiteCoordinate DP j = finiteCoordinate d i := by
    have h := T.affineContract_origin_first hT p hn 0
    change finiteCoordinate DP j = T.firstFiniteCoordinate hT ((A).contraction.origin 0) at h
    rw [(A).contraction.origin_zero] at h
    exact h
  obtain ⟨_,_,_,_,hRp⟩ := T.affineContract_harmonicRadius_bounds hT p hp 0
  rw [affinePathCoefficients_zero,one_mul] at hRp
  have hExt : ((R) 0).output ≤ ‖outputHalfPlaneCoordinate d z - (finiteCoordinate d i : ℂ)‖ := by
    change (RP).output ≤ ‖outputHalfPlaneCoordinate DP y - (finiteCoordinate DP j : ℂ)‖ at hY
    rw [hW,hAnchor] at hY
    exact hRp.trans hY
  have hOwn := T.centeredOriginalOutputExterior_exclusive hT R p hp hB hS hExt
  change g.toFun z ∈ (C).exclusiveImage 0 at hOwn
  rw [hInv] at hOwn
  have hTime := T.affineContract_parent_neckTime hT p hp 0 i j (T.affineContract_root_firstInput_mark hT p hp) hS
  change affineNeckTime DP j (g.toFun z) = _ at hTime
  rw [hInv] at hTime
  have hLabels := ((A).contraction.output_labels 0).symm
  rw [(A).contraction.origin_zero] at hLabels
  exact ⟨hOwn,(C).inv_mem_region_of_mem_image ((C).exclusiveImage_subset_image 0 hOwn),hExt,hTime,hLabels⟩

end JainFirst.NativeInterface.V2.DomainTree

