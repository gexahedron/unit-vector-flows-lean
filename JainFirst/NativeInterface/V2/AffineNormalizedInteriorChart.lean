module

public import JainFirst.NativeInterface.V2.AffineNormalizedParentSmooth
public import JainFirst.NativeInterface.V2.AffineRecoveryPositiveReadback
public import JainFirst.NativeInterface.V2.AffineRecoverySmooth
public import JainFirst.NativeInterface.V2.AffineRecoveryRealization
public import JainFirst.NativeInterface.V2.NormalizedArityCoordinates
public import JainFirst.NativeInterface.V2.SmoothLeftInverseChart
import all JainFirst.NativeInterface.V2.AffineNormalizedParentSmooth
import all JainFirst.NativeInterface.V2.AffineRecoveryPositiveReadback
import all JainFirst.NativeInterface.V2.AffineRecoverySmooth
import all JainFirst.NativeInterface.V2.AffineRecoveryRealization
import all JainFirst.NativeInterface.V2.AffineNormalizedBodyPatches
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts
import all JainFirst.NativeInterface.V2.NormalizedArityCoordinates
import all JainFirst.NativeInterface.V2.SmoothLeftInverseChart
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
The actual normalized affine family is a genuine open chart on the full
positive sewing source. The numerical readback is smooth near every
positive parent, and the source and marked target have the same dimension.
-/

open Function Module Set
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

/-- The actual positive normalized parent coordinates, with their measured inverse. -/
def affineNormalizedInteriorChart (T : DomainTree O) (hT : T.Valid) :
    OpenPartialHomeomorph (SewingParameters T.edges T.bodyCount) (NormalizedDomain T.sewnArity) := by
  let H := normalizedDomainArityHomeomorph T.sewnArity (T.sewnArity_stable hT)
  let P := SewingParameters T.edges T.bodyCount
  let E := Fin (T.sewnArity - 2) → ℝ
  let S : Set P := {p | SewingPositive p}
  let F (p : P) : E := H.symm (T.affineNormalizedBodyParent hT p)
  let D (x : E) := (H x).val
  let G (x : E) : P := T.recoveryParameters hT (D x)
  have hF : ContDiffOn ℝ ∞ F S := normalizedDomainArityHomeomorph_symm_contDiffOn_of_angles
    (T.sewnArity_stable hT) (T.affineNormalizedBodyParent_angle_contDiffOn_positive hT)
  have hD : ContDiff ℝ ∞ (fun x ↦ (D x).angle) :=
    normalizedDomainArityHomeomorph_angle_contDiff T.sewnArity (T.sewnArity_stable hT)
  have hBody (p : P) : D (F p) = (T.affineNormalizedBodyParent hT p).val :=
    congrArg Subtype.val (H.apply_symm_apply (T.affineNormalizedBodyParent hT p))
  have hG : ∀ p ∈ S, ContDiffAt ℝ ∞ G (F p) := by
    intro p hp
    apply contDiffAt_recoveryCoordinates_of_angles T hT hD
    intro e
    rw [hBody p, (T.affineNormalizedBodyParent_recover_scales_bodies hT p hp).1 e]
    exact oneNodeScale_lt _
  have hGF : EqOn (G ∘ F) id S := by
    intro p hp
    change ((fun e ↦ -Real.log (1 - 4 * T.recoverySewingScale hT (D (F p)) e)),
      T.recoveryBodyCoordinates hT (D (F p))) = p
    rw [hBody p]
    exact T.affineNormalizedBodyParent_recover_coordinates hT p hp
  have hDim : finrank ℝ P = finrank ℝ E := by
    change finrank ℝ ((Fin T.edges → ℝ) × (Fin T.bodyCount → ℝ)) =
      finrank ℝ (Fin (T.sewnArity - 2) → ℝ)
    rw [Module.finrank_prod]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact T.edges_add_bodyCount hT
  exact (openPartialHomeomorphOfSmoothLeftInverse isOpen_sewingPositive F G hF hG hGF hDim).trans
    H.toOpenPartialHomeomorph

theorem affineNormalizedInteriorChart_source (T : DomainTree O) (hT : T.Valid) :
    (T.affineNormalizedInteriorChart hT).source = {p | SewingPositive p} := by
  unfold affineNormalizedInteriorChart
  rw [OpenPartialHomeomorph.trans_source]
  change {p : SewingParameters T.edges T.bodyCount | SewingPositive p} ∩
    (fun p ↦ (normalizedDomainArityHomeomorph T.sewnArity (T.sewnArity_stable hT)).symm
      (T.affineNormalizedBodyParent hT p)) ⁻¹' univ = _
  rw [preimage_univ, inter_univ]

theorem affineNormalizedInteriorChart_apply (T : DomainTree O) (hT : T.Valid)
    (p : SewingParameters T.edges T.bodyCount) :
    (T.affineNormalizedInteriorChart hT) p = T.affineNormalizedBodyParent hT p := by
  let H := normalizedDomainArityHomeomorph T.sewnArity (T.sewnArity_stable hT)
  change H (H.symm (T.affineNormalizedBodyParent hT p)) = _
  exact H.apply_symm_apply _

theorem affineNormalizedInteriorChart_symm_apply (T : DomainTree O) (hT : T.Valid)
    (d : NormalizedDomain T.sewnArity) :
    (T.affineNormalizedInteriorChart hT).symm d = T.recoveryParameters hT d.val := by
  let H := normalizedDomainArityHomeomorph T.sewnArity (T.sewnArity_stable hT)
  change T.recoveryParameters hT (H (H.symm d)).val = T.recoveryParameters hT d.val
  rw [H.apply_symm_apply]

/-- The open target consists exactly of the normalized domains whose
measured sewing scales are in the marked affine range. -/
theorem affineNormalizedInteriorChart_target (T : DomainTree O) (hT : T.Valid) :
    (T.affineNormalizedInteriorChart hT).target =
      {d | ∀ e, T.recoverySewingScale hT d.val e < 1 / 4} := by
  let C := T.affineNormalizedInteriorChart hT
  have hS : C.source = {p | SewingPositive p} := T.affineNormalizedInteriorChart_source hT
  ext d
  constructor
  · intro hd
    let p := C.symm d
    have hp : p ∈ C.source := C.map_target hd
    have hP : SewingPositive p := by
      change p ∈ {r | SewingPositive r}
      rwa [← hS]
    have hEq : T.affineNormalizedBodyParent hT p = d :=
      (T.affineNormalizedInteriorChart_apply hT p).symm.trans (C.right_inv hd)
    intro e
    rw [← hEq, (T.affineNormalizedBodyParent_recover_scales_bodies hT p hP).1 e]
    exact oneNodeScale_lt _
  · intro hd
    let p := T.recoveryParameters hT d.val
    have hP : SewingPositive p := T.recoveryParameters_positive hT d.val hd
    have hp : p ∈ C.source := by rwa [hS]
    have hEq : C p = d := (T.affineNormalizedInteriorChart_apply hT p).trans
      (Subtype.ext (T.affineNormalizedBodyParent_recovery hT d.val d.property hd))
    rw [← hEq]
    exact C.map_source hp

end JainFirst.NativeInterface.V2.DomainTree

namespace JainFirst.NativeInterface.V2

/-- The actual normalized atlas satisfies the open-chart and closed-corner
source clause of `PlumbingCoordinateRealization` for every patch. -/
theorem affineNormalizedBodyAtlas_exactCoordinates (O : Type) :
    ∀ q b n m C, C ∈ affineNormalizedBodyAtlas O q b n m → q + b = n - 2 ∧
      ∃ e : OpenPartialHomeomorph (SewingParameters q b) (NormalizedDomain n),
        e.source = {p | SewingPositive p} ∧
        (∀ p ∈ e.source, SewingPositive p ∧ C.parentDomain p = (e p).val) ∧
        ∀ p z, (p, z) ∈ C.region → (∀ a, 0 ≤ p.1 a) → p ∈ closure e.source := by
  apply affineNormalizedBodyAtlas_forall
  intro T hT v
  let e := T.affineNormalizedInteriorChart hT
  have hS : e.source = {p | SewingPositive p} := T.affineNormalizedInteriorChart_source hT
  refine ⟨T.edges_add_bodyCount hT, e, hS, ?_, ?_⟩
  · intro p hp
    change SewingPositive p ∧ (T.affineNormalizedBodyParent hT p).val = (e p).val
    have hp' : SewingPositive p := by
      change p ∈ {r | SewingPositive r}
      rwa [← hS]
    exact ⟨hp', congrArg Subtype.val (T.affineNormalizedInteriorChart_apply hT p).symm⟩
  · intro p _ _ hp
    rw [hS]
    exact sewingNonnegative_mem_closure_positive p hp

end JainFirst.NativeInterface.V2
