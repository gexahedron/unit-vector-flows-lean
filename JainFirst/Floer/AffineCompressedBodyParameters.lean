module

public import JainFirst.Floer.AffineMovingSewingCompression
public import JainFirst.Floer.AffineTreeCenteredMargins
public import JainFirst.Floer.AffineHomogeneousEndRadii
public import JainFirst.NativeInterface.V2.AffineTreeBodyCharts
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.Floer.AffineMovingSewingCompression
import all JainFirst.Floer.AffineSewingCompression
import all JainFirst.Floer.AffineTreeCenteredMargins
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts
import all JainFirst.NativeInterface.V2.AffineTreeBranchBounds
import all JainFirst.NativeInterface.V2.AffineTreeDilation
import all JainFirst.NativeInterface.V2.AffineMovingEdgeData
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.Coherence

/-! The actual smoothly compressed affine chart for moving stable bodies. -/

public noncomputable section

open Set
open scoped ContDiff

namespace JainFirst.NativeInterface.V2.DomainTree

open MarkedAffineSplice

variable {O : Type} (T : DomainTree O) (hT : T.Valid)

local notation "Body" => Fin T.bodyCount → ℝ
local notation "Param" => SewingParameters T.edges T.bodyCount
local notation "U" => fun u ↦ T.withComponentDomains (T.bodyDomains hT u)
local notation "hU" => fun u ↦ withComponentDomains_valid hT (T.bodyDomains hT u)

/-- Prepared radii are computed from every actual moving body. -/
def affineBodyEndRadii (u : Body) : (U u).AffineTreeEndRadii (hU u) :=
  fun v ↦ homogeneousAffineEndRadii (T.bodyDomains hT u v) (hT.1 v)

theorem affineBodyEndRadii_input_contDiff (v : Fin (T.edges + 1)) (i : Fin (T.arity v)) :
    ContDiff ℝ ∞ (fun u ↦ (T.affineBodyEndRadii hT u v).input i) := by
  apply contDiff_iff_contDiffAt.mpr
  intro u
  simpa only [affineBodyEndRadii] using homogeneousAffineEndRadii_input_contDiffAt
    (hT.1 v) ((T.bodyDomains_angle_contDiff hT v).contDiffAt (x := u)) i

theorem affineBodyEndRadii_output_contDiff (v : Fin (T.edges + 1)) :
    ContDiff ℝ ∞ (fun u ↦ (T.affineBodyEndRadii hT u v).output) := by
  apply contDiff_iff_contDiffAt.mpr
  intro u
  simpa only [affineBodyEndRadii] using homogeneousAffineEndRadii_output_contDiffAt
    (hT.1 v) ((T.bodyDomains_angle_contDiff hT v).contDiffAt (x := u))

def affineBodyBaseInputWidth (u : Body) (v : Fin (T.edges + 1)) : ℝ :=
  inputWidth (T.bodyDomains hT u v) ((by decide : (1 : ℕ) ≤ 2).trans (hT.1 v))

theorem affineBodyBaseInputWidth_pos (u : Body) (v : Fin (T.edges + 1)) :
    0 < T.affineBodyBaseInputWidth hT u v := inputWidth_pos_of_stable _ (hT.1 v) _

theorem affineBodyBaseInputWidth_contDiff (v : Fin (T.edges + 1)) :
    ContDiff ℝ ∞ (fun u ↦ T.affineBodyBaseInputWidth hT u v) := by
  apply contDiff_iff_contDiffAt.mpr
  intro u
  simp only [affineBodyBaseInputWidth, inputWidth_eq_coordinateWidth]
  exact contDiffAt_coordinateWidth
    (contDiff_finiteCoordinates (T.bodyDomains_angle_contDiff hT v)).contDiffAt _

def affineBodyInputGap (u : Body) (e : Fin T.edges) : ℝ :=
  inputGap (T.bodyDomains hT u (T.parent e)) (T.slot e)

theorem affineBodyInputGap_pos (u : Body) (e : Fin T.edges) :
    0 < T.affineBodyInputGap hT u e := inputGap_pos _ _

theorem affineBodyInputGap_contDiff (e : Fin T.edges) :
    ContDiff ℝ ∞ (fun u ↦ T.affineBodyInputGap hT u e) :=
  T.contDiff_movingInputGap (T.bodyDomains hT) (T.bodyDomains_angle_contDiff hT) e

private def compressionNumerator (u : Body) (e : Fin T.edges) : ℝ :=
  (T.affineBodyEndRadii hT u (T.parent e)).input (T.slot e) * T.affineBodyBaseInputWidth hT u e.succ

private def compressionDenominatorTerm (u : Body) (e : Fin T.edges) : ℝ :=
  T.affineBodyInputGap hT u e * (T.affineBodyEndRadii hT u e.succ).output

/-- The compression takes account of the parent gap and the child's base width. -/
def affineBodyCompression (u : Body) (e : Fin T.edges) : ℝ :=
  T.compressionNumerator hT u e /
    (T.compressionNumerator hT u e + T.compressionDenominatorTerm hT u e)

private theorem compressionNumerator_pos (u : Body) (e : Fin T.edges) :
    0 < T.compressionNumerator hT u e :=
  mul_pos ((T.affineBodyEndRadii hT u (T.parent e)).input_pos (T.slot e))
    (T.affineBodyBaseInputWidth_pos hT u e.succ)

private theorem compressionDenominatorTerm_pos (u : Body) (e : Fin T.edges) :
    0 < T.compressionDenominatorTerm hT u e :=
  mul_pos (T.affineBodyInputGap_pos hT u e) ((T.affineBodyEndRadii hT u e.succ).output_pos)

theorem affineBodyCompression_eq (u : Body) (e : Fin T.edges) :
    let R := T.affineBodyEndRadii hT u
    let L := (R (T.parent e)).input (T.slot e) * T.affineBodyBaseInputWidth hT u e.succ
    let B := T.affineBodyInputGap hT u e * (R e.succ).output
    T.affineBodyCompression hT u e = L / (L + B) := by
  unfold affineBodyCompression compressionNumerator compressionDenominatorTerm
  rfl

theorem affineBodyCompression_mem_Ioo (u : Body) (e : Fin T.edges) :
    T.affineBodyCompression hT u e ∈ Ioo 0 1 := by
  have hL := T.compressionNumerator_pos hT u e
  have hB := T.compressionDenominatorTerm_pos hT u e
  exact ⟨div_pos hL (add_pos hL hB), (div_lt_one (add_pos hL hB)).mpr (lt_add_of_pos_right _ hB)⟩

theorem affineBodyCompression_contDiff (e : Fin T.edges) :
    ContDiff ℝ ∞ (fun u ↦ T.affineBodyCompression hT u e) := by
  have hρ := T.affineBodyEndRadii_input_contDiff hT (T.parent e) (T.slot e)
  have hM := T.affineBodyEndRadii_output_contDiff hT e.succ
  have hL : ContDiff ℝ ∞ (fun u ↦ T.compressionNumerator hT u e) :=
    hρ.mul (T.affineBodyBaseInputWidth_contDiff hT e.succ)
  have hB : ContDiff ℝ ∞ (fun u ↦ T.compressionDenominatorTerm hT u e) :=
    (T.affineBodyInputGap_contDiff hT e).mul hM
  exact hL.div (hL.add hB) fun u ↦
    (add_pos (T.compressionNumerator_pos hT u e) (T.compressionDenominatorTerm_pos hT u e)).ne'

/-- The signed coordinate change for the actual moving affine plumbing family. -/
def affineBodyCompressionChart : OpenPartialHomeomorph Param Param :=
  movingAffineCompressionPartialHomeomorph (T.affineBodyCompression hT)
    (T.affineBodyCompression_mem_Ioo hT) (T.affineBodyCompression_contDiff hT)

def affineBodyCompressedParameters : Param → Param :=
  compressMovingAffineSewingParameters (T.affineBodyCompression hT)

theorem affineBodyCompressionChart_apply (p : Param) :
    T.affineBodyCompressionChart hT p = T.affineBodyCompressedParameters hT p := by
  unfold affineBodyCompressionChart affineBodyCompressedParameters movingAffineCompressionPartialHomeomorph
  rfl

@[simp] theorem affineBodyCompressedParameters_body (p : Param) :
    (T.affineBodyCompressedParameters hT p).2 = p.2 := by
  unfold affineBodyCompressedParameters compressMovingAffineSewingParameters compressAffineSewingParameters
  rfl

theorem affineBodyCompressedParameters_contDiff :
    ContDiff ℝ ∞ (T.affineBodyCompressedParameters hT) :=
  compressMovingAffineSewingParameters_contDiff (T.affineBodyCompression hT)
    (T.affineBodyCompression_mem_Ioo hT) (T.affineBodyCompression_contDiff hT)

theorem affineBodyCompressedParameters_pos_iff (p : Param) (e : Fin T.edges) :
    0 < (T.affineBodyCompressedParameters hT p).1 e ↔ 0 < p.1 e :=
  compressMovingAffineSewingParameters_pos_iff (T.affineBodyCompression hT)
    (T.affineBodyCompression_mem_Ioo hT) p e

theorem affineBodyCompressedParameters_nonneg_iff (p : Param) (e : Fin T.edges) :
    0 ≤ (T.affineBodyCompressedParameters hT p).1 e ↔ 0 ≤ p.1 e :=
  compressMovingAffineSewingParameters_nonneg_iff (T.affineBodyCompression hT)
    (T.affineBodyCompression_mem_Ioo hT) p e

theorem affineBodyCompressedParameters_zero_iff (p : Param) (e : Fin T.edges) :
    (T.affineBodyCompressedParameters hT p).1 e = 0 ↔ p.1 e = 0 :=
  compressMovingAffineSewingParameters_zero_iff (T.affineBodyCompression hT)
    (T.affineBodyCompression_mem_Ioo hT) p e

theorem affineBodyCompressedParameters_positive (p : Param) (hp : SewingPositive p) :
    SewingPositive (T.affineBodyCompressedParameters hT p) :=
  fun e ↦ (T.affineBodyCompressedParameters_pos_iff hT p e).mpr (hp e)

theorem affineBodyCompressedParameters_inner_lt_outer (p : Param) (hp : SewingPositive p)
    (e : Fin T.edges) :
    let R := T.affineBodyEndRadii hT p.2
    let q := T.affineBodyCompressedParameters hT p
    (U p.2).edgeDilation (hU p.2) q.1 e * (R e.succ).output < (U p.2).affineEdgeOuterRadius (hU p.2) R e := by
  let q := T.affineBodyCompressedParameters hT p
  let R := T.affineBodyEndRadii hT p.2
  let ρ := (R (T.parent e)).input (T.slot e)
  let M := (R e.succ).output
  let g := T.affineBodyInputGap hT p.2 e
  let W₀ := T.affineBodyBaseInputWidth hT p.2 e.succ
  let W := (U p.2).assembledWidth (hU p.2) q.1 e.succ
  let a := T.affineBodyCompression hT p.2 e
  have hρ : 0 < ρ := (R (T.parent e)).input_pos (T.slot e)
  have hg : 0 < g := T.affineBodyInputGap_pos hT p.2 e
  have hM : 0 < M := (R e.succ).output_pos
  have hq := T.affineBodyCompressedParameters_positive hT p hp
  have hW : W₀ ≤ W := inputWidth_le_assembledWidth (U p.2) (hU p.2) q.1 (fun f ↦ (hq f).le) e.succ
  have hW₀ : 0 < W₀ := T.affineBodyBaseInputWidth_pos hT p.2 e.succ
  have hδ : 2 * oneNodeScale (q.1 e) < a := by
    change 2 * oneNodeScale (compressAffineSewingCoordinate a (p.1 e)) < a
    have ha := T.affineBodyCompression_mem_Ioo hT p.2 e
    rw [oneNodeScale_compressAffineSewingCoordinate ha]
    nlinarith only [mul_lt_mul_of_pos_left (oneNodeScale_lt (p.1 e)) ha.1, ha.1]
  have ha : a * (g * M) < ρ * W₀ := by
    change ρ * W₀ / (ρ * W₀ + g * M) * (g * M) < ρ * W₀
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (add_pos (mul_pos hρ hW₀) (mul_pos hg hM))).mpr
    nlinarith only [mul_pos (mul_pos hρ hW₀) (mul_pos hρ hW₀)]
  change 2 * oneNodeScale (q.1 e) * g / (g + W) * M < ρ
  rw [div_mul_eq_mul_div, mul_assoc]
  apply (div_lt_iff₀ (add_pos hg (hW₀.trans_le hW))).mpr
  exact ((mul_lt_mul_of_pos_right hδ (mul_pos hg hM)).trans ha).trans_le
    (mul_le_mul_of_nonneg_left (hW.trans (le_add_of_nonneg_left hg.le)) hρ.le)

end JainFirst.NativeInterface.V2.DomainTree
