module

public import JainFirst.Floer.AffineCompressedBodyParameters
import all JainFirst.Floer.AffineCompressedBodyParameters
import all JainFirst.Floer.AffineMovingSewingCompression
import all JainFirst.Floer.AffineSewingCompression
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.Floer.AffineTreeCenteredMargins
import all JainFirst.NativeInterface.V2.AffineTreeBodyCharts
import all JainFirst.NativeInterface.V2.AffineTreeBranchBounds
import all JainFirst.NativeInterface.V2.AffineTreeDilation
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-! Smooth signed affine compression for an actual family of separated end radii. -/

public noncomputable section

open Set
open scoped ContDiff

namespace JainFirst.NativeInterface.V2.DomainTree

open MarkedAffineSplice

variable {O : Type} (T : DomainTree O) (hT : T.Valid)

local notation "Body" => Fin T.bodyCount → ℝ
local notation "Param" => SewingParameters T.edges T.bodyCount
local notation "U" => (fun u : Body ↦ T.withComponentDomains (T.bodyDomains hT u))
local notation "hU" => (fun u : Body ↦ withComponentDomains_valid hT (T.bodyDomains hT u))

/-- An actual family of separated input radii and enclosing output radii. -/
abbrev AffineBodyRadii :=
  ∀ u : Body, (U u).AffineTreeEndRadii (hU u)

variable (R : T.AffineBodyRadii hT)

private def radiusTimesBaseWidth (u : Body) (e : Fin T.edges) : ℝ :=
  (R u (T.parent e)).input (T.slot e) * T.affineBodyBaseInputWidth hT u e.succ

private def gapTimesOutputRadius (u : Body) (e : Fin T.edges) : ℝ :=
  T.affineBodyInputGap hT u e * (R u e.succ).output

/-- The positive compression factor determined by the current radii and body widths. -/
def affineBodyCompressionWith (u : Body) (e : Fin T.edges) : ℝ :=
  T.radiusTimesBaseWidth hT R u e /
    (T.radiusTimesBaseWidth hT R u e + T.gapTimesOutputRadius hT R u e)

theorem affineBodyCompressionWith_eq (u : Body) (e : Fin T.edges) :
    let L := (R u (T.parent e)).input (T.slot e) * T.affineBodyBaseInputWidth hT u e.succ
    let B := T.affineBodyInputGap hT u e * (R u e.succ).output
    T.affineBodyCompressionWith hT R u e = L / (L + B) := by
  unfold affineBodyCompressionWith radiusTimesBaseWidth gapTimesOutputRadius
  rfl

private theorem radiusTimesBaseWidth_pos (u : Body) (e : Fin T.edges) :
    0 < T.radiusTimesBaseWidth hT R u e :=
  mul_pos ((R u (T.parent e)).input_pos (T.slot e)) (T.affineBodyBaseInputWidth_pos hT u e.succ)

private theorem gapTimesOutputRadius_pos (u : Body) (e : Fin T.edges) :
    0 < T.gapTimesOutputRadius hT R u e :=
  mul_pos (T.affineBodyInputGap_pos hT u e) (R u e.succ).output_pos

theorem affineBodyCompressionWith_mem_Ioo (u : Body) (e : Fin T.edges) :
    T.affineBodyCompressionWith hT R u e ∈ Ioo 0 1 := by
  have hL := T.radiusTimesBaseWidth_pos hT R u e
  have hB := T.gapTimesOutputRadius_pos hT R u e
  exact ⟨div_pos hL (add_pos hL hB), (div_lt_one (add_pos hL hB)).mpr (lt_add_of_pos_right _ hB)⟩

variable (hInput : ∀ (v : Fin (T.edges + 1)) (i : Fin (T.arity v)),
    ContDiff ℝ ∞ (fun u ↦ (R u v).input i))
  (hOutput : ∀ v : Fin (T.edges + 1), ContDiff ℝ ∞ (fun u ↦ (R u v).output))

include hInput hOutput in
theorem affineBodyCompressionWith_contDiff (e : Fin T.edges) :
    ContDiff ℝ ∞ (fun u ↦ T.affineBodyCompressionWith hT R u e) := by
  have hL : ContDiff ℝ ∞ (fun u ↦ T.radiusTimesBaseWidth hT R u e) :=
    (hInput (T.parent e) (T.slot e)).mul (T.affineBodyBaseInputWidth_contDiff hT e.succ)
  have hB : ContDiff ℝ ∞ (fun u ↦ T.gapTimesOutputRadius hT R u e) :=
    (T.affineBodyInputGap_contDiff hT e).mul (hOutput e.succ)
  exact hL.div (hL.add hB) fun u ↦ (add_pos (T.radiusTimesBaseWidth_pos hT R u e)
    (T.gapTimesOutputRadius_pos hT R u e)).ne'

def affineBodyCompressedParametersWith : Param → Param :=
  compressMovingAffineSewingParameters (T.affineBodyCompressionWith hT R)

def affineBodyCompressionChartWith : OpenPartialHomeomorph Param Param :=
  movingAffineCompressionPartialHomeomorph (T.affineBodyCompressionWith hT R)
    (T.affineBodyCompressionWith_mem_Ioo hT R) (T.affineBodyCompressionWith_contDiff hT R hInput hOutput)

theorem affineBodyCompressionChartWith_apply (p : Param) :
    T.affineBodyCompressionChartWith hT R hInput hOutput p = T.affineBodyCompressedParametersWith hT R p := by
  unfold affineBodyCompressionChartWith affineBodyCompressedParametersWith movingAffineCompressionPartialHomeomorph
  rfl

@[simp] theorem affineBodyCompressedParametersWith_body (p : Param) :
    (T.affineBodyCompressedParametersWith hT R p).2 = p.2 := by
  unfold affineBodyCompressedParametersWith compressMovingAffineSewingParameters compressAffineSewingParameters
  rfl

include hInput hOutput in
theorem affineBodyCompressedParametersWith_contDiff :
    ContDiff ℝ ∞ (T.affineBodyCompressedParametersWith hT R) :=
  compressMovingAffineSewingParameters_contDiff (T.affineBodyCompressionWith hT R)
    (T.affineBodyCompressionWith_mem_Ioo hT R) (T.affineBodyCompressionWith_contDiff hT R hInput hOutput)

theorem affineBodyCompressedParametersWith_pos_iff (p : Param) (e : Fin T.edges) :
    0 < (T.affineBodyCompressedParametersWith hT R p).1 e ↔ 0 < p.1 e :=
  compressMovingAffineSewingParameters_pos_iff _ (T.affineBodyCompressionWith_mem_Ioo hT R) p e

theorem affineBodyCompressedParametersWith_nonneg_iff (p : Param) (e : Fin T.edges) :
    0 ≤ (T.affineBodyCompressedParametersWith hT R p).1 e ↔ 0 ≤ p.1 e :=
  compressMovingAffineSewingParameters_nonneg_iff _ (T.affineBodyCompressionWith_mem_Ioo hT R) p e

theorem affineBodyCompressedParametersWith_zero_iff (p : Param) (e : Fin T.edges) :
    (T.affineBodyCompressedParametersWith hT R p).1 e = 0 ↔ p.1 e = 0 :=
  compressMovingAffineSewingParameters_zero_iff _ (T.affineBodyCompressionWith_mem_Ioo hT R) p e

theorem affineBodyCompressedParametersWith_positive (p : Param) (hp : SewingPositive p) :
    SewingPositive (T.affineBodyCompressedParametersWith hT R p) :=
  fun e ↦ (T.affineBodyCompressedParametersWith_pos_iff hT R p e).mpr (hp e)

theorem affineBodyCompressedParametersWith_inner_lt_outer (p : Param) (hp : SewingPositive p)
    (e : Fin T.edges) :
    let q := T.affineBodyCompressedParametersWith hT R p
    (U p.2).edgeDilation (hU p.2) q.1 e * (R p.2 e.succ).output <
      (U p.2).affineEdgeOuterRadius (hU p.2) (R p.2) e := by
  let q := T.affineBodyCompressedParametersWith hT R p
  let ρ := (R p.2 (T.parent e)).input (T.slot e)
  let M := (R p.2 e.succ).output
  let g := T.affineBodyInputGap hT p.2 e
  let W₀ := T.affineBodyBaseInputWidth hT p.2 e.succ
  let W := (U p.2).assembledWidth (hU p.2) q.1 e.succ
  let a := T.affineBodyCompressionWith hT R p.2 e
  have hρ : 0 < ρ := (R p.2 (T.parent e)).input_pos (T.slot e)
  have hg : 0 < g := T.affineBodyInputGap_pos hT p.2 e
  have hM : 0 < M := (R p.2 e.succ).output_pos
  have hq := T.affineBodyCompressedParametersWith_positive hT R p hp
  have hW : W₀ ≤ W := inputWidth_le_assembledWidth (U p.2) (hU p.2) q.1 (fun f ↦ (hq f).le) e.succ
  have hW₀ : 0 < W₀ := T.affineBodyBaseInputWidth_pos hT p.2 e.succ
  have hδ : 2 * oneNodeScale (q.1 e) < a := by
    change 2 * oneNodeScale (compressAffineSewingCoordinate a (p.1 e)) < a
    have ha := T.affineBodyCompressionWith_mem_Ioo hT R p.2 e
    rw [oneNodeScale_compressAffineSewingCoordinate ha]
    nlinarith only [mul_lt_mul_of_pos_left (oneNodeScale_lt (p.1 e)) ha.1,ha.1]
  have ha : a * (g * M) < ρ * W₀ := by
    change ρ * W₀ / (ρ * W₀ + g * M) * (g * M) < ρ * W₀
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (add_pos (mul_pos hρ hW₀) (mul_pos hg hM))).mpr
    nlinarith only [mul_pos (mul_pos hρ hW₀) (mul_pos hρ hW₀)]
  change 2 * oneNodeScale (q.1 e) * g / (g + W) * M < ρ
  rw [div_mul_eq_mul_div,mul_assoc]
  apply (div_lt_iff₀ (add_pos hg (hW₀.trans_le hW))).mpr
  exact ((mul_lt_mul_of_pos_right hδ (mul_pos hg hM)).trans ha).trans_le
    (mul_le_mul_of_nonneg_left (hW.trans (le_add_of_nonneg_left hg.le)) hρ.le)

/-- The same bound with the body read directly at the physical parameter. -/
theorem affineBodyCompressedParametersWith_inner_lt_outer_actual (p : Param) (hp : SewingPositive p)
    (e : Fin T.edges) :
    let q := T.affineBodyCompressedParametersWith hT R p
    (U q.2).edgeDilation (hU q.2) q.1 e * (R q.2 e.succ).output <
      (U q.2).affineEdgeOuterRadius (hU q.2) (R q.2) e := by
  let q := T.affineBodyCompressedParametersWith hT R p
  change (U q.2).edgeDilation (hU q.2) q.1 e * (R q.2 e.succ).output <
    (U q.2).affineEdgeOuterRadius (hU q.2) (R q.2) e
  have hBody : q.2 = p.2 := T.affineBodyCompressedParametersWith_body hT R p
  rw [hBody]
  exact T.affineBodyCompressedParametersWith_inner_lt_outer hT R p hp e

end JainFirst.NativeInterface.V2.DomainTree
