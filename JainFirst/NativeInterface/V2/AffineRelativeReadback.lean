module

public import JainFirst.NativeInterface.V2.AffineIntervalFrames
public import JainFirst.NativeInterface.V2.AffineRecoveryIntervals
import all JainFirst.NativeInterface.V2.AffineIntervalFrames
import all JainFirst.NativeInterface.V2.AffineRecoveryIntervals
import all JainFirst.NativeInterface.V2.AffineRecoveryLandmarks
import all JainFirst.NativeInterface.V2.AffineNormalizedParentSmooth
import all JainFirst.NativeInterface.V2.AffineMovingWidths
import all JainFirst.NativeInterface.V2.AffineTreeWidths
import all JainFirst.NativeInterface.V2.AffineSpliceLimits
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.AffineBodyParent
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.NativeInterface.Coherence

/-!
Evaluate the target chart's span ratios inside actual source ancestor
frames. These expressions cancel the common root scales before any
division and agree with the actual positive recovery.
-/

open Function Set
open scoped ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2

open DomainTree MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

/-- Two actual labelled affine charts over the same parent arity. -/
structure AffineChartPair (O : Type) where
  source : DomainTree O
  target : DomainTree O
  source_valid : source.Valid
  target_valid : target.Valid
  arity_eq : source.sewnArity = target.sewnArity

namespace AffineChartPair

variable {O : Type} (C : AffineChartPair O)

abbrev SourceParameter := SewingParameters C.source.edges C.source.bodyCount
abbrev TargetParameter := SewingParameters C.target.edges C.target.bodyCount

@[expose] def symm : AffineChartPair O :=
  ⟨C.target,C.source,C.target_valid,C.source_valid,C.arity_eq.symm⟩

def parentAtTargetArity (p : C.SourceParameter) : Domain C.target.sewnArity :=
  C.arity_eq ▸ (C.source.affineNormalizedBodyParent C.source_valid p).val

private def index (i : Fin C.target.sewnArity) : Fin C.source.sewnArity := Fin.cast C.arity_eq.symm i

private theorem parent_finiteCoordinate (p : C.SourceParameter) (i : Fin C.target.sewnArity) :
    finiteCoordinate (C.parentAtTargetArity p) i =
      finiteCoordinate (C.source.affineNormalizedBodyParent C.source_valid p).val (C.index i) := by
  have h := heq_domain_cast C.arity_eq (C.source.affineNormalizedBodyParent C.source_valid p).val
  exact finiteCoordinate_eq_of_heq C.arity_eq.symm h.symm rfl

private def frame (v : Fin (C.target.edges+1)) :
    C.source.ExternalIntervalFrame C.source_valid
      (C.index (C.target.recoveryFirstIndex C.target_valid v))
      (C.index (C.target.recoveryWidthIndex C.target_valid v)) :=
  Classical.choice (C.source.externalIntervalFrame_nonempty C.source_valid _ _
    (C.target.recoveryFirstIndex_lt_width C.target_valid v))

private theorem index_mem_frame (v : Fin (C.target.edges+1)) (i : Fin C.target.sewnArity)
    (hi : i ∈ C.target.recoveryWidthInterval C.target_valid v) :
    C.index i ∈ Icc (C.index (C.target.recoveryFirstIndex C.target_valid v))
      (C.index (C.target.recoveryWidthIndex C.target_valid v)) :=
  ⟨hi.1, hi.2⟩

def relativeSpan (v : Fin (C.target.edges+1)) (i j : Fin C.target.sewnArity)
    (hi : i ∈ C.target.recoveryWidthInterval C.target_valid v)
    (hj : j ∈ C.target.recoveryWidthInterval C.target_valid v) (p : C.SourceParameter) : ℝ :=
  (C.frame v).span (C.index i) (C.index j) (C.index_mem_frame v i hi) (C.index_mem_frame v j hj) p

def outerSpan (v : Fin (C.target.edges+1)) (p : C.SourceParameter) : ℝ := (C.frame v).width p

def referenceWidth (v : Fin (C.target.edges+1)) : ℝ :=
  inputWidth (C.target.domain v) (arity_pos C.target_valid v)

theorem referenceWidth_pos (v : Fin (C.target.edges+1)) : 0 < C.referenceWidth v :=
  inputWidth_pos_of_stable _ (C.target_valid.1 v) _

def slope (v : Fin (C.target.edges+1)) (p : C.SourceParameter) : ℝ :=
  C.relativeSpan v (C.target.recoveryFirstIndex C.target_valid v) (C.target.recoveryLastIndex C.target_valid v)
    (C.target.recoveryFirstIndex_mem_widthInterval C.target_valid v)
    (C.target.recoveryLastIndex_mem_widthInterval C.target_valid v) p / C.referenceWidth v

def relativeWidth (v : Fin (C.target.edges+1)) (p : C.SourceParameter) : ℝ := C.outerSpan v p / C.slope v p

def relativeLocalCoordinate (v : Fin (C.target.edges+1)) (i : Fin (C.target.arity v)) (p : C.SourceParameter) : ℝ :=
  C.target.firstFiniteCoordinate C.target_valid v +
    C.relativeSpan v (C.target.recoveryFirstIndex C.target_valid v)
      (C.target.recoveryFlagIndex C.target_valid ⟨v,i⟩)
      (C.target.recoveryFirstIndex_mem_widthInterval C.target_valid v)
      (C.target.recoveryFlagIndex_mem_widthInterval C.target_valid v i) p / C.slope v p

private def childSpan (e : Fin C.target.edges) (p : C.SourceParameter) : ℝ :=
  C.relativeSpan (C.target.parent e)
    (C.target.recoveryFirstIndex C.target_valid e.succ)
    (C.target.recoveryLastIndex C.target_valid e.succ)
    (C.target.recoveryChildFirst_mem_widthInterval C.target_valid e)
    (C.target.recoveryChildLast_mem_widthInterval C.target_valid e) p

def relativeDilation (e : Fin C.target.edges) (p : C.SourceParameter) : ℝ :=
  (C.childSpan e p / C.referenceWidth e.succ) / C.slope (C.target.parent e) p

def relativeGap (e : Fin C.target.edges) (p : C.SourceParameter) : ℝ :=
  coordinateGap (fun i ↦ C.relativeLocalCoordinate (C.target.parent e) i p) (C.target.slot e)

def relativeSewingScale (e : Fin C.target.edges) (p : C.SourceParameter) : ℝ :=
  let g := C.relativeGap e p
  C.relativeDilation e p * (g + C.relativeWidth e.succ p) / (2*g)

private theorem parent_span_eq (v : Fin (C.target.edges+1)) (i j : Fin C.target.sewnArity)
    (hi : i ∈ C.target.recoveryWidthInterval C.target_valid v)
    (hj : j ∈ C.target.recoveryWidthInterval C.target_valid v) (p : C.SourceParameter) (hp : SewingPositive p) :
    finiteCoordinate (C.parentAtTargetArity p) j - finiteCoordinate (C.parentAtTargetArity p) i =
      (C.frame v).scale p * C.relativeSpan v i j hi hj p := by
  rw [C.parent_finiteCoordinate,C.parent_finiteCoordinate]
  exact (C.frame v).parent_span_eq p hp _ _ (C.index_mem_frame v i hi) (C.index_mem_frame v j hj)

private theorem recoveryComponentScale_eq_slope (v : Fin (C.target.edges+1)) (p : C.SourceParameter)
    (hp : SewingPositive p) :
    C.target.recoveryComponentScale C.target_valid (C.parentAtTargetArity p) v = (C.frame v).scale p * C.slope v p := by
  let a := C.target.recoveryFirstIndex C.target_valid v
  let b := C.target.recoveryLastIndex C.target_valid v
  let ha := C.target.recoveryFirstIndex_mem_widthInterval C.target_valid v
  let hb := C.target.recoveryLastIndex_mem_widthInterval C.target_valid v
  change (finiteCoordinate (C.parentAtTargetArity p) b - finiteCoordinate (C.parentAtTargetArity p) a) /
    C.referenceWidth v = (C.frame v).scale p * (C.relativeSpan v a b ha hb p / C.referenceWidth v)
  rw [C.parent_span_eq v a b ha hb p hp, mul_div_assoc]

theorem slope_pos_of_positive (v : Fin (C.target.edges+1)) (p : C.SourceParameter)
    (hp : SewingPositive p) : 0 < C.slope v p := by
  have h := C.target.recoveryComponentScale_pos C.target_valid (C.parentAtTargetArity p) v
  rw [C.recoveryComponentScale_eq_slope v p hp] at h
  exact pos_of_mul_pos_right h ((C.frame v).scale_pos p hp).le

theorem outerSpan_pos (v : Fin (C.target.edges+1)) (p : C.SourceParameter) (hp : ∀ e, 0 ≤ p.1 e) :
    0 < C.outerSpan v p := (C.frame v).width_pos p hp

theorem relativeWidth_eq (v : Fin (C.target.edges+1)) (p : C.SourceParameter) (hp : SewingPositive p) :
    C.target.recoveryFullWidth C.target_valid (C.parentAtTargetArity p) v = C.relativeWidth v p := by
  let a := C.target.recoveryFirstIndex C.target_valid v
  let b := C.target.recoveryWidthIndex C.target_valid v
  let ha := C.target.recoveryFirstIndex_mem_widthInterval C.target_valid v
  have hb : b ∈ C.target.recoveryWidthInterval C.target_valid v :=
    ⟨(C.target.recoveryFirstIndex_lt_width C.target_valid v).le,le_rfl⟩
  change (finiteCoordinate (C.parentAtTargetArity p) b - finiteCoordinate (C.parentAtTargetArity p) a) /
    C.target.recoveryComponentScale C.target_valid (C.parentAtTargetArity p) v = _
  rw [C.parent_span_eq v a b ha hb p hp,C.recoveryComponentScale_eq_slope v p hp]
  exact mul_div_mul_left _ _ ((C.frame v).scale_pos p hp).ne'

theorem relativeLocalCoordinate_eq (v : Fin (C.target.edges+1)) (i : Fin (C.target.arity v))
    (p : C.SourceParameter) (hp : SewingPositive p) :
    C.target.recoveryLocalCoordinate C.target_valid (C.parentAtTargetArity p) v i = C.relativeLocalCoordinate v i p := by
  let a := C.target.recoveryFirstIndex C.target_valid v
  let b := C.target.recoveryFlagIndex C.target_valid ⟨v,i⟩
  let ha := C.target.recoveryFirstIndex_mem_widthInterval C.target_valid v
  let hb := C.target.recoveryFlagIndex_mem_widthInterval C.target_valid v i
  let c := C.target.firstFiniteCoordinate C.target_valid v
  change c + (finiteCoordinate (C.parentAtTargetArity p) b - finiteCoordinate (C.parentAtTargetArity p) a) /
    C.target.recoveryComponentScale C.target_valid (C.parentAtTargetArity p) v = _
  rw [C.parent_span_eq v a b ha hb p hp,C.recoveryComponentScale_eq_slope v p hp]
  exact congrArg (c + ·) (mul_div_mul_left _ _ ((C.frame v).scale_pos p hp).ne')

theorem relativeDilation_eq (e : Fin C.target.edges) (p : C.SourceParameter) (hp : SewingPositive p) :
    C.target.recoveryEdgeDilation C.target_valid (C.parentAtTargetArity p) e = C.relativeDilation e p := by
  let v := C.target.parent e
  let a := C.target.recoveryFirstIndex C.target_valid e.succ
  let b := C.target.recoveryLastIndex C.target_valid e.succ
  let ha := C.target.recoveryChildFirst_mem_widthInterval C.target_valid e
  let hb := C.target.recoveryChildLast_mem_widthInterval C.target_valid e
  change ((finiteCoordinate (C.parentAtTargetArity p) b - finiteCoordinate (C.parentAtTargetArity p) a) /
    C.referenceWidth e.succ) / C.target.recoveryComponentScale C.target_valid (C.parentAtTargetArity p) v = _
  rw [C.parent_span_eq v a b ha hb p hp,C.recoveryComponentScale_eq_slope v p hp,mul_div_assoc]
  exact mul_div_mul_left _ _ ((C.frame v).scale_pos p hp).ne'

theorem relativeSewingScale_eq (e : Fin C.target.edges) (p : C.SourceParameter) (hp : SewingPositive p) :
    C.target.recoverySewingScale C.target_valid (C.parentAtTargetArity p) e = C.relativeSewingScale e p := by
  have hg : C.target.recoveryEdgeGap C.target_valid (C.parentAtTargetArity p) e = C.relativeGap e p := by
    unfold recoveryEdgeGap relativeGap
    exact congrArg (fun f ↦ coordinateGap f (C.target.slot e))
      (funext fun i ↦ C.relativeLocalCoordinate_eq (C.target.parent e) i p hp)
  unfold recoverySewingScale relativeSewingScale
  dsimp only
  rw [hg,C.relativeDilation_eq e p hp,C.relativeWidth_eq e.succ p hp]

/-- Positive signed source widths are the analytic domain of all
relative-frame positions. -/
def SourceWidthsPositive (p : C.SourceParameter) : Prop :=
  ∀ v, 0 < widthAtBody C.source C.source_valid v p

theorem sourceWidthsPositive_of_nonnegative (p : C.SourceParameter) (hp : ∀ e, 0 ≤ p.1 e) :
    C.SourceWidthsPositive p :=
  fun v ↦ C.source.movingAssembledWidth_pos C.source_valid
    (fun q : C.SourceParameter ↦ C.source.bodyDomains C.source_valid q.2) Prod.fst v p hp

private theorem contDiffAt_relativeSpan (v : Fin (C.target.edges+1)) (i j : Fin C.target.sewnArity)
    (hi : i ∈ C.target.recoveryWidthInterval C.target_valid v)
    (hj : j ∈ C.target.recoveryWidthInterval C.target_valid v) (p : C.SourceParameter)
    (hw : C.SourceWidthsPositive p) : ContDiffAt ℝ ∞ (C.relativeSpan v i j hi hj) p :=
  (C.frame v).contDiffAt_span _ _ _ _ p hw

theorem contDiffAt_outerSpan (v : Fin (C.target.edges+1)) (p : C.SourceParameter) (hw : C.SourceWidthsPositive p) :
    ContDiffAt ℝ ∞ (C.outerSpan v) p := (C.frame v).contDiffAt_width p hw

theorem contDiffAt_slope (v : Fin (C.target.edges+1)) (p : C.SourceParameter) (hw : C.SourceWidthsPositive p) :
    ContDiffAt ℝ ∞ (C.slope v) p :=
  (C.contDiffAt_relativeSpan v _ _ _ _ p hw).div_const _

theorem contDiffAt_relativeLocalCoordinate (v : Fin (C.target.edges+1)) (i : Fin (C.target.arity v))
    (p : C.SourceParameter) (hw : C.SourceWidthsPositive p) (hs : C.slope v p ≠ 0) :
    ContDiffAt ℝ ∞ (C.relativeLocalCoordinate v i) p :=
  contDiffAt_const.add ((C.contDiffAt_relativeSpan v _ _ _ _ p hw).fun_div (C.contDiffAt_slope v p hw) hs)

private theorem contDiffAt_relativeWidth (v : Fin (C.target.edges+1)) (p : C.SourceParameter)
    (hw : C.SourceWidthsPositive p) (hs : C.slope v p ≠ 0) : ContDiffAt ℝ ∞ (C.relativeWidth v) p :=
  (C.contDiffAt_outerSpan v p hw).fun_div (C.contDiffAt_slope v p hw) hs

private theorem contDiffAt_relativeDilation (e : Fin C.target.edges) (p : C.SourceParameter)
    (hw : C.SourceWidthsPositive p) (hs : C.slope (C.target.parent e) p ≠ 0) : ContDiffAt ℝ ∞ (C.relativeDilation e) p :=
  ((C.contDiffAt_relativeSpan _ _ _ _ _ p hw).div_const _).fun_div (C.contDiffAt_slope _ p hw) hs

theorem contDiffAt_relativeGap (e : Fin C.target.edges) (p : C.SourceParameter)
    (hw : C.SourceWidthsPositive p) (hs : C.slope (C.target.parent e) p ≠ 0) : ContDiffAt ℝ ∞ (C.relativeGap e) p := by
  by_cases h : (C.target.slot e).val+1 < C.target.arity (C.target.parent e)
  · let j : Fin (C.target.arity (C.target.parent e)) := ⟨(C.target.slot e).val+1,h⟩
    have hF : C.relativeGap e = fun q ↦ C.relativeLocalCoordinate (C.target.parent e) j q -
        C.relativeLocalCoordinate (C.target.parent e) (C.target.slot e) q := by
      funext q
      unfold relativeGap coordinateGap
      rw [dite_eq_left h]
    rw [hF]
    exact (C.contDiffAt_relativeLocalCoordinate (C.target.parent e) j p hw hs).sub
      (C.contDiffAt_relativeLocalCoordinate (C.target.parent e) (C.target.slot e) p hw hs)
  · have hF : C.relativeGap e = fun _ ↦ 1 := by
      funext q
      unfold relativeGap coordinateGap
      rw [dite_eq_right h]
    rw [hF]
    exact contDiffAt_const

theorem contDiffAt_relativeSewingScale (e : Fin C.target.edges) (p : C.SourceParameter)
    (hw : C.SourceWidthsPositive p) (hs : ∀ v, C.slope v p ≠ 0) (hg : C.relativeGap e p ≠ 0) :
    ContDiffAt ℝ ∞ (C.relativeSewingScale e) p := by
  have hG := C.contDiffAt_relativeGap e p hw (hs _)
  have hW := C.contDiffAt_relativeWidth e.succ p hw (hs _)
  have hD := C.contDiffAt_relativeDilation e p hw (hs _)
  exact (hD.mul (hG.add hW)).fun_div (contDiffAt_const.mul hG) (mul_ne_zero (by norm_num) hg)

end AffineChartPair

end JainFirst.NativeInterface.V2

