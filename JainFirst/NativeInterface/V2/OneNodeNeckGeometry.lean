module

public import JainFirst.NativeInterface.V2.OneNodeInheritedEnds
public import JainFirst.Floer.UnaryStripPerturbations
public import JainFirst.Floer.Cards.ClassInvariant3Log
import all JainFirst.Floer.Cards.ClassInvariant3Log
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.TriangleGauge
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
The centered Cayley coordinate gives the common neck of the first-input
two-triangle sewing. The child gauge expands the strip length by one real
translation and preserves the time differential. The external end collars
give quantitative room for a cutoff on the scale of the square root of the
sewing parameter.
-/

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer Floer.UnaryStrip Floer.StableStrip

set_option backward.isDefEq.respectTransparency false

/-- The inverse Cayley coordinate recentered at the first root input. -/
def oneNodeCayleyOffset : ℂ → ℂ := realOffset

theorem oneNodeChildGauge_offset (s : ℝ) (hs : 0 < s) {z : ℂ} (hz : z ∈ closedDisc)
    (h1 : z ≠ 1) :
    oneNodeCayleyOffset ((oneNodeChildGauge s hs).toFun z) = (s : ℂ) * oneNodeCayleyOffset z :=
  childGauge_realOffset s hs hz h1

/-- The two fixed marks of the child gauge determine the full neck strip. -/
def oneNodeNeckDomain : PolygonDomain 1 where
  angle i := normalizedTriangle.angle i.castSucc
  angle_nonneg i := normalizedTriangle.angle_nonneg i.castSucc
  angle_lt i := normalizedTriangle.angle_lt i.castSucc
  ordered := normalizedTriangle.ordered.comp Fin.strictMono_castSucc

theorem oneNodeNeckDomain_puncture (i : Fin 2) :
    oneNodeNeckDomain.puncture i = normalizedTriangle.puncture i.castSucc := by
  unfold oneNodeNeckDomain PolygonDomain.puncture
  rfl

private theorem oneNodeNeck_puncture_zero : oneNodeNeckDomain.puncture 0 = 1 :=
  (oneNodeNeckDomain_puncture 0).trans triangle_puncture_0

private theorem oneNodeNeck_puncture_one :
    oneNodeNeckDomain.puncture 1 = normalizedTriangle.puncture 1 :=
  oneNodeNeckDomain_puncture 1

theorem oneNodeTriangle_surface_subset_neck : normalizedTriangle.surface ⊆ oneNodeNeckDomain.surface := by
  intro z hz
  refine ⟨hz.1, ?_⟩
  rintro ⟨i, hi⟩
  exact hz.2 ⟨i.castSucc, (oneNodeNeckDomain_puncture i).symm.trans hi⟩

theorem oneNodeParent_surface_subset_neck {u : SewingParameters 1 0} (hu : SewingPositive u) :
    (oneNodeParentDomain u).surface ⊆ oneNodeNeckDomain.surface := by
  intro z hz
  apply oneNodeTriangle_surface_subset_neck
  refine ⟨hz.1, ?_⟩
  rintro ⟨i, hi⟩
  exact hz.2 ⟨rootParentFlag i, (root_puncture_into_parent u hu i).symm.trans hi⟩

theorem oneNodeChildGauge_fixes_neck_marks (s : ℝ) (hs : 0 < s) (i : Fin 2) :
    (oneNodeChildGauge s hs).toFun (oneNodeNeckDomain.puncture i) = oneNodeNeckDomain.puncture i := by
  fin_cases i
  · change (oneNodeChildGauge s hs).toFun (oneNodeNeckDomain.puncture 0) =
      oneNodeNeckDomain.puncture 0
    rw [oneNodeNeck_puncture_zero, childGauge_one]
  · change (oneNodeChildGauge s hs).toFun (oneNodeNeckDomain.puncture 1) =
      oneNodeNeckDomain.puncture 1
    rw [oneNodeNeck_puncture_one, triangle_puncture_1, childGauge_realCayley, sub_self, mul_zero, add_zero]

private theorem neck_surface_ne_one {z : ℂ} (hz : z ∈ oneNodeNeckDomain.surface) : z ≠ 1 := by
  intro h
  exact hz.2 ⟨0, oneNodeNeck_puncture_zero.trans h.symm⟩

private theorem neck_offset_ne_zero {z : ℂ} (hz : z ∈ oneNodeNeckDomain.surface) :
    oneNodeCayleyOffset z ≠ 0 := by
  intro h
  have hc : inverseCayley z = (a : ℂ) := sub_eq_zero.mp h
  apply hz.2
  refine ⟨1, ?_⟩
  rw [oneNodeNeck_puncture_one, triangle_puncture_1, realCayley, ← hc,
    cayley_inverseCayley (neck_surface_ne_one hz)]

/-- In logarithmic coordinates the sewing change is an exact real translation. -/
theorem oneNodeChildGauge_stripLog (s : ℝ) (hs : 0 < s) {z : ℂ}
    (hz : z ∈ oneNodeNeckDomain.surface) :
    stripLog (oneNodeCayleyOffset ((oneNodeChildGauge s hs).toFun z)) =
      stripLog (oneNodeCayleyOffset z) - (Real.log s : ℂ) / (Real.pi : ℂ) := by
  let w := oneNodeCayleyOffset z
  rw [oneNodeChildGauge_offset s hs hz.1 (neck_surface_ne_one hz)]
  change stripLog ((s : ℂ) * w) = stripLog w - (Real.log s : ℂ) / (Real.pi : ℂ)
  have hw : w ≠ 0 := neck_offset_ne_zero hz
  unfold Floer.stripLog
  rw [show -I * ((s : ℂ) * w) = (s : ℂ) * (-I * w) by ring,
    Complex.log_ofReal_mul hs (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hw)]
  rw [neg_add, add_div]
  ring

/-- The common transverse time on the neck. -/
def oneNodeNeckTime : ℂ → ℝ := unaryTime oneNodeNeckDomain

theorem oneNodeNeckTime_contDiffAt {z : ℂ} (hz : z ∈ oneNodeNeckDomain.surface) :
    ContDiffAt ℝ ∞ oneNodeNeckTime z :=
  unaryTime_contDiffAt oneNodeNeckDomain hz

theorem oneNodeNeckTime_differential_contDiffAt {z : ℂ} (hz : z ∈ oneNodeNeckDomain.surface) (v : ℂ) :
    ContDiffAt ℝ ∞ (fun w ↦ fderiv ℝ oneNodeNeckTime w v) z :=
  unaryTime_differential_contDiffAt oneNodeNeckDomain hz v

theorem oneNodeNeckTime_endChart (i : Fin 2) {q : ℝ × ℝ}
    (hq : q ∈ endHalfStrip (decide (i = 0))) :
    oneNodeNeckTime ((unaryEndChart oneNodeNeckDomain i).toFun q) = q.2 :=
  unaryTime_endChart oneNodeNeckDomain i hq

theorem oneNodeNeckTime_differential_endChart (i : Fin 2) {q : ℝ × ℝ}
    (hq : q ∈ endHalfStrip (decide (i = 0))) (v : ℝ × ℝ) :
    fderiv ℝ oneNodeNeckTime ((unaryEndChart oneNodeNeckDomain i).toFun q)
      (fderivWithin ℝ (unaryEndChart oneNodeNeckDomain i).toFun (endHalfStrip (decide (i = 0))) q v) = v.2 :=
  unaryTime_differential_endChart oneNodeNeckDomain i hq v

/-- The one-form `H(t,x) dt` of the common nodal strip in disc coordinates. -/
def oneNodeNeckForm {M : Type} (H : ℝ × M → ℝ) (z v : ℂ) (x : M) : ℝ :=
  fderiv ℝ oneNodeNeckTime z v * H (oneNodeNeckTime z, x)

/-- The actual common nodal one-form agrees under the child gauge, including
along the labelled sides of the closed disc. -/
theorem oneNodeNeckForm_childGauge {M : Type} (H : ℝ × M → ℝ) (s : ℝ) (hs : 0 < s)
    {z : ℂ} (hz : z ∈ oneNodeNeckDomain.surface) (v : ℂ) (x : M) :
    oneNodeNeckForm H ((oneNodeChildGauge s hs).toFun z)
      (fderivWithin ℝ (oneNodeChildGauge s hs).toFun closedDisc z v) x =
      oneNodeNeckForm H z v x := by
  unfold oneNodeNeckForm oneNodeNeckTime
  rw [unaryTime_differential_automorphism _ _ _ (oneNodeChildGauge_fixes_neck_marks s hs) hz v,
    unaryTime_automorphism _ _ _ (oneNodeChildGauge_fixes_neck_marks s hs) hz]

end JainFirst.NativeInterface.V2
