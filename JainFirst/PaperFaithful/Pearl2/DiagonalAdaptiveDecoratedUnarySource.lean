module

public import JainFirst.J0MarkedSourceSlice
public import JainFirst.PaperFaithful.Pearl2.RegularityMarked
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary

/-! An interior decoration gives a source-only geometric coordinate for
the ordered unary domain, independent of the target map or critical labels. -/

public noncomputable section

open Complex Function Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

/-- A stable source with an ordered pair of boundary marks and one interior
decoration. Its normalization depends only on these source points. -/
structure DecoratedUnarySource where
  center : Complex.UnitDisc
  first : discBoundary
  second : discBoundary
  distinct : second ≠ first

namespace DecoratedUnarySource

def normalizingAut (u : DecoratedUnarySource) : DiscAutomorphism :=
  DiscAutomorphism.markedNormalization u.center u.first

theorem center_normalized (u : DecoratedUnarySource) : u.normalizingAut.toFun u.center = 0 :=
  DiscAutomorphism.markedNormalization_center u.center u.first

theorem first_normalized (u : DecoratedUnarySource) : u.normalizingAut.toFun u.first = 1 :=
  DiscAutomorphism.markedNormalization_mark u.center u.first

/-- The second mark after the source-only interior and boundary normalization. -/
def normalizedSecond (u : DecoratedUnarySource) : TriangleSecondMark :=
  ⟨⟨u.normalizingAut.toFun u.second, u.normalizingAut.boundary u.second.property⟩, by
    intro h
    have he : u.normalizingAut.toFun u.second = u.normalizingAut.toFun u.first :=
      (congrArg Subtype.val h).trans (FirstUnaryMorseBoundary.firstMark_value.trans u.first_normalized.symm)
    have hi := congrArg u.normalizingAut.invFun he
    rw [u.normalizingAut.inverse.1 (sphere_subset_closedBall u.second.property),
      u.normalizingAut.inverse.1 (sphere_subset_closedBall u.first.property)] at hi
    exact u.distinct (Subtype.ext hi)⟩

def parameter (u : DecoratedUnarySource) : ℝ :=
  (u.normalizedSecond.val : ℂ).im / (1 - (u.normalizedSecond.val : ℂ).re)

/-- Transporting all three points by a genuine source automorphism leaves
the normalized second mark unchanged. -/
theorem normalizedSecond_transport (f : DiscAutomorphism) (u v : DecoratedUnarySource)
    (hC : f.toFun u.center = v.center) (h₁ : f.toFun u.first = v.first) (h₂ : f.toFun u.second = v.second) :
    u.normalizedSecond = v.normalizedSecond := by
  have hc' : (f.trans v.normalizingAut).toFun u.center = 0 := by
    change v.normalizingAut.toFun (f.toFun u.center) = 0
    rw [hC, v.center_normalized]
  have h₁' : (f.trans v.normalizingAut).toFun u.first = 1 := by
    change v.normalizingAut.toFun (f.toFun u.first) = 1
    rw [h₁, v.first_normalized]
  have h := DiscAutomorphism.eqOn_of_same_normalization u.normalizingAut (f.trans v.normalizingAut)
    u.center u.first u.center_normalized hc' u.first_normalized h₁'
  apply Subtype.ext
  apply Subtype.ext
  change u.normalizingAut.toFun u.second = v.normalizingAut.toFun v.second
  exact (h (sphere_subset_closedBall u.second.property)).trans (congrArg v.normalizingAut.toFun h₂)

theorem parameter_transport (f : DiscAutomorphism) (u v : DecoratedUnarySource)
    (hC : f.toFun u.center = v.center) (h₁ : f.toFun u.first = v.first) (h₂ : f.toFun u.second = v.second) :
    u.parameter = v.parameter := by
  rw [parameter, parameter, normalizedSecond_transport f u v hC h₁ h₂]

/-- The ambient finite-dimensional source formula, prior to taking the
physical quotient by automorphisms. -/
def parameterFormula (p : ℂ × ℂ × ℂ) : ℝ :=
  (DiscAutomorphism.markedNormalizationFormula p).im /
    (1 - (DiscAutomorphism.markedNormalizationFormula p).re)

theorem parameterFormula_eq (u : DecoratedUnarySource) :
    parameterFormula ((u.center : ℂ), (u.first : ℂ), (u.second : ℂ)) = u.parameter := by
  unfold parameterFormula
  rw [DiscAutomorphism.markedNormalizationFormula_eq]
  rfl

theorem parameterFormula_smooth :
    ContDiffOn ℝ ∞ parameterFormula
      ({p : ℂ × ℂ × ℂ | p.2.2 ≠ p.2.1} ∩
      (ball (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1)) := by
  let S : Set (ℂ × ℂ × ℂ) := {p | p.2.2 ≠ p.2.1} ∩
    (ball (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1 ×ˢ sphere (0 : ℂ) 1)
  have hN : ContDiffOn ℝ ∞ DiscAutomorphism.markedNormalizationFormula S :=
    DiscAutomorphism.contDiffOn_markedNormalizationFormula.mono
      (fun _ h ↦ ⟨h.2.1, h.2.2.1, sphere_subset_closedBall h.2.2.2⟩)
  apply (Complex.imCLM.contDiff.comp_contDiffOn hN).div
    (contDiffOn_const.sub (Complex.reCLM.contDiff.comp_contDiffOn hN))
  rintro ⟨a, b, c⟩ h
  have h' : (a, b, c) ∈ S := h
  let u : DecoratedUnarySource :=
    ⟨Complex.UnitDisc.mk a (mem_ball_zero_iff.1 h'.2.1), ⟨b, h'.2.2.1⟩, ⟨c, h'.2.2.2⟩,
      fun he ↦ h'.1 (congrArg Subtype.val he)⟩
  change 1 - (DiscAutomorphism.markedNormalizationFormula ((u.center : ℂ), (u.first : ℂ), (u.second : ℂ))).re ≠ 0
  rw [DiscAutomorphism.markedNormalizationFormula_eq]
  intro he
  have hr : (u.normalizedSecond.val : ℂ).re = 1 := (sub_eq_zero.mp he).symm
  let w : Circle := u.normalizedSecond.val
  have hNorm := Complex.normSq_eq_norm_sq (w : ℂ)
  rw [w.norm_coe, Complex.normSq_apply, ← pow_two, ← pow_two, one_pow, hr] at hNorm
  have hi : (w : ℂ).im = 0 := sq_eq_zero_iff.1 (by linarith only [hNorm])
  have hw : w = (1 : Circle) := Circle.ext (Complex.ext hr hi)
  apply u.normalizedSecond.property
  exact hw.trans (Subtype.ext FirstUnaryMorseBoundary.firstMark_value).symm

end DecoratedUnarySource

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
