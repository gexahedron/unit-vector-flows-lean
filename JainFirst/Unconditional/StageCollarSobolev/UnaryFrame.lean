module

public import JainFirst.Floer.UnaryStripTransport
public import JainFirst.Floer.UnaryStripPerturbations
public import JainFirst.Floer.PolygonCalculus
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The exact full unary strip chart, rather than a replacement
coordinate map, transports the genuine real source frame. Its inverse
differential reads off the two physical directions even at the
boundary edges. The following raw-jet identity uses derivatives
within the same punctured compactified source. -/

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace JainFirst.Unconditional.StageCollarSobolev

open Floer Floer.UnaryStrip

set_option autoImplicit false
set_option Elab.async false

private theorem retained_closedStrip_uniqueDiffOn : UniqueDiffOn ℝ closedStrip := by
  rw [show closedStrip = (univ : Set ℝ) ×ˢ Icc 0 1 by ext p; simp]
  apply uniqueDiffOn_convex (convex_univ.prod (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1))
  refine ⟨(0, 1 / 2), ?_⟩
  rw [interior_prod_eq, interior_univ, interior_Icc]
  exact ⟨mem_univ _, by norm_num⟩

/-- The actual inverse differential is a left inverse on the
completed strip's two original source directions, including at the
physical edges. -/
theorem unaryFullChart_differential_leftInverse (d : PolygonDomain 1)
    {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    Function.LeftInverse (fderiv ℝ (unaryStripCoordinate d) (unaryFullStripChart d p))
      (fderivWithin ℝ (unaryFullStripChart d) closedStrip p) := by
  let f := unaryFullStripChart d
  let g := unaryStripCoordinate d
  have hmem : f p ∈ d.surface := (unaryFullStripChart_bijOn d).mapsTo hp
  have hF := ((unaryFullStripChart_contDiffOn d p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hG := ((unaryStripCoordinate_contDiffAt d hmem).differentiableAt (by simp)).hasFDerivAt
  have hEq : EqOn (g ∘ f) id closedStrip := fun _ hq ↦ unaryStripCoordinate_chart d hq
  have hc := (hG.comp_hasFDerivWithinAt p hF).congr' hEq.symm hp
  have h := hc.fderivWithin (retained_closedStrip_uniqueDiffOn p hp)
  rw [fderivWithin_id (retained_closedStrip_uniqueDiffOn p hp)] at h
  intro v
  exact (congrArg (fun A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) ↦ A v) h).symm

/-- Genuine original source differential, written on the punctured
closed unary polygon. The two basis vectors of this map are the
physical strip directions, without scalar substitution. -/
def originalUnarySourceFrame (d : PolygonDomain 1) (z : ℂ) : (ℝ × ℝ) →L[ℝ] ℂ :=
  fderivWithin ℝ (unaryFullStripChart d) closedStrip (unaryStripCoordinate d z)

theorem originalUnarySourceFrame_pullback (d : PolygonDomain 1) {p : ℝ × ℝ}
    (hp : p ∈ closedStrip) :
    originalUnarySourceFrame d (unaryFullStripChart d p) =
      fderivWithin ℝ (unaryFullStripChart d) closedStrip p := by
  rw [originalUnarySourceFrame, unaryStripCoordinate_chart d hp]

theorem originalUnarySourceFrame_bijective (d : PolygonDomain 1) {z : ℂ}
    (hz : z ∈ d.surface) : Function.Bijective (originalUnarySourceFrame d z) := by
  obtain ⟨p,hp,rfl⟩ := (unaryFullStripChart_bijOn d).surjOn hz
  rw [originalUnarySourceFrame_pullback d hp]
  have hi := (unaryFullChart_differential_leftInverse d hp).injective
  have hdim : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Pulling an actual smooth coefficient field to the real strip
preserves the literal derivative on each original physical vector.
In particular this applies simultaneously to (1,0) and (0,1). -/
theorem originalUnarySourceFrame_rawJet (d : PolygonDomain 1) {ξ : ℂ → V}
    (hξ : ContDiffOn ℝ ∞ ξ d.surface) {p : ℝ × ℝ} (hp : p ∈ closedStrip)
    (v : ℝ × ℝ) :
    fderivWithin ℝ (ξ ∘ unaryFullStripChart d) closedStrip p v =
      fderivWithin ℝ ξ d.surface (unaryFullStripChart d p)
        (originalUnarySourceFrame d (unaryFullStripChart d p) v) := by
  let f := unaryFullStripChart d
  have hMap := (unaryFullStripChart_bijOn d).mapsTo
  have hT := (hξ (f p) (hMap hp)).differentiableWithinAt (by simp)
  have hF := (unaryFullStripChart_contDiffOn d p hp).differentiableWithinAt (by simp)
  have h := fderivWithin_comp p hT hF hMap (retained_closedStrip_uniqueDiffOn p hp)
  rw [originalUnarySourceFrame_pullback d hp]
  exact congrArg (fun A : (ℝ × ℝ) →L[ℝ] V ↦ A v) h

end JainFirst.Unconditional.StageCollarSobolev

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.originalUnarySourceFrame_bijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.originalUnarySourceFrame_bijective

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.originalUnarySourceFrame_rawJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.originalUnarySourceFrame_rawJet
