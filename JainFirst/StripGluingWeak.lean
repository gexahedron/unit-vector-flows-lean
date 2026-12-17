module

public import JainFirst.StripGluingEquation
public import TauCeti.Analysis.Sobolev.GraphStep.Basic
import TauCeti.MeasureTheory.Measure.Haar.Prod
import all JainFirst.StripGluingSobolev
import all JainFirst.StripGluingLp

/-!
# The weak derivative of completed strip jets

The boundary test-section completion consists of genuine weak first-order jets on the
open strip. This is proved using Tau Ceti's closed weak-derivative graph. In particular,
the continuous representative constructed in GLU3 has the completed longitudinal and
time derivatives as its weak derivatives. No smooth representative is assumed.

This identifies the weak equation needed by elliptic regularity. It does not assert
elliptic smoothness for arbitrary coefficients of `stripEquation`.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open TauCeti.StripSobolev
open scoped ENNReal Topology

namespace JainFirst.StripGluing.Sobolev

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Reconstruct a Fréchet derivative from the two derivative components of a strip jet. -/
def jetDerivativeL : (V × V × V) →L[ℝ] (ℝ × ℝ →L[ℝ] V) :=
  ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) V (ContinuousLinearMap.fst ℝ ℝ ℝ)).comp
    ((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)))) +
  ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) V (ContinuousLinearMap.snd ℝ ℝ ℝ)).comp
    ((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))))

/-- The reconstructed derivative acts by the expected sum of the two directional terms. -/
theorem jetDerivativeL_apply (q : V × V × V) (v : ℝ × ℝ) :
    jetDerivativeL q v = v.1 • q.2.1 + v.2 • q.2.2 := by
  simp [jetDerivativeL]

/-- Reconstruction agrees with the classical Fréchet derivative of every map. -/
theorem jetDerivativeL_jet (ξ : ℝ × ℝ → V) (z : ℝ × ℝ) :
    jetDerivativeL (jet ξ z) = fderiv ℝ ξ z := by
  apply ContinuousLinearMap.ext
  intro v
  rw [jetDerivativeL_apply, jet_apply]
  have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
  conv_rhs => rw [hv, map_add, map_smul, map_smul]

private def stripInterior : Opens (ℝ × ℝ) :=
  ⟨univ ×ˢ Ioo (0 : ℝ) 1, isOpen_univ.prod isOpen_Ioo⟩

private theorem stripInterior_measure :
    volume.restrict (stripInterior : Set (ℝ × ℝ)) = stripMeasure :=
  stripMeasure_eq_openBand.symm

variable [CompleteSpace V] (p : ℝ≥0∞) [Fact (1 ≤ p)]

private def openLp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] :
    Lp W p stripMeasure →L[ℝ] Lp W p (volume.restrict (stripInterior : Set (ℝ × ℝ))) :=
  (Lp.compMeasurePreservingₗᵢ ℝ id (show
    MeasurePreserving id (volume.restrict (stripInterior : Set (ℝ × ℝ))) stripMeasure from by
      rw [stripInterior_measure]
      exact MeasurePreserving.id _)).toContinuousLinearMap

private theorem openLp_ae {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (x : Lp W p stripMeasure) :
    openLp p x =ᵐ[volume.restrict (stripInterior : Set (ℝ × ℝ))] x :=
  Lp.coeFn_compMeasurePreserving x _

private def valueOpenL : Lp (V × V × V) p stripMeasure →L[ℝ]
    Lp V p (volume.restrict (stripInterior : Set (ℝ × ℝ))) :=
  ((ContinuousLinearMap.fst ℝ V (V × V)).compLpL p
    (volume.restrict (stripInterior : Set (ℝ × ℝ)))).comp (openLp p)

private def derivativeOpenL : Lp (V × V × V) p stripMeasure →L[ℝ]
    Lp (ℝ × ℝ →L[ℝ] V) p (volume.restrict (stripInterior : Set (ℝ × ℝ))) :=
  (jetDerivativeL.compLpL p (volume.restrict (stripInterior : Set (ℝ × ℝ)))).comp (openLp p)

omit [CompleteSpace V] in
private theorem valueOpenL_ae (x : Lp (V × V × V) p stripMeasure) :
    valueOpenL p x =ᵐ[volume.restrict (stripInterior : Set (ℝ × ℝ))] fun z ↦ (x z).1 := by
  filter_upwards [(ContinuousLinearMap.fst ℝ V (V × V)).coeFn_compLp (openLp p x),
    openLp_ae p x] with z hz he
  change ((ContinuousLinearMap.fst ℝ V (V × V)).compLp (openLp p x)) z = _
  rw [hz, he]
  rfl

omit [CompleteSpace V] in
private theorem derivativeOpenL_ae (x : Lp (V × V × V) p stripMeasure) :
    derivativeOpenL p x =ᵐ[volume.restrict (stripInterior : Set (ℝ × ℝ))]
      fun z ↦ jetDerivativeL (x z) := by
  filter_upwards [jetDerivativeL.coeFn_compLp (openLp p x), openLp_ae p x] with z hz he
  change (jetDerivativeL.compLp (openLp p x)) z = _
  rw [hz, he]

private def weakGraphL : Lp (V × V × V) p stripMeasure →L[ℝ]
    WeakDerivStepJetLp volume stripInterior p (Lp (V × V × V) p stripMeasure) V :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ _).prod (derivativeOpenL p))

private theorem weakGraph_mem_testJet (F₀ F₁ : Submodule ℝ V)
    (ξ : testSection F₀ F₁) :
    weakGraphL p (testJet F₀ F₁ p ξ) ∈
      weakDerivStepSubmodule volume stripInterior p (valueOpenL (V := V) p) := by
  rw [mem_weakDerivStepSubmodule_iff_hasWeakFDerivOn]
  change HasWeakFDerivOn volume stripInterior
    (valueOpenL p (testJet F₀ F₁ p ξ)) (derivativeOpenL p (testJet F₀ F₁ p ξ))
  have ht : testJet F₀ F₁ p ξ =ᵐ[volume.restrict (stripInterior : Set (ℝ × ℝ))]
      jet (ξ : ℝ × ℝ → V) := by
    rw [stripInterior_measure]
    exact testJet_ae F₀ F₁ p ξ
  have hv : valueOpenL p (testJet F₀ F₁ p ξ) =ᵐ[volume.restrict (stripInterior : Set (ℝ × ℝ))]
      ξ := by
    filter_upwards [valueOpenL_ae p (testJet F₀ F₁ p ξ), ht] with z hz he
    rw [hz, he, jet_apply]
  have hd : derivativeOpenL p (testJet F₀ F₁ p ξ) =ᵐ[volume.restrict (stripInterior : Set (ℝ × ℝ))]
      fderiv ℝ (ξ : ℝ × ℝ → V) := by
    filter_upwards [derivativeOpenL_ae p (testJet F₀ F₁ p ξ), ht] with z hz he
    rw [hz, he, jetDerivativeL_jet]
  exact (((contDiff_one_of_mem_testSection ξ.2).contDiffOn.hasWeakFDerivOn_fderiv
    (μ := volume) (Ω := stripInterior)).congr_ae hv.symm).congr_ae_deriv hd.symm

variable {p}

/-- Every completed boundary jet is the weak jet of its value on the open strip. The
completion does not introduce independent, unrelated derivative components. -/
theorem hasWeakFDerivOn_value (F₀ F₁ : Submodule ℝ V) (x : W1p F₀ F₁ p) :
    HasWeakFDerivOn volume
      ⟨univ ×ˢ Ioo (0 : ℝ) 1, isOpen_univ.prod isOpen_Ioo⟩
      (fun z ↦ (x.1 z).1) (fun z ↦ jetDerivativeL (x.1 z)) := by
  have hclosed : IsClosed {q : Lp (V × V × V) p stripMeasure |
      weakGraphL p q ∈ weakDerivStepSubmodule volume stripInterior p
        (valueOpenL (V := V) p)} :=
    (weakDerivStepSubmodule volume stripInterior p (valueOpenL (V := V) p)).isClosed.preimage
      (weakGraphL p).continuous
  have hmem := subset_of_isClosed F₀ F₁ p hclosed (by
    rintro _ ⟨ξ, rfl⟩
    exact weakGraph_mem_testJet p F₀ F₁ ξ) x.2
  have hw := (mem_weakDerivStepSubmodule_iff_hasWeakFDerivOn
    (valueOpenL (V := V) p) (weakGraphL p x.1)).1 hmem
  change HasWeakFDerivOn volume stripInterior (valueOpenL p x.1) (derivativeOpenL p x.1) at hw
  exact (hw.congr_ae (valueOpenL_ae p x.1)).congr_ae_deriv (derivativeOpenL_ae p x.1)

/-- The GLU3 continuous representative has exactly the weak derivative given by its
completed jet. This is an unconditional weak-regularity statement for `2 < p < ∞`. -/
theorem hasWeakFDerivOn_planeRepresentative (F₀ F₁ : Submodule ℝ V)
    (hp : 2 < p) (hpt : p ≠ ∞) (x : W1p F₀ F₁ p) :
    HasWeakFDerivOn volume
      ⟨univ ×ˢ Ioo (0 : ℝ) 1, isOpen_univ.prod isOpen_Ioo⟩
      (planeRepresentativeL F₀ F₁ p x) (fun z ↦ jetDerivativeL (x.1 z)) := by
  apply (hasWeakFDerivOn_value F₀ F₁ x).congr_ae
  change (fun z ↦ (x.1 z).1) =ᵐ[volume.restrict (stripInterior : Set (ℝ × ℝ))]
    planeRepresentativeL F₀ F₁ p x
  rw [stripInterior_measure]
  exact planeRepresentativeL_ae F₀ F₁ p hp hpt x

end JainFirst.StripGluing.Sobolev
