module

public import JainFirst.StripGluingRegularity
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Measure.Haar.Prod
import all JainFirst.StripGluingRegularity
import all JainFirst.StripGluingEquation
import all JainFirst.StripGluingLp

/-!
# Regularity of corrected strips

The completed weak equation gives the classical equation once the existing boundary
bootstrap supplies smoothness. The boundary traces needed by that bootstrap follow
from membership in the two fixed planes and from reflections fixing those planes.

Energy is treated separately in `GluingNativeResidual`. On an infinite strip an
unweighted `W¹ᵖ` bound with `p > 2` does not give an `L²` derivative. The native
energy theorem uses the actual pinned growing weight and the pulled-back two-form.
-/

public noncomputable section

open Function Filter MeasureTheory Set TauCeti
open TauCeti.StripSobolev
open scoped ENNReal ContDiff Topology

namespace JainFirst.StripGluing

set_option backward.isDefEq.respectTransparency false

local notation "S" => Set.prod (Set.univ : Set ℝ) (Icc (0 : ℝ) 1)
local notation "O" => Set.prod (Set.univ : Set ℝ) (Ioo (0 : ℝ) 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F₀ F₁ : Submodule ℝ V}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The genuine weak derivative of a corrected map agrees with its classical derivative
where the corrected map is `C¹`. This removes a classical-jet identification premise. -/
theorem stripWeakDerivative_ae_fderiv
    (hp : 2 < p) (hpt : p ≠ ⊤) {w : ℝ × ℝ → V}
    (hw : ContDiffOn ℝ 1 w S) (x : Sobolev.W1p F₀ F₁ p)
    (hu : ContDiffOn ℝ 1 (fun z ↦ w z + planeRepresentativeL F₀ F₁ p x z) O) :
    stripWeakDerivative w x =ᵐ[stripMeasure]
      fderiv ℝ (fun z ↦ w z + planeRepresentativeL F₀ F₁ p x z) := by
  have hO : IsOpen (O : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hweak := hasWeakFDerivOn_stripCorrection hp hpt hw x
  have hderiv := hweak.ae_eq_fderiv
    ((hu.continuousOn_fderiv_of_isOpen hO le_rfl).locallyIntegrableOn hO.measurableSet)
    (fun z hz ↦ (hu.differentiableOn one_ne_zero z hz).differentiableAt (hO.mem_nhds hz))
  change stripWeakDerivative w x =ᵐ[volume.restrict O]
    fderiv ℝ (fun z ↦ w z + planeRepresentativeL F₀ F₁ p x z) at hderiv
  have hmeasure : stripMeasure = volume.restrict O := stripMeasure_eq_openBand
  rwa [← hmeasure] at hderiv

/-- A smooth corrected weak solution solves the full classical equation at every
interior point. The equality of weak and classical derivatives is proved here. -/
theorem coordinateOperator_eq_zero_of_weakEquation
    (hp : 2 < p) (hpt : p ≠ ⊤)
    {A : ℝ × ℝ → V → V →L[ℝ] V} {G : ℝ × ℝ → V → V}
    {w : ℝ × ℝ → V} (hw : ContDiffOn ℝ 1 w S)
    (hA : Continuous (uncurry A)) (hG : Continuous (uncurry G))
    (x : Sobolev.W1p F₀ F₁ p)
    (hu : ContDiffOn ℝ 1 (fun z ↦ w z + planeRepresentativeL F₀ F₁ p x z) O)
    (heq : ∀ᵐ z ∂stripMeasure, stripWeakDerivative w x z (1, 0) +
      A z (w z + planeRepresentativeL F₀ F₁ p x z) (stripWeakDerivative w x z (0, 1)) +
      G z (w z + planeRepresentativeL F₀ F₁ p x z) = 0) :
    ∀ z ∈ O, coordinateOperator A G
      (fun z ↦ w z + planeRepresentativeL F₀ F₁ p x z) z = 0 := by
  let u := fun z ↦ w z + planeRepresentativeL F₀ F₁ p x z
  have hO : IsOpen (O : Set (ℝ × ℝ)) := isOpen_univ.prod isOpen_Ioo
  have hd := hu.continuousOn_fderiv_of_isOpen hO le_rfl
  have hAc : ContinuousOn (fun z ↦ A z (u z)) O :=
    hA.comp_continuousOn (continuousOn_id.prodMk hu.continuousOn)
  have hGc : ContinuousOn (fun z ↦ G z (u z)) O :=
    hG.comp_continuousOn (continuousOn_id.prodMk hu.continuousOn)
  have hc : ContinuousOn (coordinateOperator A G u) O :=
    ((hd.clm_apply continuousOn_const).add
      (hAc.clm_apply (hd.clm_apply continuousOn_const))).add hGc
  have hae : coordinateOperator A G u =ᵐ[stripMeasure] 0 := by
    filter_upwards [heq, stripWeakDerivative_ae_fderiv hp hpt hw x hu] with z hz hd
    simpa only [coordinateOperator, hd, Pi.zero_apply] using hz
  rw [stripMeasure_eq_openBand] at hae
  exact Measure.eqOn_open_of_ae_eq hae hO hc continuousOn_const

/-- Boundary-plane traces give all trace hypotheses for the two-sided weak bootstrap.
Smoothness is concluded on the real closed strip, including both Lagrangian sides. -/
theorem contDiffOn_realStrip_of_weakEquation
    (hp : 2 < p) (hpt : p ≠ ⊤)
    {A : ℝ × ℝ → V → V →L[ℝ] V} {G : ℝ × ℝ → V → V}
    {w : ℝ × ℝ → V} (hw : ContDiff ℝ ∞ w)
    (hA : ContDiff ℝ ∞ (uncurry A)) (hG : ContDiff ℝ ∞ (uncurry G))
    (hF₀ : IsClosed (F₀ : Set V)) (hF₁ : IsClosed (F₁ : Set V))
    (hw₀ : ∀ s, w (s, 0) ∈ F₀) (hw₁ : ∀ s, w (s, 1) ∈ F₁)
    (R₀ R₁ : V ≃ₗᵢ[ℝ] V) (hR₀ : Involutive R₀) (hR₁ : Involutive R₁)
    (hfix₀ : ∀ y ∈ F₀, R₀ y = y) (hfix₁ : ∀ y ∈ F₁, R₁ y = y)
    (hadapted₀ : ∀ s y, y ∈ F₀ → ∀ v, R₀ (A (s, 0) y v) = -A (s, 0) y (R₀ v))
    (hadapted₁ : ∀ s y, y ∈ F₁ → ∀ v, R₁ (A (s, 1) y v) = -A (s, 1) y (R₁ v))
    (x : Sobolev.W1p F₀ F₁ p)
    (hA2 : ∀ z ∈ S, let y := w z + planeRepresentativeL F₀ F₁ p x z;
      A z y * A z y = -1)
    (heq : ∀ᵐ z ∂stripMeasure, stripWeakDerivative w x z (1, 0) +
      A z (w z + planeRepresentativeL F₀ F₁ p x z) (stripWeakDerivative w x z (0, 1)) +
      G z (w z + planeRepresentativeL F₀ F₁ p x z) = 0) :
    ContDiffOn ℝ ∞ (fun z ↦ w z + planeRepresentativeL F₀ F₁ p x z) S := by
  have hb := add_planeRepresentativeL_boundary F₀ F₁ p hp hpt hF₀ hF₁ hw₀ hw₁ x
  have hreg := contDiffOn_closedStrip_of_weakEquation hp hpt hw hA hG x R₀ R₁ hR₀ hR₁
    (fun z hz ↦ hA2 _ ⟨mem_univ _, hz⟩)
    (fun s ↦ ⟨hfix₀ _ (hb.1 s), hfix₁ _ (hb.2 s)⟩)
    (fun s v ↦ ⟨hadapted₀ s _ (hb.1 s) v, hadapted₁ s _ (hb.2 s) v⟩) heq
  have hm : MapsTo Complex.equivRealProdCLM.symm S closedComplexStrip := by
    intro z hz
    change (Complex.equivRealProdCLM.symm z).im ∈ Icc 0 1
    simpa only [Complex.equivRealProdCLM_symm_apply_im] using hz.2
  simpa only [comp_def, ContinuousLinearEquiv.apply_symm_apply] using
    hreg.comp Complex.equivRealProdCLM.symm.contDiff.contDiffOn hm

end JainFirst.StripGluing
