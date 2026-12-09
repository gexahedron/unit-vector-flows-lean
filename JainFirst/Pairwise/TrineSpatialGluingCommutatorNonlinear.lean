module

public import JainFirst.Pairwise.TrineHeightGluingNonlinearTube
public import JainFirst.Pairwise.TrineSpatialGluingCommutatorReadback

/-!
# The native centre symbol of an actual nonlinear splice tube

The coefficient below is the original completed spatial section's
centre coefficient. Its three local readbacks follow from the literal
physical tube and full displaced finite equation, with the same radius,
background, chart and aligned frames throughout.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => ℝ × ℝ
local notation "PairFeatures" => TrineSpatialFeatures × TrineSpatialFeatures × ℝ
local notation "Whole" => TrineGluingWholeFeatures
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Symbol" => Lp (Fibre × Fibre × Fibre →L[ℝ] Fibre) ∞ ν

local instance : ProperSpace Whole := FiniteDimensional.proper ℝ Whole
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {u : Strip D middle output} {v : Strip D input middle}
  {T : StripProductTransport (trineSpatialIndexedMap u.map)}
  {S : StripProductTransport (trineSpatialIndexedMap v.map)}
  {δ : ℝ} {L : TrineSpatialGluingComponent u T δ} {R : TrineSpatialGluingComponent v S δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre} {eL eR : Fibre ≃L[ℝ] Fibre}
  {N : TrineGluingMiddleCoefficientData u v T S ψ eL eR}
  {A : TrineGluingWholeCoefficientData L R ψ eL eR N}
  {r : ℝ} {W : Set PairFeatures} {rChart ℓ : ℝ}

local notation "G" => trineSpatialGluingWholePrincipal u.map v.map D ψ eL eR
local notation "F" => trineSpatialGluingWholeResidual u.map v.map D ψ eL eR
local notation "Φ" => compactChordSplice
  (trineGluingChordReadout u.map D ψ) (trineGluingChordReadout v.map D ψ) eL eR
local notation "q" => spatialSpliceMiddleFeature
  (trineSpatialResidualFeatureMap u.map T) (trineSpatialResidualFeatureMap v.map S) ℓ
local notation "b" => trineSpatialGluingWholeBackground u v T S L.background R.background ℓ
local notation "J" => chordSplicedFibreJacobian D hσ ψ L.tube R.tube eL eR ℓ
local notation "𝒥" => triangleProductStructure.chartPushforward ψ.toOpenPartialHomeomorph

namespace TrineGluingNonlinearTubeData

variable (C : TrineGluingNonlinearTubeData L R ψ B eL eR N A r W rChart ℓ)

/-- The literal native centre coefficient of this actual whole section. -/
@[expose] def coefficient : Symbol :=
  C.tube.spatialCentreJetCoefficient b A.domain A.domain_isOpen G F
    C.principal_smooth C.residual_smooth

/-- The native coefficient has the literal finite whole-model readback,
which is independent of the chosen proof of the physical tube data. -/
theorem coefficient_ae :
    ∀ᵐ z ∂ν, ∀ j : Fibre × Fibre × Fibre, C.coefficient z j =
      j.2.1 + G (b z,0) j.2.2 + fderiv ℝ (fun x : Fibre ↦ F (b z,x)) 0 j.1 :=
  C.tube.spatialCentreJetCoefficient_ae b A.domain A.domain_isOpen G F
    C.principal_smooth C.residual_smooth C.background_mem

/-- The native coefficient is the derivative of the actual physical
equation, including its full nonlinear residual derivative. -/
theorem coefficient_ae_eq_physical :
    ∀ᵐ z ∂ν, ∀ j : Fibre × Fibre × Fibre, C.coefficient z j =
      j.2.1 + C.tube.pairPrincipalInFrame D z 0 j.2.2 +
        fderiv ℝ (C.tube.pairZerothResidualInFrame D z) 0 j.1 :=
  C.tube.spatialCentreJetCoefficient_ae_eq_actual D b A.domain_isOpen G F
    C.principal_smooth C.residual_smooth C.background_mem C.coefficients_exact

/-- The longitudinal principal slot is exactly the identity. -/
theorem coefficient_ds : ∀ᵐ z ∂ν, ∀ x : Fibre, C.coefficient z (0,x,0) = x := by
  filter_upwards [C.coefficient_ae_eq_physical] with z hz x
  simpa only [_root_.map_zero,add_zero] using hz (0,x,0)

/-- The middle finite tuple reads the actual principal coefficient,
residual derivative and inverse-frame first jet on the growing patch. -/
theorem middleCentreModel (hℓ : 0 ≤ ℓ) (hW : IsOpen W)
    (hΦ : ContDiffOn ℝ ∞ Φ (W ×ˢ ball 0 r))
    (hChart : closedBall (0 : Fibre) rChart ⊆ ψ.target)
    (hRound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : Fibre) rChart, ∀ w : Fibre,
      chordFlowPulledStructure D hσ (ψ.symm y) t w =
        triangleProductStructure.toEndomorphism (ψ.symm y) w) :
    ∀ z ∈ spatialSpliceFramePatch ℓ 1 ∩ Floer.openStrip,
      compactSpliceCentreModel Φ 𝒥 (q z,fderivWithin ℝ q Floer.closedStrip z) =
        (C.tube.pairPrincipalInFrame D z 0,fderiv ℝ (C.tube.pairZerothResidualInFrame D z) 0,
          (J z).inverse,fderiv ℝ (fun w ↦ (J w).inverse) z) := by
  have hr : 0 < r := C.radius_eq ▸ C.tube.radius_pos
  apply JainFirst.Pairwise.TrineGluing.spatialSplice_middleCentreModel_eq_physical
    C.tube D hσ ψ triangleProductStructure Φ q J hℓ hW
    (contDiffOn_spatialSpliceMiddleFeature _ _ ℓ
      (contDiffOn_trineSpatialResidualFeatureMap u.map T u.smooth)
      (contDiffOn_trineSpatialResidualFeatureMap v.map S v.smooth))
    (by simpa only [C.radius_eq] using hΦ)
  intro z hz hs
  have h₀ := C.middle z hz hs 0 (mem_ball_self hr)
  refine ⟨h₀.1,?_,(C.frame_literal z hz hs).1,(C.frame_literal z hz hs).2⟩
  intro x hx
  have hx' : x ∈ ball (0 : Fibre) r := by simpa only [C.radius_eq] using hx
  obtain ⟨_hq,hEq,hBall,hTube,_hInv⟩ := C.middle z hz hs x hx'
  have hBall' : Φ (q z,x) ∈ closedBall (0 : Fibre) rChart := by
    rw [hEq]
    exact ball_subset_closedBall hBall
  refine ⟨hChart hBall',?_,fun w ↦ hRound z.2 hz _ hBall' w⟩
  rw [hEq]
  exact hTube

/-- All finite-model fields in the middle comparison are read from this
one native derivative, on the same actual physical tube. -/
theorem middle_symbol_readback (hℓ : 0 ≤ ℓ) (hW : IsOpen W)
    (hΦ : ContDiffOn ℝ ∞ Φ (W ×ˢ ball 0 r))
    (hChart : closedBall (0 : Fibre) rChart ⊆ ψ.target)
    (hRound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : Fibre) rChart, ∀ w : Fibre,
      chordFlowPulledStructure D hσ (ψ.symm y) t w =
        triangleProductStructure.toEndomorphism (ψ.symm y) w) :
    ∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch ℓ 1 →
      ∃ J₀ K₀ : Fibre →L[ℝ] Fibre,
        (∀ j : Fibre × Fibre × Fibre, C.coefficient z j = j.2.1+J₀ j.2.2+K₀ j.1) ∧
        compactSpliceCentreModel Φ 𝒥 (q z,fderivWithin ℝ q Floer.closedStrip z) =
          (J₀,K₀,(J z).inverse,fderiv ℝ (fun w ↦ (J w).inverse) z) := by
  filter_upwards [C.coefficient_ae_eq_physical,
    ae_restrict_mem ((isOpen_Ioo.preimage continuous_snd).measurableSet : MeasurableSet Floer.openStrip)]
    with z hz hzo hp
  exact ⟨_,_,hz,C.middleCentreModel hℓ hW hΦ hChart hRound z ⟨hp,hzo⟩⟩

/-- The two original physical raw symbols are exactly conjugate to the
native whole coefficient on its true exterior patches. -/
theorem raw_exterior_conjugacy (hℓ : 16 ≤ ℓ) (l r₀ : Symbol)
    (hl : ∀ᵐ z ∂ν, ∀ j : Fibre × Fibre × Fibre, l z j =
      j.2.1 + L.tube.pairPrincipalInFrame D z 0 j.2.2 +
        fderiv ℝ (L.tube.pairZerothResidualInFrame D z) 0 j.1)
    (hr : ∀ᵐ z ∂ν, ∀ j : Fibre × Fibre × Fibre, r₀ z j =
      j.2.1 + R.tube.pairPrincipalInFrame D z 0 j.2.2 +
        fderiv ℝ (R.tube.pairZerothResidualInFrame D z) 0 j.1)
    (hld : ∀ z ∈ Floer.openStrip, DifferentiableAt ℝ (L.tube.pairZerothResidualInFrame D z) 0)
    (hrd : ∀ z ∈ Floer.openStrip, DifferentiableAt ℝ (R.tube.pairZerothResidualInFrame D z) 0) :
    (∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch ℓ 0 → ∀ j : Fibre × Fibre × Fibre,
      C.coefficient z (eL.symm j.1,eL.symm j.2.1,eL.symm j.2.2) = eL.symm (l (z+(ℓ,0)) j)) ∧
    (∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch ℓ 2 → ∀ j : Fibre × Fibre × Fibre,
      C.coefficient z (eR.symm j.1,eR.symm j.2.1,eR.symm j.2.2) = eR.symm (r₀ (z+(-ℓ,0)) j)) :=
  JainFirst.Pairwise.TrineGluing.spatialSplice_rawSymbols_conjugate_on_exteriors D hσ ψ
    L.tube R.tube eL eR hℓ C.tube C.literal C.coefficient l r₀
    C.coefficient_ae_eq_physical hl hr hld hrd

end TrineGluingNonlinearTubeData
end JainFirst.Pairwise.TrineAmbient
