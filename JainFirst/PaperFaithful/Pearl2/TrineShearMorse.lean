module

public import JainFirst.PaperFaithful.Pearl2.TrineMorse
public import JainFirst.PaperFaithful.Pearl2.RegMorseIncidence
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Metric
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidence
import all JainFirst.PaperFaithful.Pearl2.MorseProjectiveTrineInverse

/-!
# One actual trine Morse model for pure flows and the disc incidence

The fixed shear makes the actual degree-one stable cell meet each classified
disc boundary. Pull that same sheared field onto the actual trine manifold.
The field is Morse--Smale with zero actual Morse boundary, and its complete
trajectory slices are smoothly identified with the constructed projective ones.
The minimum is the common actual first-evaluation point of the axial discs.

This supplies one literal geometric model for both computations. Native pearl
fibre realization and the coherent three-model product comparison remain separate.
-/

public noncomputable section

open Bundle Function Projectivization Set TauCeti
open JainFirst.Floer.V5.Morse3
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false

namespace Incidence

/-- CE03/LI02/AD04, adaptation. The actual sheared projective function is Morse. -/
theorem shearFunction_isMorse :
    IsMorse 𝓘(ℝ, Fin 3 → ℝ) (rp3Function ∘ shearDiffeomorph) :=
  isMorse_comp_models rp3_isMorse shearDiffeomorph

/-- CE03/LI02/AD04, adaptation. The same sheared field used by the actual disc
incidence is Morse--Smale, by transport of the proved projective flags. -/
theorem shearField_isMorseSmale : shearField_adapted.IsMorseSmale :=
  morseSmale_mpullback rp3SymmetricField_adapted rp3SymmetricField_isMorseSmale
    shearDiffeomorph

/-- LI02/AD04, adaptation. Its actual Morse boundary is zero for that same field. -/
theorem shearField_morseBoundary_zero :
    shearField_isMorseSmale.morseBoundary shearFunction_isMorse = 0 :=
  morseBoundary_pullback_zero rp3SymmetricField_adapted shearDiffeomorph
    rp3_isMorse rp3SymmetricField_isMorseSmale rp3SymmetricField_morseBoundary_zero

/-- CE03/LI02/AD04, adaptation. Whole actual sheared trajectory slices are
identified with the canonical actual slices, preserving their true normalization. -/
def shearMorseSliceEquiv (i z : Fin 4) :
    shearField_adapted.morseTrajectorySlice
        (shearDiffeomorph.symm (coordinateLine z))
        (shearDiffeomorph.symm (coordinateLine i)) ≃
      rp3SymmetricField_adapted.morseTrajectorySlice (coordinateLine z) (coordinateLine i) := by
  simpa only [shearDiffeomorph.apply_symm_apply] using
    morseSlicePullbackEquiv rp3SymmetricField_adapted shearDiffeomorph
      (shearDiffeomorph.symm (coordinateLine z)) (shearDiffeomorph.symm (coordinateLine i))

end Incidence

/-- CE01/LI02, construction-existence. The actual trine function using the
fixed shear chosen for the actual boundary-disc Morse incidence. -/
@[expose] def trineShearMorseFunction : TrineLevel → ℝ :=
  (rp3Function ∘ Incidence.shearDiffeomorph) ∘ projectiveTrineDiffeomorph.symm

/-- CE01/LI02, construction-existence. Its actual smooth trine field is the
pullback of that same actual sheared projective field. -/
@[expose] def trineShearMorseField (p : TrineLevel) : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p :=
  VectorField.mpullback 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ)
    projectiveTrineDiffeomorph.symm Incidence.shearField p

/-- CE03/LI02/AD04, adaptation. The actual trine field has the required exact
adapted normal forms for its literal actual trine Morse function. -/
theorem trineShearMorseField_adapted :
    IsAdaptedPseudoGradient trineShearMorseFunction trineShearMorseField :=
  adapted_mpullback Incidence.shearField_adapted projectiveTrineDiffeomorph.symm

/-- CE03/LI02/AD04, adaptation. That same actual trine function is Morse. -/
theorem trineShearMorseFunction_isMorse :
    IsMorse 𝓘(ℝ, Fin 3 → ℝ) trineShearMorseFunction :=
  isMorse_comp_models Incidence.shearFunction_isMorse projectiveTrineDiffeomorph.symm

/-- CE01/CE03/LI02, construction-existence. The literal actual trine field
used for both computations is a negative gradient for a proved smooth metric. -/
theorem trineShearMorseField_exists_metric :
    ∃ g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin 3 → ℝ) ∞ (Fin 3 → ℝ)
        (fun p : TrineLevel ↦ TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p),
      letI : RiemannianBundle (fun p : TrineLevel ↦ TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p) :=
        ⟨g.toRiemannianMetric⟩
      ∀ p, -Manifold.mgradient 𝓘(ℝ, Fin 3 → ℝ) trineShearMorseFunction p =
        trineShearMorseField p :=
  TauCeti.IsAdaptedPseudoGradient.exists_contMDiffRiemannianMetric_neg_mgradient_eq
    trineShearMorseFunction_isMorse.contMDiff trineShearMorseField_adapted

/-- CE03/LI02/AD04, adaptation. That same actual trine field is Morse--Smale. -/
theorem trineShearMorseField_isMorseSmale : trineShearMorseField_adapted.IsMorseSmale :=
  morseSmale_mpullback Incidence.shearField_adapted Incidence.shearField_isMorseSmale
    projectiveTrineDiffeomorph.symm

/-- LI02/AD04, adaptation. The actual trine Morse boundary of this very model
is zero, by actual counted smooth transport. -/
theorem trineShearMorseField_morseBoundary_zero :
    trineShearMorseField_isMorseSmale.morseBoundary trineShearMorseFunction_isMorse = 0 :=
  morseBoundary_pullback_zero Incidence.shearField_adapted projectiveTrineDiffeomorph.symm
    Incidence.shearFunction_isMorse Incidence.shearField_isMorseSmale
    Incidence.shearField_morseBoundary_zero

/-- CE01/LI02, construction-existence. The actual labelled critical points
of the same sheared trine model, with their projective coordinate definitions. -/
@[expose] def trineShearMorsePoint (k : Fin 4) : TrineLevel :=
  projectiveTrineDiffeomorph (Incidence.shearDiffeomorph.symm (coordinateLine k))

/-- CE01/LI02, construction-existence. The full actual smooth coordinates
of the same sheared trine Morse model. -/
@[expose] def trineShearCoordinates :
    TrineLevel ≃ₘ⟮𝓘(ℝ, Fin 3 → ℝ), 𝓘(ℝ, Fin 3 → ℝ)⟯ ℙ ℝ (Fin 4 → ℝ) :=
  projectiveTrineDiffeomorph.symm.trans Incidence.shearDiffeomorph

/-- CE03/LI02/AD04, adaptation. Each actual labelled trine critical point
has exactly the stated projective coordinate label. -/
theorem trineShearCoordinates_point (k : Fin 4) :
    trineShearCoordinates (trineShearMorsePoint k) = coordinateLine k := by
  simp [trineShearCoordinates, trineShearMorsePoint]

/-- CE03/LI02/AD04, adaptation. The constructed labels exhaust all critical
points of the very same actual trine function used by the disc incidence. -/
theorem trineShearMorseFunction_criticalPoints :
    criticalPoints 𝓘(ℝ, Fin 3 → ℝ) trineShearMorseFunction =
      range trineShearMorsePoint := by
  have heq : trineShearMorseFunction = rp3Function ∘ trineShearCoordinates := rfl
  rw [heq]
  ext p
  rw [(trineShearCoordinates.isLocalDiffeomorph p).mem_criticalPoints_comp_iff (by simp),
    rp3_criticalPoints]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, trineShearCoordinates.injective ((trineShearCoordinates_point k).trans hk)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, (trineShearCoordinates_point k).symm⟩

/-- CE03/LI02/AD04, adaptation. Every actual labelled point is critical for
the actual sheared trine Morse function. -/
theorem trineShearMorsePoint_critical (k : Fin 4) :
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) trineShearMorseFunction (trineShearMorsePoint k) = 0 := by
  apply mem_criticalPoints_iff_mfderiv_eq_zero.1
  rw [trineShearMorseFunction_criticalPoints]
  exact mem_range_self k

/-- CE03/LI02/AD04, adaptation. The full integer Morse degrees of the same
actual sheared trine generators are exactly zero, one, two and three. -/
theorem trineShearMorsePoint_index (k : Fin 4) :
    manifoldMorseIndex 𝓘(ℝ, Fin 3 → ℝ) trineShearMorseFunction
      (trineShearMorsePoint k) = k := by
  have hi := index_comp trineShearCoordinates (p := trineShearMorsePoint k)
    (rp3_isMorse.contMDiff.of_le (by simp) _)
    (by rw [trineShearCoordinates_point]; exact rp3_coordinateLine_critical k)
  rw [trineShearCoordinates_point] at hi
  exact hi.trans (rp3_index k)

/-- CE03/LI02/AD04, adaptation. The actual minimum is exactly the common
first-evaluation point used in all three actual boundary-disc incidence fibres. -/
theorem trineShearMorsePoint_zero : trineShearMorsePoint 0 = Incidence.axialBasePoint := by
  have hs : Incidence.shearDiffeomorph.symm (coordinateLine 0) = coordinateLine 0 :=
    (congrArg (fun p ↦ Incidence.shearDiffeomorph.symm p)
      (Incidence.shearDiffeomorph_coordinateLine 0 (by decide)).symm).trans
      (Incidence.shearDiffeomorph.symm_apply_apply _)
  have hbase : coordinateLine 0 = projectiveTrineDiffeomorph.symm Incidence.axialBasePoint :=
    Incidence.axialBasePoint_projective.symm
  rw [trineShearMorsePoint, hs]
  exact (congrArg (fun p ↦ projectiveTrineDiffeomorph p) hbase).trans
    (projectiveTrineDiffeomorph.apply_symm_apply _)

/-- CE03/LI02/AD04, adaptation. The complete actual trine trajectory slices
of the same sheared field are equivalent to the actual projective control slices. -/
def trineShearMorseSliceEquiv (i z : Fin 4) :
    trineShearMorseField_adapted.morseTrajectorySlice
        (trineShearMorsePoint z) (trineShearMorsePoint i) ≃
      rp3SymmetricField_adapted.morseTrajectorySlice (coordinateLine z) (coordinateLine i) := by
  let e : trineShearMorseField_adapted.morseTrajectorySlice
        (trineShearMorsePoint z) (trineShearMorsePoint i) ≃
      Incidence.shearField_adapted.morseTrajectorySlice
        (Incidence.shearDiffeomorph.symm (coordinateLine z))
        (Incidence.shearDiffeomorph.symm (coordinateLine i)) := by
    simpa only [trineShearMorsePoint, projectiveTrineDiffeomorph.symm_apply_apply] using
      morseSlicePullbackEquiv Incidence.shearField_adapted projectiveTrineDiffeomorph.symm
        (trineShearMorsePoint z) (trineShearMorsePoint i)
  exact e.trans (Incidence.shearMorseSliceEquiv i z)

/-- CE03/LI02/AD04, adaptation. The degree-one actual stable set of the
literal trine model is precisely the actual sheared cell used by disc incidence. -/
theorem trineShearMorse_stableOne_iff (p : TrineLevel) :
    p ∈ trineShearMorseField_adapted.flow.stableSet (trineShearMorsePoint 1) ↔
      Incidence.ShearStableOne (projectiveTrineDiffeomorph.symm p) := by
  have h := preimage_stable trineShearMorseField_adapted Incidence.shearField_adapted
    projectiveTrineDiffeomorph.symm
    (projectiveTrineDiffeomorph.symm.mfderiv_apply_mpullback (by simp) Incidence.shearField)
    (trineShearMorsePoint 1)
  rw [← h]
  simp only [trineShearMorsePoint, projectiveTrineDiffeomorph.symm_apply_apply,
    mem_preimage, Incidence.ShearStableOne]

end JainFirst.PaperFaithful.Pearl2
