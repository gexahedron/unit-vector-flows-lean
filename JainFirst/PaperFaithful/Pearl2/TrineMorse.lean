module

public import JainFirst.PaperFaithful.Pearl2.MorseProjectiveTrineInverse
public import JainFirst.PaperFaithful.Pearl2.MorseProjectiveModel
public import JainFirst.PaperFaithful.Pearl2.MorseTransport
public import JainFirst.PaperFaithful.Pearl2.MorseProjectiveSmale
import all JainFirst.PaperFaithful.Pearl2.MorseProjectiveTrineInverse
import all JainFirst.Floer.V5.Cards.Morse3Projective
import all JainFirst.Floer.V5.Cards.Morse3Models

/-!
# The actual trine Morse model from the constructed projective geometry

The function, field, critical points and trajectory slices live on the actual
regular-level trine manifold. The constructed smooth diffeomorphism transports
the same symmetric adapted projective field, rather than an unrelated field
whose homology has the right dimension. No native empty-disc identification
or counted Morse product is inferred from this smooth transport.
-/

public noncomputable section

open Function Projectivization Set TauCeti
open JainFirst.Floer.V5.Morse3
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false

/-- CE01/LI02, construction-existence. The actual field on the actual trine,
obtained by smooth pullback of the constructed symmetric projective field. -/
@[expose] def trineSymmetricField (p : TrineLevel) : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p :=
  VectorField.mpullback 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ)
    projectiveTrineDiffeomorph.symm rp3SymmetricField p

/-- CE03/LI02, adaptation. The transported actual trine field is adapted to
the transported actual Morse function, with its precise local normal form. -/
theorem trineSymmetricField_adapted :
    IsAdaptedPseudoGradient trineProjectiveMorseFunction trineSymmetricField :=
  trineProjective_adapted_mpullback rp3SymmetricField_adapted

/-- CE03/LI02, adaptation. The actual transported trine function is Morse. -/
theorem trineProjectiveMorseFunction_isMorse :
    IsMorse 𝓘(ℝ, Fin 3 → ℝ) trineProjectiveMorseFunction :=
  isMorse_comp_models rp3_isMorse projectiveTrineDiffeomorph.symm

/-- CE03/LI02/AD04, adaptation. The same actual trine field is Morse--Smale,
by smooth transport of the proved projective flag transversality. -/
theorem trineSymmetricField_isMorseSmale : trineSymmetricField_adapted.IsMorseSmale :=
  morseSmale_mpullback rp3SymmetricField_adapted rp3SymmetricField_isMorseSmale
    projectiveTrineDiffeomorph.symm

/-- LI02/AD04, adaptation. The actual trine Morse boundary is zero, from
the exact counted projective slices and their complete smooth conjugacy. -/
theorem trineSymmetricField_morseBoundary_zero :
    trineSymmetricField_isMorseSmale.morseBoundary trineProjectiveMorseFunction_isMorse = 0 :=
  morseBoundary_pullback_zero rp3SymmetricField_adapted projectiveTrineDiffeomorph.symm
    rp3_isMorse rp3SymmetricField_isMorseSmale rp3SymmetricField_morseBoundary_zero

/-- CE01/LI02, construction-existence. The four actual trine critical points
are the smooth images of the four actual projective coordinate points. -/
@[expose] def trineMorseCriticalPoint (k : Fin 4) : TrineLevel :=
  projectiveTrineDiffeomorph (coordinateLine k)

private theorem trineMorseCriticalPoint_projective (k : Fin 4) :
    projectiveTrineDiffeomorph.symm (trineMorseCriticalPoint k) = coordinateLine k :=
  projectiveTrineDiffeomorph.symm_apply_apply _

/-- CE03/LI02, adaptation. These are all actual critical points of the actual
trine Morse function, before any generator or chain-level identification. -/
theorem trineProjectiveMorseFunction_criticalPoints :
    criticalPoints 𝓘(ℝ, Fin 3 → ℝ) trineProjectiveMorseFunction =
      range trineMorseCriticalPoint := by
  ext p
  change p ∈ criticalPoints 𝓘(ℝ, Fin 3 → ℝ)
    (rp3Function ∘ projectiveTrineDiffeomorph.symm) ↔ _
  have hloc := projectiveTrineDiffeomorph.symm.isLocalDiffeomorph p
  rw [hloc.mem_criticalPoints_comp_iff (by simp), rp3_criticalPoints]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    apply projectiveTrineDiffeomorph.symm.injective
    change projectiveTrineDiffeomorph.symm (trineMorseCriticalPoint k) =
      projectiveTrineDiffeomorph.symm p
    rwa [trineMorseCriticalPoint_projective]
  · rintro ⟨k, rfl⟩
    exact ⟨k, by simp [trineMorseCriticalPoint]⟩

/-- CE03/LI02, adaptation. The actual trine critical generators have indices
zero, one, two and three in the actual regular-level smooth structure. -/
theorem trineMorseCriticalPoint_index (k : Fin 4) :
    manifoldMorseIndex 𝓘(ℝ, Fin 3 → ℝ) trineProjectiveMorseFunction
      (trineMorseCriticalPoint k) = k := by
  have hc : mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ) rp3Function (coordinateLine k) = 0 := by
    apply mem_criticalPoints_iff_mfderiv_eq_zero.1
    rw [rp3_criticalPoints]
    exact mem_range_self k
  have he := index_comp projectiveTrineDiffeomorph.symm
    (p := trineMorseCriticalPoint k) (rp3_isMorse.contMDiff.of_le (by simp) _)
    (by rwa [trineMorseCriticalPoint_projective])
  exact he.trans (by rw [trineMorseCriticalPoint_projective]; exact rp3_index k)

/-- CE03/LI02/AD04, adaptation. The exhaustive equivalence of the actual trine
and projective trajectory slices preserves the full middle-level normalization.
It concerns the very same transported field used in the preceding declarations. -/
def trineMorseSliceEquiv (i z : Fin 4) :
    trineSymmetricField_adapted.morseTrajectorySlice
        (trineMorseCriticalPoint z) (trineMorseCriticalPoint i) ≃
      rp3SymmetricField_adapted.morseTrajectorySlice (coordinateLine z) (coordinateLine i) := by
  simpa only [trineMorseCriticalPoint, projectiveTrineDiffeomorph.symm_apply_apply] using
    morseSlicePullbackEquiv rp3SymmetricField_adapted projectiveTrineDiffeomorph.symm
      (trineMorseCriticalPoint z) (trineMorseCriticalPoint i)

end JainFirst.PaperFaithful.Pearl2
