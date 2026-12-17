module

public import JainFirst.NativeInterface.V2.AffineHarmonicBlockThinAgreement
public import JainFirst.Floer.ConsecutiveBlockSeedGeometry
import all JainFirst.NativeInterface.V2.AffineHarmonicThinLocations
import all JainFirst.NativeInterface.V2.AffineHarmonicThinMasks
import all JainFirst.NativeInterface.V2.AffineHarmonicThinPullbacks
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatchGeometry
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatches
import all JainFirst.Floer.AffineHarmonicBodyParameters
import all JainFirst.Floer.ConsecutiveBlockBodySupport
import all JainFirst.NativeInterface.Coherence

/-! The interior addition vanishes on both sides of every actual harmonic thin locus. -/

public noncomputable section

open Complex Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M}
  (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (L a) (L b) → ZMod 2)
  (seed : ℕ) (η : ℂ → M → ℂ →L[ℝ] ℝ)
  (hη : ∀ w, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ η p.1 p.2 w))

local notation "Base" => blockFloerGeometry P J hJ degree
local notation "D" => blockSeedFloerGeometry seed η hη (Base)

set_option maxHeartbeats 2600000 in
/-- The full seeded Floer geometry obeys the exact thin predicate on the same atlas. -/
theorem blockSeedFloerGeometry_harmonicAtlas_thinAgreement :
    ∀ q b n m (C : SewingPatch O q b n m), C ∈ affineNormalizedCenteredAtlas O q b n m →
      ∀ p z, (p,z) ∈ C.thin → SewingPositive p →
        let Q := (D).polygonData m C.componentLabels (C.componentDomain p)
        (∀ w x, sewingPullback D C p z w x = oneForm Q z w x) ∧
          ((D).polygonData n C.parentLabels (C.parentDomain p)).complexStructure (C.embed p z) =
            Q.complexStructure z := by
  apply affineNormalizedCenteredAtlas_forall
  intro T hT v p z hz hp
  let C := T.affineNormalizedCenteredSewingPatch hT v
  let R := T.affineHarmonicBodyEndRadii hT
  let q := T.affineHarmonicBodyCompressedParameters hT p
  let ds := T.bodyDomains hT q.2
  let d := (C).componentDomain p
  let e := (C).parentDomain p
  let y := (C).embed p z
  have hMem : C ∈ affineNormalizedCenteredAtlas O T.edges T.bodyCount T.sewnArity (T.arity v) :=
    ⟨T,hT,v,rfl,rfl,rfl,rfl,HEq.rfl⟩
  have hBase := blockFloerGeometry_harmonicAtlas_thinAgreement P J hJ degree _ _ _ _ C hMem p z hz hp
  have hGeom := T.affineNormalizedCenteredSewingPatchWith_positive_geometry hT R v p hp
  have hzS : z ∈ d.surface := hGeom.2.2.1 hz.1
  have hyS : y ∈ e.surface := hGeom.2.2.2 hz.1
  obtain ⟨i,hv,hi⟩ := T.exists_affineNormalizedHarmonicThinNeck hT p hp v hz
  have hy0 (x : M) : blockSeedHamiltonian seed η e y x = 0 :=
    blockSeedHamiltonian_zero_of_unit_mask seed η e y x _
      (T.affineNormalizedHarmonicCollar_blockMask_eq_one hT p hp i hyS hi)
  have hDom (a : Fin (T.edges+1)) : ds a = (T.affineNormalizedCenteredSewingPatch hT a).componentDomain p := by
    rw [T.affineNormalizedCenteredSewingPatchWith_component hT R a p]
    unfold ds
    rw [T.affineBodyCompressedParametersWith_body hT R p]
  have hz0 (x : M) : blockSeedHamiltonian seed η d z x = 0 := by
    rcases hv with hv | hv
    · subst v
      have hCap := T.affineNormalizedHarmonicCollar_source_inputCap hT p hp i hz.1 hi
      have hs : z ∈ (ds (T.parent i)).surface := (hDom (T.parent i)).symm ▸ hzS
      have hM := blockMask_one_on_harmonicInput (ds (T.parent i)) (hT.1 (T.parent i)) (T.slot i) hs hCap
      change blockSeedHamiltonian seed η ((T.affineNormalizedCenteredSewingPatch hT (T.parent i)).componentDomain p) z x = 0
      rw [← hDom (T.parent i)]
      exact blockSeedHamiltonian_zero_of_unit_mask seed η _ z x _ hM
    · subst v
      have hOut := T.affineNormalizedHarmonicCollar_source_outputExterior hT p hp i hz.1 hi
      have hs : z ∈ (ds i.succ).surface := (hDom i.succ).symm ▸ hzS
      have hM := blockMask_one_on_harmonicOutput (ds i.succ) (hT.1 i.succ) hs hOut
      change blockSeedHamiltonian seed η ((T.affineNormalizedCenteredSewingPatch hT i.succ).componentDomain p) z x = 0
      rw [← hDom i.succ]
      exact blockSeedHamiltonian_zero_of_unit_mask seed η _ z x _ hM
  refine ⟨fun w x ↦ ?_,?_⟩
  · have h' := hBase.1 w x
    simp only [sewingPullback,oneForm,← PolygonData.hamiltonianForm_apply] at h' ⊢
    rw [blockSeedFloerGeometry_stable_form seed η hη (Base) (T.sewnArity_stable hT),
      blockSeedFloerGeometry_stable_form seed η hη (Base) (hT.1 v),hy0 x,hz0 x,add_zero,add_zero]
    exact h'
  · simpa only [blockSeedFloerGeometry_structure] using hBase.2

end JainFirst.NativeInterface.V2
