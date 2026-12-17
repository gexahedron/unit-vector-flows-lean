module

public import JainFirst.Floer.ConsecutiveBlockSeedFamilyCoherence
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatchGeometry
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatches
import all JainFirst.NativeInterface.V2.SignedSewingPositiveReadback
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.UnaryStripPerturbations

/-! Every parameter gives actual coherent data on the same realized harmonic atlas. -/

public noncomputable section

open Set Filter TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M}
  (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (L a) (L b) → ZMod 2)
  (η : ℕ → ℂ → M → ℂ →L[ℝ] ℝ)
  (hη : ∀ r v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ η r p.1 p.2 v))

local notation "Base" => blockFloerGeometry P J hJ degree
local notation "D" => blockSeedFamilyFloerGeometry η hη (Base)

set_option maxHeartbeats 2100000 in
theorem blockSeedFamilyFloerGeometry_harmonicAtlas_sewingCompatible :
    ∀ q b n m (C : SewingPatch O q b n m), C ∈ affineNormalizedCenteredAtlas O q b n m →
      SewingCompatible (D) C := by
  apply affineNormalizedCenteredAtlas_forall
  intro T hT v
  let C := T.affineNormalizedCenteredSewingPatch hT v
  let R := T.affineHarmonicBodyEndRadii hT
  have hMem : C ∈ affineNormalizedCenteredAtlas O T.edges T.bodyCount T.sewnArity (T.arity v) :=
    ⟨T,hT,v,rfl,rfl,rfl,rfl,HEq.rfl⟩
  refine sewingCompatible_of_positiveSignedGerms (D) C hJ ?_ ?_ ?_
    (blockSeedFamilyFloerGeometry_harmonicAtlas_thinAgreement P J hJ degree η hη _ _ _ _ C hMem)
  · rintro ⟨p,z⟩ ⟨hz,hp⟩
    obtain ⟨seq,hseq,hpos,_,hRegion⟩ := T.affineNormalizedCenteredSewingPatchWith_fixedBody_positive_sequence
      hT R ((harmonicCenteredRadiiProfile O).regular T hT) v p z hp hz
    exact ⟨fun k ↦ (seq k,z),hseq.prodMk_nhds tendsto_const_nhds,
      Eventually.of_forall fun k ↦ ⟨hRegion k,hpos k⟩⟩
  · rintro ⟨p,z⟩ ⟨hz,hp⟩
    obtain ⟨V,K,hV,hpV,hSmooth,hPositive,hNodal⟩ :=
      DomainTree.affineHarmonicBlockSeedFamily_signed_germ P J hJ degree η hη T hT v p z hp hz
    exact ⟨V,K,hV,hpV,hSmooth,fun _ h ↦ hPositive _ ⟨h.1,h.2.1⟩ h.2.2,hNodal⟩
  · rintro ⟨p,z⟩ ⟨hz,hp⟩
    obtain ⟨V,J₁,hV,hpV,hSmooth,hPositive,hNodal⟩ :=
      T.affineHarmonicBlockStructure_signed_germ hT P J hJ degree v p z hp hz
    refine ⟨V,J₁,hV,hpV,hSmooth,?_ ,?_⟩
    · intro a ha
      simpa only [sewingPositiveStructure,blockSeedFamilyFloerGeometry_structure] using hPositive ha
    · intro hnodal
      simpa only [sewingNodalStructure,blockSeedFamilyFloerGeometry_structure] using hNodal hnodal

variable (h₀ : ∀ (a b : O) (x : M), (P a b).complexStructure.tangentEndomorphism (0,x) = J.toEndomorphism x)
  (h₁ : ∀ (a b : O) (x : M), (P a b).complexStructure.tangentEndomorphism (1,x) = J.toEndomorphism x)

set_option maxHeartbeats 1600000 in
include h₀ h₁ in
theorem blockSeedFamilyFloerGeometry_coherent :
    NativeInterface.Coherent (D) (affineNormalizedCenteredAtlas O) (fun _ ↦ J) := by
  have hP (a b : O) (t : ℝ) (ht : t = 0 ∨ t = 1) :
      (P a b).complexStructure.freezeSmooth t = J := by
    apply SmoothAlmostComplexStructure.toEndomorphism_injective
    apply ContMDiffSection.ext
    intro x
    rw [UnaryStrip.freezeSmooth_endomorphism (P a b) t x]
    rcases ht with ht | ht
    · rw [ht]
      exact h₀ a b x
    · rw [ht]
      exact h₁ a b x
  have hS := blockSeedFamilyFloerGeometry_smoothDomainDependence P J hJ degree η hη
  unfold NativeInterface.Coherent
  exact ⟨blockSeedFamilyFloerGeometry_matchesEnds P J hJ degree η hη,
    blockSeedFamilyFloerGeometry_zeroBoundaryPerturbation P J hJ degree η hη,
    blockSeedFamilyFloerGeometry_boundaryStructures P J hJ degree η hη hP,
    blockSeedFamilyFloerGeometry_positiveAutEquivariance P J hJ degree η hη,hS,
    blockSeedFamilyFloerGeometry_seidelConsistency P J hJ degree η hη,
    Floer.V4.boundaryNodeConsistency_of_smoothDomainDependence (D) hS,
    blockSeedFamilyFloerGeometry_harmonicAtlas_sewingCompatible P J hJ degree η hη⟩

include h₀ h₁ in
theorem blockSeedFamilyFloerGeometry_realizedCoherent :
    Coherent (D) (affineNormalizedCenteredAtlas O) (affineNormalizedCenteredCornerTransition O) (fun _ ↦ J) :=
  affineNormalizedCenteredAtlas_coherent (blockSeedFamilyFloerGeometry_coherent P J hJ degree η hη h₀ h₁)

section Parameters

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

include h₀ h₁ in
theorem blockSeedParameterGeometry_realizedCoherent (seeds : ℕ → A → ℂ → M → ℂ →L[ℝ] ℝ)
    (hSeeds : ∀ r v, ContMDiff (𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
      (fun p : A × ℂ × M ↦ seeds r p.1 p.2.1 p.2.2 v)) (a : A) :
    Coherent (blockSeedParameterGeometry seeds hSeeds (Base) a)
      (affineNormalizedCenteredAtlas O) (affineNormalizedCenteredCornerTransition O) (fun _ ↦ J) := by
  unfold blockSeedParameterGeometry
  exact blockSeedFamilyFloerGeometry_realizedCoherent P J hJ degree _ _ h₀ h₁

end Parameters

end JainFirst.NativeInterface.V2
