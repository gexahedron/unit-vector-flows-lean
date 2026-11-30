module

public import JainFirst.Floer.ConsecutiveBlockSeedCoherence
public import JainFirst.Floer.AffineHarmonicBlockSeedNodal
public import JainFirst.Floer.AffineHarmonicBlockSeedThin
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatchGeometry
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatches
import all JainFirst.NativeInterface.V2.SignedSewingPositiveReadback
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.UnaryStripPerturbations

/-! The same arity seed is a coherent Hamiltonian perturbation on the realized harmonic atlas. -/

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
  (seed : ℕ) (η : ℂ → M → ℂ →L[ℝ] ℝ)
  (hη : ∀ w, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ η p.1 p.2 w))

local notation "Base" => blockFloerGeometry P J hJ degree
local notation "D" => blockSeedFloerGeometry seed η hη (Base)

set_option maxHeartbeats 2300000 in
/-- The interior direction retains exact thin agreement and has the required signed
smooth extensions on the actual sewing regions. -/
theorem blockSeedFloerGeometry_harmonicAtlas_sewingCompatible :
    ∀ q b n m (C : SewingPatch O q b n m), C ∈ affineNormalizedCenteredAtlas O q b n m →
      SewingCompatible (D) C := by
  apply affineNormalizedCenteredAtlas_forall
  intro T hT v
  let C := T.affineNormalizedCenteredSewingPatch hT v
  let R := T.affineHarmonicBodyEndRadii hT
  have hMem : C ∈ affineNormalizedCenteredAtlas O T.edges T.bodyCount T.sewnArity (T.arity v) :=
    ⟨T,hT,v,rfl,rfl,rfl,rfl,HEq.rfl⟩
  refine sewingCompatible_of_positiveSignedGerms (D) C hJ ?_ ?_ ?_
    (blockSeedFloerGeometry_harmonicAtlas_thinAgreement P J hJ degree seed η hη _ _ _ _ C hMem)
  · rintro ⟨p,z⟩ ⟨hz,hp⟩
    obtain ⟨seq,hseq,hpos,_,hRegion⟩ := T.affineNormalizedCenteredSewingPatchWith_fixedBody_positive_sequence
      hT R ((harmonicCenteredRadiiProfile O).regular T hT) v p z hp hz
    exact ⟨fun k ↦ (seq k,z),hseq.prodMk_nhds tendsto_const_nhds,
      Eventually.of_forall fun k ↦ ⟨hRegion k,hpos k⟩⟩
  · rintro ⟨p,z⟩ ⟨hz,hp⟩
    obtain ⟨V,K,hV,hpV,hSmooth,hPositive,hNodal⟩ :=
      T.affineHarmonicBlockSeedHamiltonian_signed_germ hT P J hJ degree seed η hη v p z hp hz
    exact ⟨V,K,hV,hpV,hSmooth,fun _ h ↦ hPositive _ ⟨h.1,h.2.1⟩ h.2.2,hNodal⟩
  · rintro ⟨p,z⟩ ⟨hz,hp⟩
    obtain ⟨V,J₁,hV,hpV,hSmooth,hPositive,hNodal⟩ :=
      T.affineHarmonicBlockStructure_signed_germ hT P J hJ degree v p z hp hz
    refine ⟨V,J₁,hV,hpV,hSmooth,?_ ,?_⟩
    · intro a ha
      simpa only [sewingPositiveStructure,blockSeedFloerGeometry_structure] using hPositive ha
    · intro hnodal
      simpa only [sewingNodalStructure,blockSeedFloerGeometry_structure] using hNodal hnodal

variable (h₀ : ∀ (a b : O) (x : M), (P a b).complexStructure.tangentEndomorphism (0,x) = J.toEndomorphism x)
  (h₁ : ∀ (a b : O) (x : M), (P a b).complexStructure.tangentEndomorphism (1,x) = J.toEndomorphism x)

set_option maxHeartbeats 1600000 in
include h₀ h₁ in
/-- The arity-isolated perturbation is an actual coherent variation of the selected geometry. -/
theorem blockSeedFloerGeometry_coherent (hr : 2 ≤ seed) :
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
  have hS := blockSeedFloerGeometry_smoothDomainDependence P J hJ degree seed η hη hr
  unfold NativeInterface.Coherent
  exact ⟨blockSeedFloerGeometry_matchesEnds P J hJ degree seed η hη,
    blockSeedFloerGeometry_zeroBoundaryPerturbation P J hJ degree seed η hη,
    blockSeedFloerGeometry_boundaryStructures P J hJ degree seed η hη hP,
    blockSeedFloerGeometry_positiveAutEquivariance P J hJ degree seed η hη,hS,
    blockSeedFloerGeometry_seidelConsistency P J hJ degree seed η hη,
    Floer.V4.boundaryNodeConsistency_of_smoothDomainDependence (D) hS,
    blockSeedFloerGeometry_harmonicAtlas_sewingCompatible P J hJ degree seed η hη⟩

include h₀ h₁ in
theorem blockSeedFloerGeometry_realizedCoherent (hr : 2 ≤ seed) :
    Coherent (D) (affineNormalizedCenteredAtlas O) (affineNormalizedCenteredCornerTransition O) (fun _ ↦ J) :=
  affineNormalizedCenteredAtlas_coherent (blockSeedFloerGeometry_coherent P J hJ degree seed η hη h₀ h₁ hr)

end JainFirst.NativeInterface.V2
