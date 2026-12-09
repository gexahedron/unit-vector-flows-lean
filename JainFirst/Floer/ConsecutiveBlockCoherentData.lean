module

public import JainFirst.Floer.ConsecutiveBlockSmoothDomain
public import JainFirst.Floer.ConsecutiveBlockSeidelConsistency
public import JainFirst.Floer.AffineHarmonicBlockHamiltonianNodal
public import JainFirst.Floer.AffineHarmonicBlockStructureGerms
public import JainFirst.NativeInterface.V2.AffineHarmonicBlockThinAgreement
public import JainFirst.NativeInterface.V2.AffineCenteredAtlasCoherence
public import JainFirst.NativeInterface.V2.SignedSewingPositiveReadback
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatchGeometry
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatches
import all JainFirst.NativeInterface.V2.SignedSewingPositiveReadback
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.UnaryStripPerturbations

/-! The common block perturbations give coherent data on the actual harmonic atlas. -/

public noncomputable section

open Set Filter TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M}
  (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (L a) (L b) → ZMod 2)

local notation "D" => blockFloerGeometry P J hJ degree

set_option maxHeartbeats 1600000 in
/-- Every patch in the harmonic atlas has the signed extensions and exact
thin agreements of the same selected geometry. -/
theorem blockFloerGeometry_harmonicAtlas_sewingCompatible :
    ∀ q b n m (C : SewingPatch O q b n m), C ∈ affineNormalizedCenteredAtlas O q b n m →
      SewingCompatible (D) C := by
  apply affineNormalizedCenteredAtlas_forall
  intro T hT v
  let C := T.affineNormalizedCenteredSewingPatch hT v
  let R := T.affineHarmonicBodyEndRadii hT
  have hMem : C ∈ affineNormalizedCenteredAtlas O T.edges T.bodyCount T.sewnArity (T.arity v) :=
    ⟨T,hT,v,rfl,rfl,rfl,rfl,HEq.rfl⟩
  refine sewingCompatible_of_positiveSignedGerms (D) C hJ ?_ ?_ ?_
    (blockFloerGeometry_harmonicAtlas_thinAgreement P J hJ degree _ _ _ _ C hMem)
  · rintro ⟨p,z⟩ ⟨hz,hp⟩
    obtain ⟨seq,hseq,hpos,_,hRegion⟩ := T.affineNormalizedCenteredSewingPatchWith_fixedBody_positive_sequence
      hT R ((harmonicCenteredRadiiProfile O).regular T hT) v p z hp hz
    exact ⟨fun k ↦ (seq k,z),hseq.prodMk_nhds tendsto_const_nhds,
      Eventually.of_forall fun k ↦ ⟨hRegion k,hpos k⟩⟩
  · rintro ⟨p,z⟩ ⟨hz,hp⟩
    obtain ⟨V,K,hV,hpV,hSmooth,hPositive,hNodal⟩ :=
      T.affineHarmonicBlockHamiltonian_signed_germ hT P J hJ degree v p z hp hz
    exact ⟨V,K,hV,hpV,hSmooth,fun _ h ↦ hPositive _ ⟨h.1,h.2.1⟩ h.2.2,hNodal⟩
  · rintro ⟨p,z⟩ ⟨hz,hp⟩
    exact T.affineHarmonicBlockStructure_signed_germ hT P J hJ degree v p z hp hz

variable (h₀ : ∀ (a b : O) (x : M), (P a b).complexStructure.tangentEndomorphism (0,x) = J.toEndomorphism x)
  (h₁ : ∀ (a b : O) (x : M), (P a b).complexStructure.tangentEndomorphism (1,x) = J.toEndomorphism x)

set_option maxHeartbeats 1800000 in
include h₀ h₁ in
/-- The same geometry satisfies every literal native coherent-data field. -/
theorem blockFloerGeometry_coherent :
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
  unfold NativeInterface.Coherent
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact blockFloerGeometry_matchesEnds P J hJ degree
  · exact blockFloerGeometry_zeroBoundaryPerturbation P J hJ degree
  · exact blockFloerGeometry_boundaryStructures P J hJ degree hP
  · exact blockFloerGeometry_positiveAutEquivariance P J hJ degree
  · exact blockFloerGeometry_smoothDomainDependence P J hJ degree
  · exact V4.blockFloerGeometry_seidelConsistency P J hJ degree
  · exact blockFloerGeometry_boundaryNodeConsistency P J hJ degree
  · exact blockFloerGeometry_harmonicAtlas_sewingCompatible P J hJ degree

include hJ degree h₀ h₁ in
/-- The native coherent-data witness retains exactly the given ordered strip data. -/
theorem blockFloerGeometry_coherentDataAcceptance :
    NativeInterface.CoherentDataAcceptance (L := L) (affineNormalizedCenteredAtlas O) (fun _ ↦ J) P :=
  ⟨(D),blockFloerGeometry_pairData P J hJ degree,blockFloerGeometry_coherent P J hJ degree h₀ h₁⟩

include h₀ h₁ in
/-- The same coefficient family on the realized stable-disc atlas and its corner transitions. -/
theorem blockFloerGeometry_realizedCoherent :
    Coherent (D) (affineNormalizedCenteredAtlas O) (affineNormalizedCenteredCornerTransition O)
      (fun _ ↦ J) :=
  affineNormalizedCenteredAtlas_coherent (blockFloerGeometry_coherent P J hJ degree h₀ h₁)

include hJ degree h₀ h₁ in
/-- Install the given regular strips and their actual flow and gap data in the realized atlas. -/
theorem blockFloerGeometry_realizedCoherentDataAcceptance
    (hform : form.IsNondegenerate) (branes : O → BraneData I M)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (δ : ℝ) (hp : AdmissibleExponent p) (hδ : 0 < δ)
    (flow : O → O → ℝ → M → M)
    (gap : ∀ pair : O → O → PairData (form := form), ∀ a b, Chord (pair a b) (L a) (L b) → ℝ)
    (hPair : ∀ a b, PairRegularityAcceptance (P a b) hform (branes a) (branes b)
      p δ (flow a b) (gap P a b)) :
    CoherentDataAcceptance (L := L) hform branes p δ flow gap (affineNormalizedCenteredAtlas O)
      (affineNormalizedCenteredCornerTransition O) (fun _ ↦ J) :=
  ⟨hp,hδ,P,hPair,(D),blockFloerGeometry_pairData P J hJ degree,
    blockFloerGeometry_realizedCoherent P J hJ degree h₀ h₁⟩

end JainFirst.NativeInterface.V2
