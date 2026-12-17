module

public import JainFirst.Floer.AffineHarmonicBlockHamiltonianGerms
public import JainFirst.Floer.ConsecutiveBlockHamiltonianPointLimits
public import JainFirst.NativeInterface.V2.SignedSewingPositiveReadback
public import JainFirst.NativeInterface.V2.AffineNormalizedMovingCornerLimits
import all JainFirst.NativeInterface.V2.AffineNormalizedMovingCornerLimits
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatches
import all JainFirst.Floer.AffineHarmonicBodyParameters
import all JainFirst.NativeInterface.V2.AffineNormalizedCenteredPatchGeometry
import all JainFirst.NativeInterface.V2.SignedSewingPositiveReadback
import all JainFirst.NativeInterface.Coherence
import all JainFirst.NativeInterface.Data

/-! Reading the true nodal value of the local signed Hamiltonian at the same fiber and source point. -/

public noncomputable section

open Complex Filter Function Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M}
  (T : DomainTree O) (hT : T.Valid) (P : O → O → StripData form)
  (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (L a) (L b) → ZMod 2)

local notation "Source" => SewingParameters T.edges T.bodyCount × ℂ
local notation "R" => T.affineHarmonicBodyEndRadii hT
local notation "Q" => T.affineHarmonicBodyCompressedParameters hT
local notation "C" => T.affineNormalizedCenteredSewingPatch hT
local notation "D" => blockFloerGeometry P J hJ degree
local notation "positiveQ" => T.affineBodyCompressedParametersWith_positive hT R

set_option maxHeartbeats 3500000 in
/-- Exact local positive and deepest-nodal readbacks of a signed Hamiltonian germ. -/
theorem affineHarmonicBlockHamiltonian_signed_germ
    (v : Fin (T.edges+1)) (p : SewingParameters T.edges T.bodyCount) (z : ℂ)
    (hp : ∀ e, 0 ≤ p.1 e) (hz : (p,z) ∈ (C v).region) :
    ∃ (V : Set Source) (K : Source → M → ℝ × ℝ), IsOpen V ∧ (p,z) ∈ V ∧
      ContMDiffOn (𝓘(ℝ,Source).prod I) 𝓘(ℝ,ℝ × ℝ) ∞
        (fun q : Source × M ↦ K q.1 q.2) ((V ∩ (C v).region) ×ˢ univ) ∧
      (∀ q ∈ V ∩ (C v).region, SewingPositive q.1 → K q = sewingPositiveHamiltonians (D) (C v) q) ∧
      (SewingNodal p → K (p,z) = sewingNodalHamiltonians (D) (C v) (p,z)) := by
  obtain ⟨V,K,hV,hpV,hSmooth,hPositive⟩ :=
    T.affineHarmonicBlockHamiltonian_local_germ hT P J hJ degree v p z hp hz
  refine ⟨V,K,hV,hpV,hSmooth,fun q hq hpos ↦ funext (hPositive q hq hpos),?_⟩
  intro hNodal
  funext x
  obtain ⟨seq,hseq,hpos,hBody,hRegion⟩ := T.affineNormalizedCenteredSewingPatchWith_fixedBody_positive_sequence hT R
    ((harmonicCenteredRadiiProfile O).regular T hT) v p z hp hz
  let g (k : ℕ) := T.affineNormalizedBodyGauge hT v (Q (seq k)) (positiveQ (seq k) (hpos k))
  let d := (C v).componentDomain p
  let ds (k : ℕ) := (C v).parentDomain (seq k)
  have hN : SewingNodal (Q p) := fun e ↦ (T.affineBodyCompressedParametersWith_zero_iff hT R p e).mpr (hNodal e)
  have hQ : ContDiff ℝ ∞ Q :=
    T.affineBodyCompressedParametersWith_contDiff hT R
      (T.affineHarmonicBodyEndRadii_input_contDiff hT) (T.affineHarmonicBodyEndRadii_output_contDiff hT)
  have hTseq := hQ.continuous.continuousAt.tendsto.comp hseq
  have hTL := T.affineNormalizedBody_nodal_conformalLimit hT (Q p) hN (Q ∘ seq)
    (fun k ↦ positiveQ (seq k) (hpos k)) hTseq
  have hs : z ∈ d.surface :=
    T.affineNormalizedCenteredSewingPatchWith_subset_source hT R v hz
  have hCompBody (k : ℕ) : (C v).componentDomain (seq k) = d :=
    congrArg (fun a ↦ T.bodyDomains hT a v) (hBody k)
  have hOpen := T.affineNormalizedCenteredSewingPatchWith_region_open hT R
    ((harmonicCenteredRadiiProfile O).regular T hT) v
  have hBody0 : (Q p).2 = p.2 := T.affineBodyCompressedParametersWith_body hT R p
  have hSew (w : ℂ) : Tendsto (fun k ↦ sewingPullback (D) (C v) (seq k) z w x) atTop
      (𝓝 (((D).polygonData (T.arity v) (C v).componentLabels d).hamiltonianForm z x w)) := by
    have he := blockFloerGeometry_component_covector_tendsto P J hJ degree
      (T.sewnArity_stable hT) (hT.1 v) (X := (C v).parentLabels) (Y := (C v).componentLabels)
      (ds := ds) (d := d) (φ := g) (by
        obtain ⟨r,s,hr,hs',π,hLimit⟩ := hTL.2.2.1 v
        have hd : (T.withComponentDomains (T.bodyDomains hT (Q p).2)).domain v = d :=
          congrArg (fun u ↦ T.bodyDomains hT u v) hBody0
        refine ⟨r,s,hr,hs',π,?_⟩
        rw [← hd]
        exact hLimit) hs x w
    apply he.congr
    intro k
    have hk : z ∈ ((C v).componentDomain (seq k)).surface := by rw [hCompBody k]; exact hs
    have hg := T.affineNormalizedCenteredSewingPatchWith_eq_actual hT R v (seq k) (hpos k)
    have hd := (C v).embed_fderivWithin_eq_of_gauge hOpen (seq k) hk (hRegion k) (g k) hg
    rw [sewingPullback,oneForm,← PolygonData.hamiltonianForm_apply,hg (hRegion k),hd]
  have hPair : Tendsto (fun k ↦ sewingPositiveHamiltonians (D) (C v) (seq k,z) x) atTop
      (𝓝 (sewingNodalHamiltonians (D) (C v) (p,z) x)) := by
    simpa [sewingPositiveHamiltonians,sewingNodalHamiltonians,d,PolygonData.hamiltonianForm_apply] using
      (hSew 1).prodMk_nhds (hSew Complex.I)
  have hSeqZ : Tendsto (fun k ↦ (seq k,z)) atTop (𝓝 (p,z)) := hseq.prodMk_nhds tendsto_const_nhds
  have hVseq : ∀ᶠ k in atTop, (seq k,z) ∈ V ∩ (C v).region :=
    (hSeqZ.eventually (hV.mem_nhds hpV)).mono (fun k hk ↦ ⟨hk,hRegion k⟩)
  have hLoc : Tendsto (fun k ↦ ((seq k,z),x)) atTop (𝓝[((V ∩ (C v).region) ×ˢ univ)] ((p,z),x)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hSeqZ.prodMk_nhds tendsto_const_nhds,
      hVseq.mono (fun _ hk ↦ ⟨hk,mem_univ _⟩)⟩
  have hValue := ((hSmooth ((p,z),x) ⟨⟨hpV,hz⟩,mem_univ _⟩).continuousWithinAt).tendsto.comp hLoc
  apply tendsto_nhds_unique hValue
  apply hPair.congr'
  filter_upwards [hVseq] with k hk
  exact (hPositive (seq k,z) hk (hpos k) x).symm

end JainFirst.NativeInterface.V2.DomainTree
