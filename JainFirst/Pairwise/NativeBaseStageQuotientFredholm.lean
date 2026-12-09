module

public import JainFirst.Pairwise.NativeBaseStageRetainedExteriorInverseFredholm
public import JainFirst.Pairwise.NativeCompletedPhysicalQuotient
public import JainFirst.Pairwise.NativeSelectedStageQuotientCoverage
public import JainFirst.Pairwise.OrdinaryStagePreglueBaseAxes
public import JainFirst.Floer.V4.PairExistence.SphereStripCertifiedTransport
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripTopologyCore

/-! The exact Fredholm section of an arbitrary original base strip,
with its certified frame and retained initial weight. The native quotient
consumer uses an onto proof for that very section. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeBaseStage

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedSection
open JainFirst.Pairwise.TrineAmbient
open OrdinaryStagePreglue NativeBaseStageRetained
open JainFirst.Analysis JainFirst.Unconditional.SelectedEndJets
open JainFirst.Unconditional.SelectedTranslation NativeSelectedStageSmooth NativeSelectedStageQuotient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

local instance baseStageQuotientFredholmExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- At the unchanged weight under the original base-model cap, every
actual empty-stage strip has a Fredholm completed physical section. No
paired strips, nonstationarity or onto premise is required. -/
theorem exists_baseStage_quotientFredholmSection
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε cap δ : ℝ}
    {F : TrineKleinHilbertHeightFamily ε} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) (hδ : 0 < δ)
    (hcap : BaseModelWeightCap G φ ε cap) (hd : δ < cap)
    {i o : mixedStageChord G (P.data ∅) ∅} (u : Strip (P.data ∅) i o) :
    ∃ C : CompletedPhysicalSection G φ (baseAxes G φ ε) u δ,
      (∀ d : Dart E, SphereStripCertifiedTails
        (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G u).straightened
          (baseAxes G φ ε)) d) (C.frame.coords d).matrix) ∧ C.linearization.IsFredholm := by
  let b := baseAxes G φ ε
  let m := MixedStageCompatibleCoreMap.ofStrip G u
  have hH := base_height G φ P
  obtain ⟨T,hT⟩ := exists_stripProductTransport_certified (m.straightened b)
    (m.straightened_smooth b)
  obtain ⟨C,hFrame⟩ := exists_base_completedPhysicalSection_with_frame G φ P u b hH hδ T hT
  have hC : ∀ d : Dart E, SphereStripCertifiedTails
      (stripSphereCoordinate (m.straightened b) d) (C.frame.coords d).matrix := by
    rw [hFrame]
    exact hT
  exact ⟨C,hC,isFredholm_baseSection G φ P hδ.le hcap hd u b hH C hC⟩

/-- All base native strips are covered at the original weight as soon as
onto is known for their exact certified completed physical section. No chart,
slice, weighted inverse, or shift regularity is assumed in the input. -/
theorem exists_baseStage_observedQuotient_of_certifiedSectionOnto
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε cap δ rate : ℝ}
    {F : TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) (hδ : 0 < δ)
    (hcap : BaseModelWeightCap G φ ε cap) (hd : δ < cap) (hRate : δ < rate)
    {i o : mixedStageChord G (P.data ∅) ∅} (u : Strip (P.data ∅) i o)
    (hn : u.Nonstationary) (hEnds : AmbientEndJets G (P.data ∅) ∅ i o rate)
    (hOnto : ∀ C : CompletedPhysicalSection G φ (baseAxes G φ ε) u δ,
      (∀ d : Dart E, SphereStripCertifiedTails
        (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G u).straightened
          (baseAxes G φ ε)) d) (C.frame.coords d).matrix) →
      C.linearization.IsFredholm → Surjective C.linearization) :
    ∃ (C : CompletedPhysicalSection G φ (baseAxes G φ ε) u δ)
      (orbit : StripW1p δ C.planes 4) (Q : ActualPhase C orbit),
      Nonempty (ObservedNativeQuotientAt (X := Q.slice.ker) G φ C
        (stripPoint (P.data ∅) i o ⟨u,hn⟩) (C.linearization.comp Q.slice.ker.subtypeL)) := by
  obtain ⟨C,hCert,hFred⟩ := exists_baseStage_quotientFredholmSection G φ P hδ hcap hd u
  obtain ⟨orbit,Q,hQ⟩ := exists_completedPhysicalSection_observedQuotient_of_ambientEndJets
    G φ C hδ hRate (base_height G φ P) hEnds hn hFred (hOnto C hCert hFred)
  exact ⟨C,orbit,Q,hQ⟩

/-- Cover every original base quotient point at the same weight. The only
chart construction input, besides the weight and end caps, is the onto
transfer for the exact certified physical derivative. -/
theorem baseStage_observedChartAt_of_certifiedSectionOnto
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε cap δ rate : ℝ}
    {F : TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) (hδ : 0 < δ)
    (hcap : BaseModelWeightCap G φ ε cap) (hd : δ < cap) (hRate : δ < rate)
    (hEnds : ∀ (i o : mixedStageChord G (P.data ∅) ∅),
      AmbientEndJets G (P.data ∅) ∅ i o rate)
    (hOnto : ∀ (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o)
      (C : CompletedPhysicalSection G φ (baseAxes G φ ε) u δ),
      (∀ d : Dart E, SphereStripCertifiedTails
        (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G u).straightened
          (baseAxes G φ ε)) d) (C.frame.coords d).matrix) →
      C.linearization.IsFredholm → Surjective C.linearization) :
    ∀ (i o : mixedStageChord G (P.data ∅) ∅) (q : Floer.StripModuli i o),
      HasObservedChartAt (δ := δ) G φ P ∅ i o q := by
  intro i o q
  induction q using Quotient.inductionOn with
  | _ v =>
    obtain ⟨C,orbit,Q,hQ⟩ := exists_baseStage_observedQuotient_of_certifiedSectionOnto
      G φ P hδ hcap hd hRate v.val v.property (hEnds i o) (hOnto i o v.val)
    exact ⟨baseAxes G φ ε,v.val,v.property,rfl,C,orbit,Q,hQ⟩

end JainFirst.Pairwise.NativeBaseStage

/-- info: 'JainFirst.Pairwise.NativeBaseStage.exists_baseStage_quotientFredholmSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.exists_baseStage_quotientFredholmSection

/-- info: 'JainFirst.Pairwise.NativeBaseStage.exists_baseStage_observedQuotient_of_certifiedSectionOnto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.exists_baseStage_observedQuotient_of_certifiedSectionOnto

/-- info: 'JainFirst.Pairwise.NativeBaseStage.baseStage_observedChartAt_of_certifiedSectionOnto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.baseStage_observedChartAt_of_certifiedSectionOnto
