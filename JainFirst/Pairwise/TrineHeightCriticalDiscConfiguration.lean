module

public import JainFirst.Pairwise.TrineHeightCriticalDiscSelection
public import JainFirst.Pairwise.TrineHeightCriticalClassConservation
import all JainFirst.Floer.BrokenStrips
import all JainFirst.Floer.StripTopologyCore

/-!
# Conserved critical configurations for actual index-two sequences

The physical first disc, its original minimal integral class, marked
attachment, complete punctured body and whole neck belong to one actual
source subsequence. The original class and every native coefficient are
conserved. Combining this with the unrestricted index-two extraction
classifies the actual limiting configurations on the selected Hilbert
family. This is a configuration theorem, not a gluing collar theorem.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 StripCompactness NativeTorusWeights NativeInterface.V2
open JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Square" => ChordInterval × ChordInterval

/-- A fully conserved critical first-disc configuration of the original
sequence. The witness and both subsequence maps are shared by every field. -/
structure TrineHeightCriticalDiscConfiguration
    {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    (u : ℕ → Strip D input output) where
  profile : TrineHeightCriticalBoundaryProfile u
  upper : Bool
  witness : PhysicalFirstBubbleWitness profile.shiftedSource trineSpatialInclusion
    upper profile.point (2 * Real.pi)
  boundary_point : profile.point.im = (if upper then 1 else 0)
  disc : HolomorphicDisc I₃ (if upper then globalEquators else globalTrine)
    (D.complexStructure.freezeSmooth (if upper then 1 else 0))
  physical : witness.component = Sum.inr disc
  nonconstant : disc.val.Nonconstant
  area : disc.val.area trineProductForm = 2 * Real.pi
  maslov : trineNativeBoundaryMaslov upper disc.val.relClass = 2
  class_index : TrineNativeMinimalDiscIndex upper
  original_class : disc.val.relClass = trineNativeMinimalDiscClass upper class_index
  marked_node : input.val (if upper then chordFinish else chordStart) = disc.val 1
  attachment : profile.principalStrip.map
    (stripParameter profile.point.re, chordParameter profile.point.im) = disc.val 1
  neck : profile.PhysicalDiscNeckControl witness disc
  body : ∀ ρ > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ z : Square,
    ρ ≤ dist z (stripParameter profile.point.re, chordParameter profile.point.im) →
      dist ((profile.shiftedSource (witness.sub n)).map z) (profile.principalStrip.map z) < η
  source_class : ∀ᶠ n in atTop, (u (profile.subsequence (witness.sub n))).polygonClass =
    (trineNativeBoundaryClosedClass upper disc.val.relClass).val
  native_weight : ∀ (K : Type) [Field K] (lambda : Fin 3 → Kˣ), ∀ᶠ n in atTop,
    nativeStripWeight lambda (nativeLabelStrip (u (profile.subsequence (witness.sub n)))) =
      trineNativeBoundaryWeight lambda upper disc.val.relClass

/-- The actual critical profile on the original Hilbert datum produces
all conserved geometry, the finite round class and native coefficient
identities. No node, no-neck, class or weight premise is supplied. -/
theorem TrineHeightCriticalBoundaryProfile.exists_conservedDiscConfiguration
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi)
    (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters)
    {input output : HamiltonianChord (F.data a) globalTrine globalEquators}
    {u : ℕ → Strip (F.data a) input output} (P : TrineHeightCriticalBoundaryProfile u) :
    Nonempty (TrineHeightCriticalDiscConfiguration u) := by
  obtain ⟨upper, w, hPoint, d, i, hd, hNonconstant, hArea, hMaslov, hClass, hBody⟩ :=
    P.exists_classifiedPhysicalFirstDisc hε hπ F a
  exact ⟨{
    profile := P
    upper := upper
    witness := w
    boundary_point := hPoint
    disc := d
    physical := hd
    nonconstant := hNonconstant
    area := hArea
    maslov := hMaslov
    class_index := i
    original_class := hClass
    marked_node := P.physicalFirstDisc_marked_node w d hd
    attachment := P.physicalFirstDisc_attachment w d hd
    neck := P.physicalFirstDisc_neckControl w d hd
    body := hBody
    source_class := P.physicalFirstDisc_source_class ε (F.height a) hε hπ w d hd
    native_weight := fun K _ lambda ↦
      P.physicalFirstDisc_source_nativeWeight lambda ε (F.height a) hε hπ w d hd }⟩

/-- Every actual index-two sequence on the selected first-height family
has original smooth one/two-level breaking or a fully conserved, classified
critical-disc configuration. The positive weight interval is chosen before
the Hilbert family and parameter; no energy bound or limit configuration
is an input. -/
theorem exists_trineHeight_family_uniform_indexTwo_configurations
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters)
      (δ : ℝ), 0 < δ → δ < κ →
      (∀ (input output : HamiltonianChord (F.data a) globalTrine globalEquators)
        (v : Strip (F.data a) input output), v.Nonstationary →
          Nonempty (TrineSpatialOffCenterRegularity v δ)) →
      ∀ {input output : HamiltonianChord (F.data a) globalTrine globalEquators}
        (u : ℕ → Strip (F.data a) input output),
        (∀ n, ∃ T : StripProductTransport (trineSpatialIndexedMap (u n).map),
          (∀ i, SphereStripCertifiedTails
            (stripSphereCoordinate (trineSpatialIndexedMap (u n).map) i) (T.coords i).matrix) ∧
          TrineSpatialSectionHasIndex (u n) T δ 2) →
        (∀ n, (u n).energy = (u 0).energy) ∧ (∀ n, (u n).Nonstationary) ∧
        ((∃ (σ : ℕ → ℕ) (b : BrokenStrip input output),
          StrictMono σ ∧ StripConvergesWithoutBubbles (u ∘ σ) b ∧
          1 ≤ b.length ∧ b.length ≤ 2 ∧ b.energy = (u 0).energy ∧
          (b.length = 2 → ∀ i,
            IsOpen ({(stripPoint (F.data a) (b.chord i.succ) (b.chord i.castSucc)
              ⟨b.level i, b.nonstationary i⟩)} :
                Set (Floer.StripModuli (b.chord i.succ) (b.chord i.castSucc))))) ∨
          Nonempty (TrineHeightCriticalDiscConfiguration u)) := by
  obtain ⟨κ, hκ, hExtract⟩ :=
    exists_trineHeight_family_uniform_indexTwo_concentration_alternative ε hε hπ
  refine ⟨κ, hκ, ?_⟩
  intro F a δ hδ hδκ hRegular input output u hIndex
  obtain ⟨hEnergy, hNonstationary, hAlternative⟩ :=
    hExtract (F.data a) (F.height a) (F.roundEnds a) δ hδ hδκ hRegular u hIndex
  refine ⟨hEnergy, hNonstationary, ?_⟩
  rcases hAlternative with hBroken | hCritical
  · exact Or.inl hBroken
  · obtain ⟨P⟩ := hCritical
    exact Or.inr (P.exists_conservedDiscConfiguration hε hπ F a)

end JainFirst.Pairwise.TrineAmbient
