module

public import JainFirst.Unconditional.StageGluing.Frames.Interfaces
public import JainFirst.Unconditional.SelectedSection.Interfaces

/-!
# Uniform frames of the literal preglue family: assembly

* `uniformPreglueFrames_of_packages`: N0a (`UniformPreglueNeckControl`, `FixedStripFrames`) and N0b
  (`SplicedPreglueFrames`) give the exported family statement `UniformPreglueFrames`.
* `uniformPreglueJets_of_frames`, `uniformPreglueJets_of_packages`: the family gives the frozen
  package statement `Nonlinear.UniformPreglueJets`.
* `framedRestoredPreglueExists_of_framePackages`: with the frozen section package
  `Nonlinear.UniformFramedCoefficientSections`, the action
  `Nonlinear.FramedRestoredPreglueExists` (through the frozen assembly
  `Nonlinear.framedRestoredPreglueExists_of_packages`).
* `PreglueFrameFamily.exists_retained`: with the retained section package, every member of the
  family is the transport of a uniformly framed restored preglue of the same literal preglue (the
  retained family used by later actions).
* `stripFrameJetBound_of_completedSection`: the frame of any completed physical section (the
  retained `selectedSection` at `s ≠ ∅`, the exterior models `SpliceModels.left/right` of the
  uniform right inverse) has bounded true jet, so N0b applies to it.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric MeasureTheory Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Frames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.Nonlinear JainFirst.Unconditional.SelectedSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

/-- The frame of a completed physical section has bounded true jet (its background is a bounded
continuous function equal to the jet on the closed strip). At a height stage this applies to the
retained `selectedSection` frames and to the exterior models of the uniform right inverse, so the
spliced family can be built from them (N0b needs no certified tails). -/
theorem stripFrameJetBound_of_completedSection {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3}
    {A : StripData (sphereProductForm (Dart E))} {stage : Finset E}
    {i o : mixedStageChord G A stage} {w : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ a w δ) :
    StripFrameJetBound G w a C.frame ‖C.background‖ := by
  intro z hz
  rw [← C.background_eq z hz]
  exact C.background.norm_coe_le_norm z

/-- **N0a ∧ N0b ⇒ exported family.** -/
theorem uniformPreglueFrames_of_packages {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (hNeck : UniformPreglueNeckControl G φ) (hFixed : FixedStripFrames G φ)
    (hSplice : SplicedPreglueFrames G φ) : UniformPreglueFrames G φ := by
  intro axes ε F aL P δ hw s input middle output u v
  obtain ⟨a, hH⟩ := exists_stageAxes G φ P s middle
  obtain ⟨Tu, Λu, hCu, hTu⟩ := hFixed P hw s middle output u a hH
  obtain ⟨Tv, Λv, hCv, hTv⟩ := hFixed P hw s input middle v a hH
  exact ⟨a, Tu, Tv, hH, hCu, hCv,
    hSplice P s input middle output u v a hH (hNeck P hw s input middle output u v a hH)
      Tu Tv Λu Λv hTu hTv⟩

/-- A spliced transport family gives the eventual bounded-jet transports of the frozen statement. -/
theorem PreglueFrameFamily.eventually_jet_le {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
    {a : Dart E → Vec3}
    {Tu : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened a)}
    {Tv : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G v).straightened a)}
    (W : PreglueFrameFamily u v a Tu Tv) :
    ∀ᶠ R : ℝ in atTop, ∃ (m : C(ChordInterval × ChordInterval, Dart E → UnitSphere))
      (h : OriginalConstruction G φ P s input middle output u v R m)
      (T : StripProductTransport ((FullPhysicalPreglue.core G (h.physical G φ P)).straightened a)),
      ∀ z ∈ Floer.closedStrip,
        ‖mixedStageCompatibleCoreSpatialJetAt G a
          (FullPhysicalPreglue.core G (h.physical G φ P)) T z‖ ≤ W.bound := by
  filter_upwards [eventually_ge_atTop W.start] with R hR
  exact ⟨W.map R, W.construction R hR, W.transport R hR, W.jet_le R hR⟩

/-- **Exported family ⇒ frozen `UniformPreglueJets`.** -/
theorem uniformPreglueJets_of_frames {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (hFrames : UniformPreglueFrames G φ) :
    UniformPreglueJets G φ := by
  intro axes ε F aL P δ hw s input middle output u v
  obtain ⟨a, Tu, Tv, hH, -, -, ⟨W⟩⟩ := hFrames P hw s input middle output u v
  exact ⟨a, W.bound, hH, W.eventually_jet_le⟩

/-- **N0a ∧ N0b ⇒ frozen `UniformPreglueJets`.** -/
theorem uniformPreglueJets_of_packages {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (hNeck : UniformPreglueNeckControl G φ) (hFixed : FixedStripFrames G φ)
    (hSplice : SplicedPreglueFrames G φ) : UniformPreglueJets G φ :=
  uniformPreglueJets_of_frames G φ (uniformPreglueFrames_of_packages G φ hNeck hFixed hSplice)

/-- **The action from the three construction packages.** N0a, N0b and the frozen section package
give `Nonlinear.FramedRestoredPreglueExists` (the action `strip-gluing--stage-uniform-frames`, proved
in `Frames/Main.lean`). -/
theorem framedRestoredPreglueExists_of_framePackages {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (hNeck : UniformPreglueNeckControl G φ) (hFixed : FixedStripFrames G φ)
    (hSplice : SplicedPreglueFrames G φ)
    (hSections : UniformFramedCoefficientSections G φ) : FramedRestoredPreglueExists G φ :=
  framedRestoredPreglueExists_of_packages G φ
    (uniformPreglueJets_of_packages G φ hNeck hFixed hSplice) hSections

/-- **The retained family.** With the retained section package, every member of a spliced
transport family is the retained transport of a restored preglue of the same literal preglue, with
axes `a`, frame bounds `(a, W.bound, r₀)` and `r₀` fixed before the neck length. -/
theorem PreglueFrameFamily.exists_retained {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
    {a : Dart E → Vec3}
    (hH : (P.data s).hamiltonian = (mixedStageRoundData a).hamiltonian)
    {Tu : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened a)}
    {Tv : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G v).straightened a)}
    (W : PreglueFrameFamily u v a Tu Tv) (hSections : RetainedFramedCoefficientSections G φ) :
    ∃ r₀ > (0 : ℝ), ∀ (R : ℝ) (hR : W.start ≤ R),
      ∃ B : RestoredPreglue G φ P u v R δ, B.map = W.map R ∧
        (∀ (d : Dart E) (q : ChordInterval × ChordInterval),
          (B.transport.coords d).matrix q = ((W.transport R hR).coords d).matrix q) ∧
        UniformlyFramed G φ a W.bound r₀ B := by
  obtain ⟨r₀, hr₀, hB⟩ := hSections P hw s a W.bound hH
  exact ⟨r₀, hr₀, fun R hR ↦ hB input middle output u v R (W.map R) (W.construction R hR)
    (W.transport R hR) (W.jet_le R hR)⟩

/-- **The action, retained form.** N0a, N0b and the retained section package give, for every
broken pair, axes, a bound, a radius and the retained family of restored preglues whose transports
are the spliced transports. -/
theorem framedRestoredPreglueExists_of_retained {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (hNeck : UniformPreglueNeckControl G φ) (hFixed : FixedStripFrames G φ)
    (hSplice : SplicedPreglueFrames G φ)
    (hSections : RetainedFramedCoefficientSections G φ) : FramedRestoredPreglueExists G φ :=
  framedRestoredPreglueExists_of_framePackages G φ hNeck hFixed hSplice
    (uniformFramedCoefficientSections_of_retained G φ hSections)

end JainFirst.Unconditional.StageGluing.Frames
