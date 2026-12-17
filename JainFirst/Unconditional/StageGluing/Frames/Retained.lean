module

public import JainFirst.Unconditional.StageGluing.Frames.Assembly
public import JainFirst.Unconditional.StageGluing.Nonlinear.Main

/-!
# The retained uniformly framed family of a broken pair

`RetainedFrames G φ hw u v` packages, for one matching broken pair `(u, v)` of a stage of a member
`P` with weight `δ`, everything that is fixed before the neck parameter and the family that later
actions use:

* axes with the stage Hamiltonian and certified rotation transports of the two straightened strips;
* the spliced transport family `PreglueFrameFamily` of the literal preglues (jet bound, spliced
  form off the window, alignments);
* a coordinate tube radius `radius > 0`;
* for every neck length `R ≥ frames.start` a restored preglue `restored R` of the literal preglue
  `frames.map R`, whose transport is the spliced transport and whose frame data are bounded by
  `(axes, frames.bound, radius)`.

`nonempty_retainedFrames_of_packages` builds it from the exported family statement
`UniformPreglueFrames` and the retained section package `RetainedFramedCoefficientSections`.
`RetainedFrames.exists_remainderEstimate` applies the nonlinear remainder estimate of
`Nonlinear.framedRemainderEstimate` to the whole family: one radius and one constant for every neck
length.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric MeasureTheory Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Frames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.Nonlinear

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **The retained uniformly framed family** of the broken pair `(u, v)`: axes, fixed certified
transports of the two strips, the spliced transport family of the literal preglues, a tube radius,
and for every neck length from `frames.start` on a restored preglue of the literal preglue whose
transport is the spliced one and whose frame data are bounded by `(axes, frames.bound, radius)`. -/
structure RetainedFrames {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle) where
  /-- The auxiliary axes of every member of the family. -/
  axes : Dart E → Vec3
  /-- Their round Hamiltonian is the stage Hamiltonian. -/
  hamiltonian_eq : (P.data s).hamiltonian = (mixedStageRoundData axes).hamiltonian
  /-- The fixed transport of the straightened left strip `u`. -/
  left : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G u).straightened axes)
  /-- The fixed transport of the straightened right strip `v`. -/
  right : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G v).straightened axes)
  /-- The left transport has certified tails. -/
  left_certified : ∀ d : Dart E, SphereStripCertifiedTails
    (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G u).straightened axes) d)
    (left.coords d).matrix
  /-- The right transport has certified tails. -/
  right_certified : ∀ d : Dart E, SphereStripCertifiedTails
    (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G v).straightened axes) d)
    (right.coords d).matrix
  /-- The spliced transport family of the literal preglues. -/
  frames : PreglueFrameFamily u v axes left right
  /-- The coordinate tube radius, fixed before the neck length. -/
  radius : ℝ
  /-- It is positive. -/
  radius_pos : 0 < radius
  /-- The retained restored preglue at the neck length `R`. -/
  restored : ∀ R : ℝ, frames.start ≤ R → RestoredPreglue G φ P u v R δ
  /-- Its centre is the literal preglue of the family. -/
  restored_map : ∀ (R : ℝ) (hR : frames.start ≤ R), (restored R hR).map = frames.map R
  /-- Its transport is the spliced transport. -/
  restored_transport : ∀ (R : ℝ) (hR : frames.start ≤ R) (d : Dart E)
    (q : ChordInterval × ChordInterval),
    ((restored R hR).transport.coords d).matrix q = ((frames.transport R hR).coords d).matrix q
  /-- Its frame data are bounded uniformly in the neck length. -/
  restored_framed : ∀ (R : ℝ) (hR : frames.start ≤ R),
    UniformlyFramed G φ axes frames.bound radius (restored R hR)

/-- The exported family statement and the retained section package give the retained uniformly
framed family of every broken pair. -/
theorem nonempty_retainedFrames_of_packages {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (hFrames : UniformPreglueFrames G φ) (hSections : RetainedFramedCoefficientSections G φ)
    {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle) :
    Nonempty (RetainedFrames G φ hw u v) := by
  obtain ⟨a, Tu, Tv, hH, hCu, hCv, ⟨W⟩⟩ := hFrames P hw s input middle output u v
  obtain ⟨r₀, hr₀, hB⟩ := W.exists_retained hw hH hSections
  choose B hMap hTransport hFramed using hB
  exact ⟨⟨a, hH, Tu, Tv, hCu, hCv, W, r₀, hr₀, B, hMap, hTransport, hFramed⟩⟩

/-- **The nonlinear remainder estimate on the retained family**: one source radius and one constant
for every neck length. -/
theorem RetainedFrames.exists_remainderEstimate {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
    {hw : StageWeight G φ P δ} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
    (W : RetainedFrames G φ hw u v) :
    ∃ ρ > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ (R : ℝ) (hR : W.frames.start ≤ R),
      RemainderEstimateAt G φ (W.restored R hR) ρ K := by
  obtain ⟨ρ, hρ, K, hK, hClass⟩ := framedRemainderEstimate G φ P hw s W.axes W.frames.bound
    W.radius W.radius_pos
  exact ⟨ρ, hρ, K, hK, fun R hR ↦
    hClass input middle output u v R (W.restored R hR) (W.restored_framed R hR)⟩

/-- The retained family gives framed restored preglues for all large neck lengths. -/
theorem RetainedFrames.eventually_framed {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq E] {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
    {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
    {hw : StageWeight G φ P δ} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
    (W : RetainedFrames G φ hw u v) :
    ∀ᶠ R : ℝ in atTop, ∃ B : RestoredPreglue G φ P u v R δ,
      UniformlyFramed G φ W.axes W.frames.bound W.radius B := by
  filter_upwards [eventually_ge_atTop W.frames.start] with R hR
  exact ⟨W.restored R hR, W.restored_framed R hR⟩

end JainFirst.Unconditional.StageGluing.Frames
