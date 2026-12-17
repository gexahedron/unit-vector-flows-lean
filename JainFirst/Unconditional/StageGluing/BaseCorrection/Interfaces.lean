module

public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.ChartTube
public import JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
public import JainFirst.Pairwise.OrdinaryStagePreglueEquation

/-!
# Base stage of `strip-gluing--stage-completed-correction`: frozen statements, part 1 (no proofs)

Campaign `bcc` (survey `research/agents/stage_gluing/base_correction/PLAN.md`). This file states the packages whose
statements need no artifact of the base inverse modules, so that the generic analysis can start at once:

* `SpatialTubeRealTube` (package **O3**): the `RealTube` of `Conjugacy/ChartTube.lean` of the section chart of an
  arbitrary spatial strip tube, read through that very tube, with the **global** identity of its fibre derivative at
  the centre state `0` on the whole closed strip (boundary lines included). This is exactly what the target side of
  package O4 consumes, in place of the `selectionTube` of `Conjugacy/Bridge.lean`.
* `SpatialChartIndependenceH` (package **O4**): chart independence of surjectivity at a zero, with an arbitrary
  (nonzero) Hamiltonian term: regularity of a strip in **some** realized chart gives surjectivity of the derivative at
  the centre of **every** realized spatial-tube chart of it whose derivative is Fredholm.
* `BaseErrorForEvery` (package **C1**): the exponential error bound of `preglue-error--proper-stage` at the base stage
  `∅` for **every** restored preglue of a base pair (the base analogue of `RightInverse.RestoredErrorForEvery`, which
  is stated for `s ≠ ∅` only).

The statements depending on `BaseModelWeightCap`, `OriginalLocalPacket`, the retained corrections and the finite
carrier are in `InterfacesBase.lean`. Every `def … : Prop` below is closed: all binders are inside the statement.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set Topology TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.StageGluing.BaseCorrection

open JainFirst JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise
open JainFirst.Native.StripAnalysis JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Pairwise.OrdinaryStagePreglue (RestoredPreglue)
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy (RealTube vertical)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance baseCorrectionInterfacesFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ## O3: the target tube of the bridge -/

/-- **Package O3 (`Onto/SpatialTube.lean`).** For every spatial strip tube `T` (on any manifold `M`, any trace planes,
any weight `δ`) and every section chart `c := T.spatialSectionChart bg U hU g f hg hf A input output` built on it, there
is a `RealTube c` (the structure of `Conjugacy/ChartTube.lean:66`) whose tube is `T.tube` with radius `T.radius`, whose
coordinate of the centre state `0` vanishes on the closed strip, and whose ambient fibre derivative at the centre is,
**at every point of the closed strip (boundary lines included) and for every vector**, the ambient differential of the
inverse frame of `c` at `0`:

`vertical (R.ambient i) z (R.val 0 z) e = mfderiv i (stripMap (c.map 0) z) ((c.frame 0 z).symm e)`

for every smooth `i : M → W` into a finite-dimensional normed space.

Construction (survey §2): `val b z := T.value b ⟨z, _⟩` on the closed strip (`0` off it), `tube := T.tube`,
`radius := T.radius`; `map_eq` from `SpatialStripTube.stripMap_eq_tube` (`SpatialStripTube.lean:135`) and `value_ball`;
`val_eq` from `value_smooth`; `core_smooth` from `core_realized`; the identity from `RealTube.vertical_ambient_apply`
(`ChartTube.lean:265`), the field `tube_frame_symm` and `SpatialStripTube.frame_eq_tubeFrame` (`:172`) at `b = 0`
(`zero_mem_region`). For a realized chart obtained from `nonempty_realTube` only the interior form of this identity is
known (`RealTube.vertical_ambient_frame_interior`); the boundary form is what the target side of O4 needs (boundary
planes and smoothness of the gauge up to the boundary). -/
def SpatialTubeRealTube : Prop :=
  ∀ {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ProperSpace E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
    {form : SmoothTwoForm I M} (A : StripData form) {L₀ L₁ : Set M}
    (input output : HamiltonianChord A L₀ L₁) {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
    (T : SpatialStripTube I (M := M) δ planes) (bg : BoundedContinuousFunction (ℝ × ℝ) Z)
    (U : Set Z) (hU : IsOpen U) (g : Z × E → E →L[ℝ] E) (f : Z × E → E)
    (hg : ContDiffOn ℝ ∞ g (U ×ˢ ball 0 T.radius)) (hf : ContDiffOn ℝ ∞ f (U ×ˢ ball 0 T.radius)),
    ∃ R : RealTube (T.spatialSectionChart bg U hU g f hg hf A input output),
      R.tube = T.tube ∧ R.radius = T.radius ∧
      (∀ z ∈ Floer.closedStrip, R.val 0 z = 0) ∧
      ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
        (i : M → W), ContMDiff I 𝓘(ℝ, W) ∞ i →
        ∀ z ∈ Floer.closedStrip, ∀ e : E,
          vertical (R.ambient i) z (R.val 0 z) e =
            mfderiv I 𝓘(ℝ, W) i
              (stripMap ((T.spatialSectionChart bg U hU g f hg hf A input output).map 0) z)
              (((T.spatialSectionChart bg U hU g f hg hf A input output).frame 0 z).symm e)

/-! ## O4: chart independence with a Hamiltonian term -/

/-- **Package O4 (`Onto/Bridge.lean`).** Chart independence of surjectivity at a zero, for a strip datum `A` with an
**arbitrary** Hamiltonian. Ambient data: a smooth `i : M → W` whose differential is isometric for the model norms, an
ambient extension `Jt` of the complex structure along `i` (C¹ at the points of `i(M)`), and an ambient extension `X` of
the Hamiltonian vector field along `i` (C¹ at the points of `i(M)`). If the strip `u` is regular in some realized chart
(`ActualStripStateRegular lower upper δ u`), then for every spatial strip tube `T` whose section chart is realized for
the same datum, chords and branes, with centre `T.map 0 = u.map` and Fredholm derivative at `0`, that derivative is
onto.

Proof plan (survey §2, `Conjugacy/Bridge.lean:100–392` with two changes): the source is the `RealTube` of the regular
chart (`nonempty_realTube`), read by `fderiv_sectionMap_aeH` of package O2 (the Hamiltonian version of
`RealTube.fderiv_sectionMap_ae`); the target is the `RealTube` of package O3 (in place of `selectionTube`), read by the
same lemma at the state `0`; the gauge is `ζ = (vertical τ₂ · 0)⁺ ∘ vertical τ₁ · (ξ₁ ·)`, smooth and injective up to
the boundary by O3, with bounds from `sr_norm` of both charts; boundary planes from `sr_lower`/`sr_upper` of both
charts and O3; the pointwise intertwining from `tubeResidualH_derivative_conjugate` of package O1; closure by
`surjective_of_denseSpan_intertwining_of_isFredholm` (`Conjugacy/Transfer.lean:55`). With `X = 0` and zero
Hamiltonian this is the statement of `Bridge.lean:100` for a spatial-tube target. -/
def SpatialChartIndependenceH : Prop :=
  ∀ {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {form : SmoothTwoForm I M} (A : StripData form) {L₀ L₁ : Set M}
    {input output : HamiltonianChord A L₀ L₁} (i : M → W), ContMDiff I 𝓘(ℝ, W) ∞ i →
    (∀ (x : M) (v : TangentSpace I x),
      ‖mvfderiv I i x v‖ = ‖tangentSpaceCastModel I x v‖) →
    ∀ (Jt : ℝ × W → W →L[ℝ] W),
      (∀ t x v, Jt (t, i x) (mfderiv I 𝓘(ℝ, W) i x v) =
        mfderiv I 𝓘(ℝ, W) i x (A.complexStructure.tangentEndomorphism (t, x) v)) →
      (∀ t x, ContDiffAt ℝ 1 Jt (t, i x)) →
    ∀ (X : ℝ × W → W),
      (∀ t x, X (t, i x) = mfderiv I 𝓘(ℝ, W) i x
        (form.hamiltonianVectorField (fun y ↦ A.hamiltonian (t, y)) x)) →
      (∀ t x, ContDiffAt ℝ 1 X (t, i x)) →
    ∀ (lower upper : BraneData I M) {δ : ℝ} (u : Strip A input output),
      ActualStripStateRegular lower upper δ u →
    ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z] [ProperSpace E]
      {planes : Bool → ℝ → Submodule ℝ E} (T : SpatialStripTube I (M := M) δ planes)
      (bg : BoundedContinuousFunction (ℝ × ℝ) Z) (U : Set Z) (hU : IsOpen U)
      (g : Z × E → E →L[ℝ] E) (f : Z × E → E)
      (hg : ContDiffOn ℝ ∞ g (U ×ˢ ball 0 T.radius)) (hf : ContDiffOn ℝ ∞ f (U ×ˢ ball 0 T.radius)),
      (T.spatialSectionChart bg U hU g f hg hf A input output).SectionRealized A input output
        lower upper →
      T.map 0 = u.map →
      (fderiv ℝ (T.spatialSection bg U hU g f hg hf) 0).IsFredholm →
      Surjective (fderiv ℝ (T.spatialSection bg U hU g f hg hf) 0)

/-! ## C1: the base error bound for every restored preglue -/

/-- **Package C1 (`ErrorTransfer.lean`).** At the base stage `∅`: for every member `P` of the class, every weight
`δ` of `P` (`StageWeight`) and every chord triple there is a rate `κ > 0`, chosen before the pair, and for every
matching broken pair `(u, v)` a constant `K > 0`, chosen before the neck length, such that for all sufficiently large
`R` **every** restored preglue `B` of the pair at neck length `R` (whatever its auxiliary axes, transport, tube and
background; in particular the retained one `(retainedFrames G φ hw u v).restored R hR`) has centre value of norm at
most `K e^{-κR}`. This is `RightInverse.RestoredErrorForEvery` (`StageGluing/RightInverse/Interfaces.lean:203`) at
`s = ∅`. Route: the base literal preglue map is unique (`BasePregluePacket.map_formula`,
`OrdinaryStagePreglueBase.lean:227`, and the ends of `FullPhysicalPreglue`, `:142`), then
`restoredPreglue_centre_norm_eq_of_map_eq` (`Correction/ErrorTransfer.lean:141`) and
`exists_allStage_restoredPreglue_error` (`OrdinaryStagePreglueEquation.lean:167`) at `s = ∅`. -/
def BaseErrorForEvery {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ},
    StageWeight G φ P δ →
    ∀ (input middle output : mixedStageChord G (P.data ∅) ∅),
      ∃ κ > (0 : ℝ), ∀ (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle),
        ∃ K > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ B : RestoredPreglue G φ P u v R δ,
          ‖B.nativeChart.sectionMap 0‖ ≤ K * Real.exp (-(κ * R))

end JainFirst.Unconditional.StageGluing.BaseCorrection
