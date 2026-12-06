module

public import JainFirst.Unconditional.StageGluing.RightInverse.Frames
public import JainFirst.Unconditional.StageGluing.Frames.Main
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialZerothEnd

/-!
# Uniform right inverse on the retained framed family: statements (no proofs)

Blueprint action `uniform-right-inverse--proper-stage` (record of 5 Dec 2026): for a member `P` whose
retained completed sections have onto linearization at every strip of every stage `s ≠ ∅`
(`AllStripsRegular G φ P hw`, node `mixed-regularity`), its weight `δ`, every stage `s ≠ ∅` and every
matching broken pair `(u, v)`: there is a bound `M`, fixed before the neck parameter, such that for
all sufficiently large `R` the derivative at the centre of the restored completed equation of **the
retained uniformly framed restored preglue** of the pair at neck length `R` has a right inverse of
norm at most `M`.

The retained family is `retainedFrames G φ hw u v` (`Frames/Main.lean`, node
`strip-gluing--stage-uniform-frames`); its restored preglue at `R ≥ frames.start` is
`(retainedFrames G φ hw u v).restored R hR`. The action is `RetainedUniformRightInverse`. It is
stated for that one object (not `∃ B`, unlike `RightInverse.UniformRightInverseProperStage`).

## What is known about the retained family

`retainedFrames` is a selected witness (chosen from the neck-continuous existence theorem); only its
record fields and `retainedFrames_neckContinuous` are available: axes `W.axes` with
the stage Hamiltonian, certified transports `W.left`, `W.right` of the two straightened strips, the
spliced transport family `W.frames` (jet bound; exactly `W.left(· + R) · leftAlign R` on `s ≤ -1`
and `W.right(· - R) · rightAlign R` on `s ≥ 1`; `leftAlign R → Euᵀ`; `C⁰`-convergence to the identity
on the window `|s| ≤ 1`), the tube radius, and the restored preglues with `B.map = frames.map R`,
transport matrices equal to the spliced ones and `UniformlyFramed` (auxiliary axes `W.axes`,
background bounded by `frames.bound`, tube radius at least `radius`). In particular nothing says
that the derivative of the spliced transport is small on the window; the reduction below does not
need it.

## The reduction (re-derived for the realized family)

The general fixed-weight splice engine (`exists_uniform_fixedWeight_nativeSplice_rightInverse`) and
the three-piece cut-off step (`exists_threeStripFibreMaps`, `norm_threeStripSource_cutoff_symbol_defect`)
are used unchanged (`Assembly.lean`). Models (all at weight `0`, smooth weight transition on the
neck):

* **left**: the completed physical section `Mo.left` of `u` with axes `W.axes` and frame exactly
  `W.left` (`ExteriorModels`), directional weight `-δ`;
* **neck**: the constant model of a chart `N : NeckChart P s middle` at the middle chord (planes
  `N.model.planes`, principal `N.model.principal 0` = round structure pushed forward at `0`), with the
  complete smooth weight transition;
* **right**: `Mo.right` (frame exactly `W.right`), directional weight `+δ`.

Comparison maps (`PatchComparison`, one per patch of `spatialSpliceFramePatch R`):

* patch `0` (`s < -R/16`): a constant map `e_R⁻¹` (`e_R` the alignment `leftAlign R` read in the
  two fibre bases at the base points of the preglue core and of `u`); exact on the planes, the
  coefficient of the restored equation is exactly the `e_R`-conjugate of that of `Mo.left` at the
  translated point, and the defect is the weight-transition term `δ (1 - |s|/√(s²+1)) ≤ δ/(2 s²)`;
* patch `2` (`s > R/16`): the same with `W.right`, `rightAlign R`, `v`;
* patch `1` (`|s| < 7R/16`): the inverse of the rotation chart transition of the restored core and
  its transport in the neck chart (`mixedStageCompatibleCoreRotationChartTransition`); exact on the
  planes (`…_maps_planes`), the principal parts intertwine exactly, and the defect is
  `H ((J_ψ(w) - J_ψ(0)) ∂ₜ + S_ψ(w) + corr)`, `w = ψ ∘ (straightened restored core)`, which tends to
  zero because `w → 0` in `C¹` on the whole middle patch: on the window by
  `exists_weightedPhysicalPreglue`, on the plateaus `1 ≤ |s| < 7R/16` by the end decay of `u` and
  `v` (`exists_matchingTailC1`); the correction `corr` is linear in the chart residual of the core,
  zero on the plateaus (the preglue solves the equation there) and `O(‖Dw‖)` on the window.

So on the plateaus `1 ≤ |s| ≤ R/16` only the neck model is compared (in the chart frame), with the
exact zero-residual readback; the exterior models are compared only on `|s| > R/16`, where the
spliced transport is exactly the aligned translate (on the overlaps `R/16 < |s| < 7R/16` both
comparisons hold and the cut-off partition combines them).

## Package statements (this file)

* `ExteriorModelsExist` (package X): completed sections of `u`, `v` with frames `W.left`, `W.right`.
* `ExteriorModelInverses` (package D): their directional right inverses at `∓δ`, from
  `AllStripsRegular` (through `frameConjugacy`) and directional Fredholmness.
* `ExteriorComparison` (package B): the two exterior `PatchComparison`s.
* `ZerothReadbackWithResidual` (package C1): the zeroth-order readback of
  `fderiv_mixedStageCompatibleCoreSpatialZerothResidual_eq_endChart` without the zero-residual
  hypothesis, with the exact correction term.
* `MiddleComparison` (package C2): the middle `PatchComparison` for every neck chart.

The neck model's right inverse is proved in `Assembly.lean` from `StageWeight` (its chart and its
invertible constant model are the second clause of `HeightChordAdmissible`), as is the assembly
`retainedUniformRightInverse_of_packages`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageGluing.RightInverse.Retained

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Native.StripAnalysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageGluing.Frames (RetainedFrames retainedFrames)
open JainFirst.Native.Slice.Block (stripFibreJetField)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-! ## The action -/

/-- **Action `uniform-right-inverse--proper-stage`** (record of 5 Dec 2026). For every member `P` of
a class `𝒫(a, F, aL)`, every weight `δ` of `P` (`StageWeight`) at which the retained sections of all
strips of all stages `s ≠ ∅` are regular (`AllStripsRegular`), every stage `s ≠ ∅` and every matching
broken pair `(u, v)` of `P(s)` there is `M > 0`, fixed before the neck length, such that for every
sufficiently large `R` the splice derivative (`spliceDerivative`, the derivative at the centre of
the restored completed equation) of the retained uniformly framed restored preglue
`(retainedFrames G φ hw u v).restored R hR` has a right inverse of norm at most `M`. -/
def RetainedUniformRightInverse {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ), AllStripsRegular G φ P hw →
    ∀ (s : Finset E), s ≠ ∅ → ∀ (input middle output : mixedStageChord G (P.data s) s)
      (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle),
      ∃ M > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
        ∀ hR : (retainedFrames G φ hw u v).frames.start ≤ R,
          HasRightInverseLE ((retainedFrames G φ hw u v).restored R hR) M

/-! ## Comparison of one model with the retained family on one patch -/

/-- **Comparison on the patch `i`** (`spatialSpliceFramePatch R i`: `s < -R/16`, `|s| < 7R/16`,
`s > R/16`) between the model with trace planes `X` and weight-zero symbol `A₀`, shifted by
`(![R, 0, -R]) i`, and the retained restored preglues `W.restored R hR`: smooth comparison maps
`toWhole R` (model fibre → restored fibre) with pointwise inverses `fromWhole R`, carrying the
shifted model planes exactly onto the restored planes on both boundary lines, with value and
derivative bounds fixed before the neck length, and with symbol defect (against the smooth weight
transition of the restored coefficient) eventually below every `ε > 0`. These are the per-patch
hypotheses of the cut-off step and of the engine. -/
structure PatchComparison {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ a F aL} {δ : ℝ} {hw : StageWeight G φ P δ} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
    (W : RetainedFrames G φ hw u v)
    (X : Bool → ℝ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2)))
    (A₀ : Lp ((Dart E → EuclideanSpace ℝ (Fin 2)) × (Dart E → EuclideanSpace ℝ (Fin 2)) ×
      (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2))) ∞
      (volume.restrict Floer.openStrip))
    (i : Fin 3) where
  /-- Comparison maps from the model fibre to the restored fibre. -/
  toWhole : ℝ → (ℝ × ℝ) →
    (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2))
  /-- Their pointwise inverses. -/
  fromWhole : ℝ → (ℝ × ℝ) →
    (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2))
  /-- Value bound of `toWhole`. -/
  bound₀ : ℝ
  /-- Derivative bound of `toWhole`. -/
  bound₁ : ℝ
  /-- Value bound of `fromWhole`. -/
  bound₂ : ℝ
  /-- Derivative bound of `fromWhole`. -/
  bound₃ : ℝ
  bound₀_nonneg : 0 ≤ bound₀
  bound₁_nonneg : 0 ≤ bound₁
  bound₂_nonneg : 0 ≤ bound₂
  bound₃_nonneg : 0 ≤ bound₃
  /-- The frame properties at every sufficiently long neck. -/
  eventually : ∀ᶠ R : ℝ in atTop, ∀ hR : W.frames.start ≤ R,
    ContDiffOn ℝ ∞ (toWhole R) (spatialSpliceFramePatch R i ∩ Floer.closedStrip) ∧
    ContDiffOn ℝ ∞ (fromWhole R) (spatialSpliceFramePatch R i ∩ Floer.closedStrip) ∧
    (∀ s,
      ((s, 0) ∈ spatialSpliceFramePatch R i → MapsTo (toWhole R (s, 0))
        (shiftedStripPlanes X ((![R, 0, -R] : Fin 3 → ℝ) i) false s)
        (restoredPlanes (W.restored R hR) false s)) ∧
      ((s, 1) ∈ spatialSpliceFramePatch R i → MapsTo (toWhole R (s, 1))
        (shiftedStripPlanes X ((![R, 0, -R] : Fin 3 → ℝ) i) true s)
        (restoredPlanes (W.restored R hR) true s))) ∧
    (∀ s,
      ((s, 0) ∈ spatialSpliceFramePatch R i → MapsTo (fromWhole R (s, 0))
        (restoredPlanes (W.restored R hR) false s)
        (shiftedStripPlanes X ((![R, 0, -R] : Fin 3 → ℝ) i) false s)) ∧
      ((s, 1) ∈ spatialSpliceFramePatch R i → MapsTo (fromWhole R (s, 1))
        (restoredPlanes (W.restored R hR) true s)
        (shiftedStripPlanes X ((![R, 0, -R] : Fin 3 → ℝ) i) true s))) ∧
    (∀ z ∈ spatialSpliceFramePatch R i ∩ Floer.closedStrip, ∀ x,
      toWhole R z (fromWhole R z x) = x) ∧
    (∀ z ∈ spatialSpliceFramePatch R i ∩ Floer.openStrip,
      ‖toWhole R z‖ ≤ bound₀ ∧ ‖fderiv ℝ (toWhole R) z‖ ≤ bound₁ ∧
        ‖fromWhole R z‖ ≤ bound₂ ∧ ‖fderiv ℝ (fromWhole R) z‖ ≤ bound₃)
  /-- The symbol defect of the uncut comparison map tends to zero on the patch. -/
  defect : ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ hR : W.frames.start ≤ R,
    ∀ᵐ z ∂(volume.restrict Floer.openStrip), z ∈ spatialSpliceFramePatch R i →
      ‖(stripSmoothWeightSpliceSymbol (spliceCoefficient (W.restored R hR)) δ z).comp
          (stripFibreJetField (toWhole R) z) -
        (toWhole R z).comp (A₀ (z + ((![R, 0, -R] : Fin 3 → ℝ) i, 0)))‖ ≤ ε

/-! ## The models -/

/-- **The exterior models of the retained family**: completed physical sections of the two strips
with the retained axes `W.axes` and with frames exactly the retained certified transports
`W.left`, `W.right`. -/
structure ExteriorModels {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ a F aL} {δ : ℝ} {hw : StageWeight G φ P δ} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
    (W : RetainedFrames G φ hw u v) where
  /-- The left model section (component `u`). -/
  left : CompletedPhysicalSection G φ W.axes u δ
  /-- The right model section (component `v`). -/
  right : CompletedPhysicalSection G φ W.axes v δ
  /-- Its frame is the retained left transport. -/
  left_frame : left.frame = W.left
  /-- Its frame is the retained right transport. -/
  right_frame : right.frame = W.right

/-- The left model symbol: directional weight `-δ`. -/
def ExteriorModels.leftSymbol {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ a F aL} {δ : ℝ} {hw : StageWeight G φ P δ} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
    {W : RetainedFrames G φ hw u v} (Mo : ExteriorModels W) :
    Lp ((Dart E → EuclideanSpace ℝ (Fin 2)) × (Dart E → EuclideanSpace ℝ (Fin 2)) ×
      (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2))) ∞
      (volume.restrict Floer.openStrip) :=
  stripDirectionalSymbol (sectionCoefficient Mo.left) (-δ)

/-- The right model symbol: directional weight `+δ`. -/
def ExteriorModels.rightSymbol {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ a F aL} {δ : ℝ} {hw : StageWeight G φ P δ} {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
    {W : RetainedFrames G φ hw u v} (Mo : ExteriorModels W) :
    Lp ((Dart E → EuclideanSpace ℝ (Fin 2)) × (Dart E → EuclideanSpace ℝ (Fin 2)) ×
      (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2))) ∞
      (volume.restrict Floer.openStrip) :=
  stripDirectionalSymbol (sectionCoefficient Mo.right) δ

/-- **A neck chart** at the middle chord: a chart of the product of spheres centred at the
(straightened, constant) middle chord point, mapping the vertex brane and the inverse-flow image
of the stage brane into the two planes of a transverse model, whose principal part is the round
product structure pushed forward at `0`. The second clause of `HeightChordAdmissible` (part of
`StageWeight`) supplies one with an invertible constant model; `selectedChart` is another one. -/
structure NeckChart {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) (s : Finset E)
    (middle : mixedStageChord G (P.data s) s) where
  /-- The chart. -/
  chart : PartialDiffeomorph (sphereProductModel (Dart E))
    𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) (Dart E → UnitSphere)
    (Dart E → EuclideanSpace ℝ (Fin 2)) ∞
  /-- The constant transverse model. -/
  model : StripTransverseModel (Dart E → EuclideanSpace ℝ (Fin 2))
  center_mem : middle.val chordStart ∈ chart.source
  center_zero : chart (middle.val chordStart) = 0
  lower_image : chart.toOpenPartialHomeomorph.IsImage G.vertexConstraint model.lowerPlane
  upper_image : chart.toOpenPartialHomeomorph.IsImage
    (chordFlow (P.data s) 0 1 ⁻¹' edgeStage s) model.upperPlane
  principal_eq : (potentialProductStructure (Dart E)).chartPushforward
    chart.toOpenPartialHomeomorph 0 = model.principal 0

/-- The neck model symbol: the constant model principal with the complete smooth weight
transition of the fixed weight `δ`. -/
def NeckChart.symbol {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ a F aL} {s : Finset E}
    {middle : mixedStageChord G (P.data s) s} (N : NeckChart P s middle) (δ : ℝ) :
    Lp ((Dart E → EuclideanSpace ℝ (Fin 2)) × (Dart E → EuclideanSpace ℝ (Fin 2)) ×
      (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2))) ∞
      (volume.restrict Floer.openStrip) :=
  stripSmoothWeightSpliceSymbol (constantStripJetSymbol (N.model.principal 0)) δ

/-! ## Package statements -/

/-- **Package X (exterior models).** For every member with its weight, every stage `s ≠ ∅` and
every broken pair, the retained family has exterior models: completed physical sections of `u` and
`v` with axes `W.axes` and frames exactly `W.left`, `W.right`. Route:
`exists_mixedStageCompatibleCoreSpatialJetBackground_of_chart_tails` with `W.left_certified` and the
end decay of `StageWeight` (third clause of `HeightChordAdmissible`, as in `exists_matchingTailC1`),
then `exists_mixedStageCompatibleCore_spatialSectionChart_of_jetBackground` (Hamiltonian
`W.hamiltonian_eq`), ends as in `exists_completedPhysicalSection_of_fredholmAt`. -/
def ExteriorModelsExist {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (s : Finset E), s ≠ ∅ →
    ∀ (input middle output : mixedStageChord G (P.data s) s)
      (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle),
      Nonempty (ExteriorModels (retainedFrames G φ hw u v))

/-- **Package D (exterior model inverses).** Given the regularity of the retained sections, every
pair of exterior models of the retained family has the two directional right inverses at weight
zero: left at directional weight `-δ`, right at `+δ`. Route: `W.axes = a` (the stage Hamiltonian
determines the axes), surjectivity of `Mo.left.linearization` at weight `δ` from `AllStripsRegular`
by `frameConjugacy` applied twice through one auxiliary tube `S₀` of `core u` with its own coefficient
domain (`b = 0`; once with `C := selectedSection`, once with `C := Mo.left`, as in
`StageRegularity/Stationary/Main.lean`); directional
Fredholmness by `isFredholm_stripJetOperator_directional_of_variablePrincipal` with the end frames of
`exists_mixedStageCompatibleCoreSpatial_endFrame` (certified `W.left`, charts and invertible constant
models at `±δ` from the second clause of `HeightChordAdmissible`, decay from the third clause);
then `exists_stripDirectional_rightInverse`. -/
def ExteriorModelInverses {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ), AllStripsRegular G φ P hw →
    ∀ (s : Finset E), s ≠ ∅ → ∀ (input middle output : mixedStageChord G (P.data s) s)
      (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)
      (Mo : ExteriorModels (retainedFrames G φ hw u v)),
      (∃ I : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ]
          StripW1p 0 Mo.left.planes 4,
        (stripJetOperator 0 Mo.left.planes 4 Mo.leftSymbol).comp I =
          ContinuousLinearMap.id ℝ _) ∧
      ∃ I : StripLp (E := Dart E → EuclideanSpace ℝ (Fin 2)) 4 →L[ℝ]
          StripW1p 0 Mo.right.planes 4,
        (stripJetOperator 0 Mo.right.planes 4 Mo.rightSymbol).comp I =
          ContinuousLinearMap.id ℝ _

/-- **Package B (exterior comparison).** For every pair of exterior models of the retained family,
the left model is comparable on the patch `s < -R/16` (shift `+R`) and the right model on the patch
`s > R/16` (shift `-R`). Intended maps: the constant fibre alignments read from `leftAlign R`,
`rightAlign R` at the base points (`left_eq`, `right_eq`, `preglue_straightened_left/right`); exact
covariance of the coefficient maps under `T ↦ T·K` (through the parametric coefficients
`principal_eq_param`, `zerothResidual_eq_param` of `Nonlinear/Lipschitz/ParamCoefficients.lean`);
defect = weight-transition term only. No regularity is used. -/
def ExteriorComparison {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (s : Finset E)
    (input middle output : mixedStageChord G (P.data s) s)
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)
    (Mo : ExteriorModels (retainedFrames G φ hw u v)),
    Nonempty (PatchComparison (retainedFrames G φ hw u v) Mo.left.planes Mo.leftSymbol 0) ∧
      Nonempty (PatchComparison (retainedFrames G φ hw u v) Mo.right.planes Mo.rightSymbol 2)

/-- **Package C1 (zeroth-order readback off a zero).** The identity
`fderiv_mixedStageCompatibleCoreSpatialZerothResidual_eq_endChart`
(`MixedStageCompatibleCoreSpatialZerothEnd.lean:77`) without its hypothesis that the centre solves
the equation at `z`: the true fibre derivative of the zeroth-order coefficient at the jet of an
arbitrary compatible core `u` in an arbitrary transport `T` equals the chart coefficient pulled back
by the rotation chart transition, plus the exact correction `v ↦ (∂ₓ (∂ₓΦ(z,x))⁻¹ v)(r)`, where
`Φ` is the coordinate tube (chart `ψ`) of the Hamiltonian-undone tube and `r` the chart
Cauchy–Riemann residual of its centre at `z`. With `r = 0` it is the published identity. Chain to
generalize: `fderiv_spatialChartCRResidual_in_frame` (`Analysis/SpatialChartCRDifferential.lean:37`),
`fderiv_spatialStripCRResidual_eq_pullbackZerothOrder`, `fderiv_geometricResidualInFrame_eq_pullback`
(`SpatialTubeFrameTransition.lean:148`), `fderiv_pairZerothResidualInFrame_eq_pullback_of_forward_flow`,
`fderiv_spatialTube_pairZerothResidual_at_frozenRoundPoint`, and the mixed-stage wrapper. -/
def ZerothReadbackWithResidual {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ (axes : Dart E → Vec3) {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)
    (T : StripProductTransport (u.straightened axes))
    {A : StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E))},
    A.hamiltonian = (mixedStageRoundData axes).hamiltonian →
    ∀ {δ : ℝ} (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
        (mixedStageCompatibleCoreSpatialPlanes G φ axes u T)),
      S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ axes u T →
    ∀ (ψ : PartialDiffeomorph (sphereProductModel (Dart E))
        𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) (Dart E → UnitSphere)
        (Dart E → EuclideanSpace ℝ (Fin 2)) ∞)
      {U : Set (ℝ × ℝ)}, IsOpen U →
      (∀ w ∈ U ∩ Floer.openStrip, stripMap (u.straightened axes) w ∈ ψ.source) →
    ∀ {Wr : Set (ℝ × (Dart E → UnitSphere))}, IsOpen Wr →
      (∀ p ∈ Wr, A.complexStructure.tangentEndomorphism p =
        (potentialProductStructure (Dart E)).toEndomorphism p.2) →
    ∀ {z : ℝ × ℝ}, z ∈ U ∩ Floer.openStrip → (z.2, S.tube (z, 0)) ∈ Wr →
    ∀ {b : RoundGraphSpatialJetFeatures E}, b = mixedStageCompatibleCoreSpatialJetAt G axes u T z →
      let K := fun w : ℝ × ℝ ↦ mixedStageCompatibleCoreRotationChartTransition G axes u ψ
        (mixedStageCompatibleCoreRotationChartParameter G axes u T
          (stripParameter w.1, chordParameter w.2))
      let H := fun w : ℝ × ℝ ↦ (K w).inverse
      let Φ := (S.undoHamiltonian A
        (SmoothTwoForm.IsSymplectic.isNondegenerate
          (sphereProductForm_isSymplectic (Dart E)))).coordinateTube ψ
      fderiv ℝ (fun x : Dart E → EuclideanSpace ℝ (Fin 2) ↦
          mixedStageCompatibleCoreSpatialZerothResidual G φ axes u A.complexStructure (b, x)) 0 =
        stripPullbackZerothOrder K H
            (stripEndChartPrincipal (potentialProductStructure (Dart E)) ψ
              (stripMap (u.straightened axes)))
            (stripEndChartZerothOrder (potentialProductStructure (Dart E)) ψ
              (stripMap (u.straightened axes))) z +
          (fderiv ℝ (fun x : Dart E → EuclideanSpace ℝ (Fin 2) ↦
              (chartFibreFDeriv Φ z x).inverse) 0).flip
            (spatialChartCRResidual Φ
              ((potentialProductStructure (Dart E)).chartPushforward ψ.toOpenPartialHomeomorph)
              (1, 0) (0, 1) z 0)

/-- **Package C2 (middle comparison).** For every member with its weight, every stage `s ≠ ∅`,
every broken pair and **every** neck chart at the middle chord, the neck model is comparable with
the retained family on the patch `|s| < 7R/16` (shift `0`). Intended map: the inverse of the
rotation chart transition of the restored core in its (spliced) transport for the chart `N.chart`;
planes by `mixedStageCompatibleCoreRotationChartTransition_maps_planes`; uniform bounds from the jet
bound `W.frames.bound` and compactness of the frame class (template
`Nonlinear/Lipschitz/CompactClass.lean`); defect from the exact principal intertwining
(`mixedStageCompatibleCoreRotationChartField_intertwines`, round structure along the core by
`exists_round_ball`), the zeroth-order readback (published identity on the plateaus, where the
preglue solves the equation; `ZerothReadbackWithResidual` on the window), and the `C¹`-smallness of
the core in the chart on the whole patch (`exists_weightedPhysicalPreglue` on the window,
`exists_matchingTailC1` on the plateaus, chart change from `selectedChart` to `N.chart`). -/
def MiddleComparison {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : Prop :=
  ∀ {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (s : Finset E), s ≠ ∅ →
    ∀ (input middle output : mixedStageChord G (P.data s) s)
      (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)
      (N : NeckChart P s middle),
      Nonempty (PatchComparison (retainedFrames G φ hw u v) N.model.planes (N.symbol δ) 1)

end JainFirst.Unconditional.StageGluing.RightInverse.Retained
