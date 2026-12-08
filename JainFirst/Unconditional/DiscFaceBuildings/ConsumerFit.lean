module

public import JainFirst.Unconditional.DiscFaceBuildings.Main
public import JainFirst.Unconditional.DiscGaugeClauses.Main
import all JainFirst.Floer.UnaryStripPerturbations

/-!
# Consumer fit: the face buildings in the shape consumed by the minimal-disc convergence clauses

Blueprint action `ordinary-low-dimensional-compactification--disc-face-buildings`.

The published gauge-clause theorem of the sibling action `…--disc-gauge-clauses`
(`DiscGaugeClauses.gaugeClauses_discBuilding_of_mem_side`) applies to every valid two-component
building with root `.main 1 X x z d′ w`, disc child `.disc l δ` and node `.node q 1`. The face data
of this action have exactly that shape (`discFaceData_component_zero`, `discFaceData_component_one`)
with the recorded unary presentation `X = ![a, b]`, `x = unaryInputs D a b z`; so the SAME retained
face data, with the same domain, flag and normalized disc, satisfy those clauses for the recorded
gauges: `faceData_gaugeClauses`.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscFaceBuildings

open JainFirst.Floer JainFirst.Floer.UnaryStrip JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {μ : ∀ a, DiscClass (L a) → ℤ}

/-- **The face data meet the published gauge clauses.** For a face `f` at the chord `z` (with its
recorded unary presentation), every unary domain `d`, every flag `q` on the side of `f`, every
normalized representative `v`, and every sequence `u` of unary configurations from `z` to `z`: with
`c`, `σ`, `ε > 0`, `ε → 0` and `σ - c → s(q)` (the strip length of `q`), the gauges
`DiscGaugeClauses.discBuildingGauges u d c σ t₀ ε` (`t₀` the strip time of the side of `f`) satisfy
the gauge clauses of `ParametrizedConverges` for the face data. -/
theorem faceData_gaugeClauses (hI : DiscFaceInputs D J μ) {a b : O} {z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b z z) (d : PolygonDomain 1) {q : ℂ}
    (hq : q ∈ d.side (faceSideIndex f)) (v : FaceRep f)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b z) z) (c σ ε : ℕ → ℝ)
    (hε : ∀ m, 0 < ε m) (hε0 : Tendsto ε atTop (𝓝 0))
    (hs : Tendsto (fun m ↦ σ m - c m) atTop (𝓝 (unaryStripCoordinate d q).1)) :
    DiscGaugeClauses.GaugeClauses D J ![a, b] (unaryInputs D a b z) z u
      (faceParametrized hI f d hq v)
      (DiscGaugeClauses.discBuildingGauges u d c σ (sideTime (faceUpper f)) ε) := by
  have hst : unaryStripCoordinate d q = ((unaryStripCoordinate d q).1, sideTime (faceUpper f)) :=
    Prod.ext rfl (unaryTime_of_mem_sideIndex hq)
  exact DiscGaugeClauses.gaugeClauses_discBuilding_of_mem_side u
    (discFaceData_component_zero D J hI.markedStripData hI.closed z d q _ _)
    (discFaceData_component_one D J hI.markedStripData hI.closed z d q _ _) hq hst rfl
    (faceData_valid hI f d hq v) c σ ε hε hε0 hs

end JainFirst.Unconditional.DiscFaceBuildings
