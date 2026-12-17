module

public import JainFirst.Unconditional.CylindricalRegularity.Cross.Main
public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.Main

/-!
# Regularity of the cross strips of the cylindrical members: closing statements

Coordinator module (5 Dec 2026) joining the two packages of this round.

* `residual_cross_levelRegular` — **reference-independent form.** For an admissible family `F` on the buffered
  window over any zero-Hamiltonian baseline, with literal boundary embeddings of the incoming lower graph and of the
  upper trace, finitely many baseline incoming chords and a physical-section atlas in one window fixed before the
  parameter: for every weight inside that window and inside the window of a member selection, residually many
  parameters make every cross strip of the member regular for that selection (`CrossBlock.LevelRegular`). It is
  `Cross.residual_cross_of_atlas` followed by `Conjugacy.levelRegular_of_actualStripStateRegular`; nothing in it
  refers to the end reference paths over which the baseline was built.
* `crossRegularity : CrossRegularity …` — the frozen package of `Interfaces.lean` for the retained families over
  the fixed aligned references, with no hypothesis: `Cross.crossActualRegularity` and `selectionConjugacy`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CylindricalRegularity

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.NativeInterface.V2
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.NativeCylindricalAdmissible JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

section Generic

variable {D : Type} [Fintype D] {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  {base : StripData (form D)} (hBase : ∀ t x, base.hamiltonian (t, x) = 0)
  (F : Family D (bufferedWindow W) base)
  {P' : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))} {rest : Set (D → UnitSphere)}

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Model D) ∞ N₀ (Target D)) (j₁ : SmoothEmbedding I₁ (Model D) ∞ N₁ (Target D))
  (hRange₀ : range j₀ = cobordismFixedBoundaryLower (bufferedWindow W).incomingProfile P')
  (hRange₁ : range j₁ = cobordismFixedBoundaryUpper hR rest)

include hBase in
/-- **Cross strips, reference-independent form.** Let `F` be an admissible family on the buffered window over a
zero-Hamiltonian baseline, with literal boundary embeddings `j₀, j₁` of the incoming lower graph and the upper
trace, finitely many baseline incoming chords, and a physical-section atlas in one window `(r, η)` for every strip
of every member. Let `sel` be a selection of the `CrossBlock` type on every member in a window `(r', η')`. Then for
every weight `0 < δ < min η η'`, residually many parameters `b` make every cross strip of `F.data b` regular for
`sel b`. -/
theorem residual_cross_levelRegular
    [Finite (HamiltonianChord base (cobordismFixedBoundaryLower (bufferedWindow W).incomingProfile P')
      (cobordismFixedBoundaryUpper hR rest))]
    {r η : ℝ} (hr : 0 < r) (hηr : η ≤ r)
    (hSec : ∀ (k : HilbertParameters)
      {input output : HamiltonianChord (F.data k)
        (cobordismFixedBoundaryLower (bufferedWindow W).incomingProfile P')
        (cobordismFixedBoundaryUpper hR rest)}
      (u : Strip (F.data k) input output),
      Nonempty (MixedStageCobordismFamilyPhysicalSections D j₀ j₁ u
        (fun t ↦ mixedStageCobordismRelative_mem_range_of_eq j₀ hRange₀ (u.atLower t))
        (fun t ↦ mixedStageCobordismRelative_mem_range_of_eq j₁ hRange₁ (u.atUpper t)) r η))
    {r' η' : ℝ}
    (sel : ∀ b : HilbertParameters,
      MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ (F.data b) r' η')
    {δ : ℝ} (hδ : 0 < δ) (hδη : δ < η) (hδη' : δ < η') :
    ∀ᶠ b in residual HilbertParameters,
      ∀ {input output : HamiltonianChord (F.data b)
          (cobordismFixedBoundaryLower (bufferedWindow W).incomingProfile P')
          (cobordismFixedBoundaryUpper hR rest)}
        (u : Strip (F.data b) input output), StripClass.cross.mem u →
        CrossBlock.LevelRegular D j₀ j₁ hRange₀ hRange₁ (sel b) δ u := by
  filter_upwards [Cross.residual_cross_of_atlas W hBase F j₀ j₁ hRange₀ hRange₁ hr hηr hSec hδ hδη] with b hb
  intro input output u hu
  have hZero : ∀ t x, (F.data b).hamiltonian (t, x) = 0 := fun t x ↦ by
    rw [F.sameHamiltonian b]
    exact hBase t x
  exact Conjugacy.levelRegular_of_actualStripStateRegular _ _ _ _ _ (sel b) hZero hδ hδη' u (hb u hu)

end Generic

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)

local instance crossClosingChartedInst : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance crossClosingManifoldInst : IsManifold 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- **`CrossRegularity`** (frozen package of `Interfaces.lean`, no hypothesis): for the retained height and the
retained admissible families over the fixed aligned references, a cap, and below it residually many parameters make
every cross strip of the member regular for every member selection, for both profiles. -/
theorem crossRegularity : CrossRegularity G φ edge hRef upper hUpper hR W :=
  crossRegularity_of_crossActual G φ edge hRef upper hUpper hR W
    (Cross.crossActualRegularity G φ edge hRef upper hUpper hR W)

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.crossRegularity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms crossRegularity

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.residual_cross_levelRegular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms residual_cross_levelRegular

end JainFirst.Unconditional.CylindricalRegularity
