module

public import JainFirst.Unconditional.CylindricalRegularity.Assembly
public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.Bridge
public import JainFirst.Pairwise.CobordismFixedBoundaryFullAmbientNorm

/-!
# Package X5 closed: `SelectionConjugacy`

* `Conjugacy.levelRegular_of_actualStripStateRegular`: for **any** zero-Hamiltonian strip datum `A` on
  the fixed-boundary cobordism ambient `CobordismFixedBoundaryAmbient (D → UnitSphere)`, any two embedded
  branes `j₀, j₁` and any `CrossBlock` selection, regularity of an actual strip in some realized native
  chart (`ActualStripStateRegular` with the two literal embedding branes) gives
  `CrossBlock.LevelRegular` at the same strip and weight (`0 < δ < η`). It is the instance of the generic
  `Conjugacy.surjective_linearization_of_actualStripStateRegular` (`Bridge.lean`) with the maintained
  ambient inclusion (isometric differential: `norm_mfderiv_cobordismFixedBoundary_fullAmbientInclusion`).
* `selectionConjugacy : SelectionConjugacy G φ edge hRef upper hUpper hR W` — the frozen statement of
  `Interfaces.lean`, no extra hypothesis. The only property of the retained admissible family used is
  the zero Hamiltonian of its members (`Family.sameHamiltonian` and the definitional zero Hamiltonian of
  `actualSharedData`).
* Consumer fits: `classRegularity_of_actualClass`, `crossRegularity_of_crossActual`,
  `stationaryRegularity_of_stationaryActual`, `allStripRegularity_of_actualSubpackages` (the bridge
  hypothesis of `Assembly.lean` discharged).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CylindricalRegularity.Conjugacy

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
  JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false

section CrossBlockForm

variable (D : Type) [Fintype D]

local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData (nativeForm D)} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ A r η)

/-- **Chart independence for the `CrossBlock` selections.** -/
theorem levelRegular_of_actualStripStateRegular (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    {δ : ℝ} (hδ : 0 < δ) (hδη : δ < η) {input output : HamiltonianChord A L₀ L₁}
    (u : Strip A input output)
    (hreg : ActualStripStateRegular (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁) δ u) :
    CrossBlock.LevelRegular D j₀ j₁ hRange₀ hRange₁ selection δ u := by
  obtain ⟨C, hC⟩ := (CrossBlock.family D j₀ j₁ hRange₀ hRange₁ selection u).weighted δ hδ.le hδη
  exact ⟨C, hC, surjective_linearization_of_actualStripStateRegular
    (norm_mfderiv_cobordismFixedBoundary_fullAmbientInclusion D) hZero u _ _ C hC.fredholm hreg⟩

end CrossBlockForm

end JainFirst.Unconditional.CylindricalRegularity.Conjugacy

namespace JainFirst.Unconditional.CylindricalRegularity

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.NativeInterface.V2
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.NativeCylindricalAdmissible

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- **Package X5: `SelectionConjugacy`** (frozen statement of `Interfaces.lean`, no extra hypothesis). -/
theorem selectionConjugacy : SelectionConjugacy G φ edge hRef upper hUpper hR W := by
  intro a profile hprofile s F r η sel δ hδ hδη b input output u hreg
  have hZero : ∀ t x, (F.data b).hamiltonian (t, x) = 0 := fun t x ↦ by
    rw [F.sameHamiltonian b]
    rfl
  exact Conjugacy.levelRegular_of_actualStripStateRegular _ _ _ _ _ (sel b) hZero hδ hδη u hreg

/-- The bridge hypothesis of `classRegularity_of_actual` is discharged. -/
theorem classRegularity_of_actualClass (cls : StripClass)
    (hA : ActualClassRegularity G φ edge hRef upper hUpper hR W cls) :
    ClassRegularity G φ edge hRef upper hUpper hR W cls :=
  classRegularity_of_actual G φ edge hRef upper hUpper hR W cls hA
    (selectionConjugacy G φ edge hRef upper hUpper hR W)

/-- **Package X from X1–X4** (X5 proved). -/
theorem crossRegularity_of_crossActual
    (hA : CrossActualRegularity G φ edge hRef upper hUpper hR W) :
    CrossRegularity G φ edge hRef upper hUpper hR W :=
  crossRegularity_of_actual G φ edge hRef upper hUpper hR W hA
    (selectionConjugacy G φ edge hRef upper hUpper hR W)

/-- **Package S from S1** (X5 proved). -/
theorem stationaryRegularity_of_stationaryActual
    (hA : StationaryActualRegularity G φ edge hRef upper hUpper hR W) :
    StationaryRegularity G φ edge hRef upper hUpper hR W :=
  stationaryRegularity_of_actual G φ edge hRef upper hUpper hR W hA
    (selectionConjugacy G φ edge hRef upper hUpper hR W)

/-- **The action from the remaining sub-packages** (X5 proved). -/
theorem allStripRegularity_of_actualSubpackages
    (hX : CrossActualRegularity G φ edge hRef upper hUpper hR W)
    (hS : StationaryActualRegularity G φ edge hRef upper hUpper hR W)
    (hE : EndDataRegularity G φ edge hRef upper hUpper hR)
    (hT : DiagonalTransfer G φ edge hRef upper hUpper hR W) :
    AllStripRegularity G φ edge hRef upper hUpper hR W :=
  allStripRegularity_of_subpackages G φ edge hRef upper hUpper hR W hX hS
    (selectionConjugacy G φ edge hRef upper hUpper hR W) hE hT

end JainFirst.Unconditional.CylindricalRegularity
