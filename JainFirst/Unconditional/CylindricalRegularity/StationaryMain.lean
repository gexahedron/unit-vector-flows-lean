module

public import JainFirst.Unconditional.CylindricalRegularity.Stationary.Main
public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.Main

/-!
# Regularity of the stationary strips of the cylindrical members: closing statements

Coordinator module (5 Dec 2026) joining the stationary package with the chart transfer.

* `family_stationary_levelRegular` — **reference-independent form.** For an admissible family `F` over any
  zero-Hamiltonian baseline, with Lagrangian embedded sides, finitely many baseline chords, transverse
  intersections and baseline chords avoiding the closure of the free region: one cap `β > 0`, chosen before the
  selection, such that for every member selection in a window `(r', η')` and every weight `0 < δ < min β η'`,
  every stationary strip of **every** member is regular for the selection (`CrossBlock.LevelRegular`). It is
  `Stationary.family_stationary_cap` followed by `Conjugacy.levelRegular_of_actualStripStateRegular`; nothing in
  it refers to the end reference paths over which the baseline was built.
* `stationaryRegularity : StationaryRegularity …` — the frozen package of `Interfaces.lean` for the retained
  families over the fixed aligned references, with no hypothesis: `Stationary.stationaryActualRegularity` and
  `selectionConjugacy`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Module Set TauCeti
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
set_option linter.unusedSectionVars false

section GenericFamily

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {D : Type} [Fintype D]

local instance : IsManifold (sphereProductModel D) ∞ (D → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

variable {R : ℝ} {hR : 0 < R} {W : NativeCylindricalTestWindow hR} {base : StripData (form D)}
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- **Stationary strips, reference-independent form.** For an admissible family `F` over a zero-Hamiltonian
baseline, literal Lagrangian embedded sides `j₀, j₁` with ranges `L₀, L₁`, finitely many baseline chords,
transverse intersections of the two sides, and baseline chords avoiding the closure of the free region: one cap
`β > 0`, chosen before the selection, such that for every selection of the `CrossBlock` type on every member in a
window `(r', η')` and every weight `0 < δ < β`, `δ < η'`, every stationary strip of every member `F.data b` is
regular for `sel b`. -/
theorem family_stationary_levelRegular (hBase : ∀ t x, base.hamiltonian (t, x) = 0) (F : Family D W base)
    (j₀ : SmoothEmbedding I₀ (Model D) ∞ N₀ (Target D))
    (j₁ : SmoothEmbedding I₁ (Model D) ∞ N₁ (Target D))
    {L₀ L₁ : Set (Target D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
    (hL₀ : (form_isSymplectic D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (form_isSymplectic D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    [Finite (HamiltonianChord base L₀ L₁)]
    (hTrans : ∀ p q, j₀ p = j₁ q →
      IsCompl (LinearMap.range (mfderiv I₀ (Model D) j₀ p).toLinearMap)
        (LinearMap.range (mfderiv I₁ (Model D) j₁ q).toLinearMap))
    (hProt : ∀ (c : HamiltonianChord base L₀ L₁) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      (t, c.val chordStart) ∉ closure (freeRegion D W)) :
    ∃ β > (0 : ℝ), ∀ {r' η' : ℝ}
      (sel : ∀ b : HilbertParameters,
        MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ (F.data b) r' η')
      (δ : ℝ), 0 < δ → δ < β → δ < η' → ∀ (b : HilbertParameters)
      {input output : HamiltonianChord (F.data b) L₀ L₁} (u : Strip (F.data b) input output),
      ¬ u.Nonstationary →
      CrossBlock.LevelRegular D j₀ j₁ hRange₀ hRange₁ (sel b) δ u := by
  obtain ⟨β, hβ, hreg⟩ :=
    Stationary.family_stationary_cap hBase F j₀ j₁ hRange₀ hRange₁ hL₀ hL₁ hTrans hProt
  refine ⟨β, hβ, fun sel δ hδ hδβ hδη b input output u hu ↦ ?_⟩
  have hZero : ∀ t x, (F.data b).hamiltonian (t, x) = 0 := fun t x ↦ by
    rw [F.sameHamiltonian b]
    exact hBase t x
  exact Conjugacy.levelRegular_of_actualStripStateRegular _ _ _ _ _ (sel b) hZero hδ hδη u
    (hreg δ hδ hδβ b u hu)

end GenericFamily

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)

local instance stationaryClosingChartedInst : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance stationaryClosingManifoldInst : IsManifold 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- **`StationaryRegularity`** (frozen package of `Interfaces.lean`, no hypothesis): for the retained height and
the retained admissible families over the fixed aligned references, a cap, and below it every stationary strip of
the member is regular for every member selection, for both profiles (for every parameter). -/
theorem stationaryRegularity : StationaryRegularity G φ edge hRef upper hUpper hR W :=
  stationaryRegularity_of_stationaryActual G φ edge hRef upper hUpper hR W
    (Stationary.stationaryActualRegularity G φ edge hRef upper hUpper hR W)

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.stationaryRegularity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stationaryRegularity

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.family_stationary_levelRegular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms family_stationary_levelRegular

end JainFirst.Unconditional.CylindricalRegularity
