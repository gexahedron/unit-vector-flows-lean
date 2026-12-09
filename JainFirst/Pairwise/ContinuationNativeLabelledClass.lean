module

public import JainFirst.Pairwise.StripNativeLabelledClass
public import JainFirst.Floer.ContinuationCore
import all JainFirst.Pairwise.StripNativeLabelledClass
import all JainFirst.Floer.StripClassCore
import all JainFirst.StripRelativeClassSquare
import all JainFirst.StripRelativeClass

/-!
# Labelled classes of continuation strips

The actual compactified continuation map determines an integral polygon class
with both boundary labels retained. At constant ends its extended-real
compactification represents this same class. The construction depends only on
the map and its boundary conditions; its equation may have domain-dependent data.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "IntCoeffs" => ModuleCat.of ℤ ℤ
local notation "Chains" X => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of X)) IntCoeffs

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form} {L₀ L₁ : Set M}
  {input output : C(ChordInterval, M)} {xMinus xPlus : M}

private def continuationLowerSide
    (u : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output) :
    C(Convexity.StdSimplex ℝ (Fin 2), L₀) :=
  ⟨fun t ↦ ⟨u.map (coordinate 1 t, ⟨0, by simp⟩), u.atLower _⟩,
    (u.map.continuous.comp ((coordinate 1).continuous.prodMk continuous_const)).subtype_mk _⟩

private def continuationUpperSide
    (u : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output) :
    C(Convexity.StdSimplex ℝ (Fin 2), L₁) :=
  ⟨fun t ↦ ⟨u.map (coordinate 1 t, ⟨1, by simp⟩), u.atUpper _⟩,
    (u.map.continuous.comp ((coordinate 1).continuous.prodMk continuous_const)).subtype_mk _⟩

/-- The integral class of the actual continuation square, with its native
length-time orientation and its two labelled boundary sides. -/
def ContinuationStrip.polygonClass
    (u : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output) :
    PolygonClass (TopCat.of M) (stripLabels L₀ L₁) := by
  let labels := stripLabels L₀ L₁
  let lo : ↥((Chains (labels false)).X 1) := simplexChain (continuationLowerSide u)
  let hi : ↥((Chains (labels true)).X 1) := simplexChain (continuationUpperSide u)
  exact PolygonClass.ofChains (X := TopCat.of M) labels
    (simplexChain (u.map.comp lowerTriangle) - simplexChain (u.map.comp upperTriangle))
    (PolygonClass.side (X := TopCat.of M) labels false 1 lo -
      PolygonClass.side (X := TopCat.of M) labels true 1 hi)

/-- Passing an ordinary strip to continuation data preserves its literal class. -/
@[simp] theorem Strip.toContinuation_polygonClass {D₀ : StripData form}
    {x y : HamiltonianChord D₀ L₀ L₁} (u : Strip D₀ x y) :
    u.toContinuation.polygonClass = u.polygonClass := by
  unfold ContinuationStrip.polygonClass Strip.polygonClass
  rfl

/-- The actual native compactified map is a labelled square when its chords are constant. -/
def ContinuationStrip.nativeLabelledSquare (u : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (hendMinus : ∀ t, output t = xMinus) (hendPlus : ∀ t, input t = xPlus) :
    LabelledSquare (nativeTwoLabels L₀ L₁) xMinus xPlus where
  toContinuousMap := u.map
  mem_bottom := u.atLower
  mem_top := u.atUpper
  apply_left t := (u.atOutput t).trans (hendMinus t)
  apply_right t := (u.atInput t).trans (hendPlus t)

/-- The labelled square carries the actual native polygon class, with the same signed triangles. -/
theorem ContinuationStrip.nativeClassUnrelabel_polygonClass (u : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (hendMinus : ∀ t, output t = xMinus) (hendPlus : ∀ t, input t = xPlus) :
    nativeClassUnrelabel L₀ L₁ u.polygonClass =
      (u.nativeLabelledSquare hendMinus hendPlus).polygonClass := by
  unfold nativeClassUnrelabel ContinuationStrip.polygonClass LabelledSquare.polygonClass
  rw [PolygonClass.map_ofChains]
  simp only [map_sub]
  rw [PolygonClass.labelledMap_side, PolygonClass.labelledMap_side]
  have hid₀ : PolygonClass.labelRestriction
      (stripLabels L₀ L₁) (nativeTwoLabels L₀ L₁)
      (X := TopCat.of M) (Y := TopCat.of M)
      (TopCat.ofHom (ContinuousMap.id M)) finTwoEquiv.symm
      (nativeClassUnrelabel_mapsTo L₀ L₁) false = 𝟙 (TopCat.of L₀) := by
    ext
    rfl
  have hid₁ : PolygonClass.labelRestriction
      (stripLabels L₀ L₁) (nativeTwoLabels L₀ L₁)
      (X := TopCat.of M) (Y := TopCat.of M)
      (TopCat.ofHom (ContinuousMap.id M)) finTwoEquiv.symm
      (nativeClassUnrelabel_mapsTo L₀ L₁) true = 𝟙 (TopCat.of L₁) := by
    ext
    rfl
  have hsimplex {N : Type} [TopologicalSpace N] {n : ℕ}
      (f : C(Convexity.StdSimplex ℝ (Fin (n + 1)), N)) :
      simplexChain f = squareSimplexChain (X := TopCat.of N) f := rfl
  simp only [hsimplex, hid₀, hid₁, chainComplexMap_squareSimplexChain]
  rfl

/-- The native compactified map read on the extended-real strip. -/
def ContinuationStrip.extendedCompactification (u : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output) :
    C(EReal × Icc (0 : ℝ) 1, M) :=
  u.map.comp (nativeExtendedParameter.prodMap (ContinuousMap.id _))

theorem ContinuationStrip.extendedCompactification_coe (u : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (s : ℝ) (t : Icc (0 : ℝ) 1) :
    u.extendedCompactification (s, t) = stripMap u.map (s, t) := by
  simp only [ContinuationStrip.extendedCompactification, ContinuousMap.comp_apply,
    ContinuousMap.prodMap_apply, Prod.map_apply, nativeExtendedParameter_coe,
    ContinuousMap.id_apply]
  rw [stripMap, show chordParameter (t : ℝ) = t from projIcc_of_mem zero_le_one t.property]

theorem ContinuationStrip.extendedCompactification_bot (u : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (hendMinus : ∀ t, output t = xMinus) (t : Icc (0 : ℝ) 1) :
    u.extendedCompactification (⊥, t) = xMinus := by
  change u.map (nativeExtendedParameter ⊥, t) = _
  rw [nativeExtendedParameter_bot, u.atOutput, hendMinus]

theorem ContinuationStrip.extendedCompactification_top (u : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (hendPlus : ∀ t, input t = xPlus) (t : Icc (0 : ℝ) 1) :
    u.extendedCompactification (⊤, t) = xPlus := by
  change u.map (nativeExtendedParameter ⊤, t) = _
  rw [nativeExtendedParameter_top, u.atInput, hendPlus]

theorem ContinuationStrip.extendedCompactification_lower (u : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output) (e : EReal) :
    u.extendedCompactification (e, 0) ∈ nativeTwoLabels L₀ L₁ 0 := u.atLower _

theorem ContinuationStrip.extendedCompactification_upper (u : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output) (e : EReal) :
    u.extendedCompactification (e, 1) ∈ nativeTwoLabels L₀ L₁ 1 := u.atUpper _

/-- The compactification used by the radial-cap homotopy has the native integral class. -/
theorem ContinuationStrip.compactStripClass_eq_nativeClass (u : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (hendMinus : ∀ t, output t = xMinus) (hendPlus : ∀ t, input t = xPlus) :
    compactStripClass u.extendedCompactification
      (u.extendedCompactification_bot hendMinus) (u.extendedCompactification_top hendPlus)
      u.extendedCompactification_lower u.extendedCompactification_upper =
        nativeClassUnrelabel L₀ L₁ u.polygonClass := by
  let α := nativeExtendedParameter.comp stripEndParam
  have hα₀ : α 0 = 0 := by
    simp only [α, ContinuousMap.comp_apply, stripEndParam_zero, nativeExtendedParameter_bot]
    rfl
  have hα₁ : α 1 = 1 := by
    simp only [α, ContinuousMap.comp_apply, stripEndParam_one, nativeExtendedParameter_top]
    rfl
  have he : compactStripSquare u.extendedCompactification
      (u.extendedCompactification_bot hendMinus) (u.extendedCompactification_top hendPlus)
      u.extendedCompactification_lower u.extendedCompactification_upper =
        (u.nativeLabelledSquare hendMinus hendPlus).reparam α (ContinuousMap.id _)
          hα₀ hα₁ rfl rfl := by
    apply labelledSquare_ext
    rfl
  rw [compactStripClass, he, u.nativeClassUnrelabel_polygonClass hendMinus hendPlus]
  exact ((u.nativeLabelledSquare hendMinus hendPlus).labelledHomotopic_reparam
    α (ContinuousMap.id _) hα₀ hα₁ rfl rfl).polygonClass_eq.symm

end JainFirst.Floer
