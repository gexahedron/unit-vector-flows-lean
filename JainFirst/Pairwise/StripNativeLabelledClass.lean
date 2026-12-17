module

public import JainFirst.Floer.StripClassCore
public import JainFirst.Floer.StripParameterTopology
public import JainFirst.Floer.Cards.PolygonMapCore
public import JainFirst.StripCapsHomotopy
public import JainFirst.StripEndConvergence
import all JainFirst.Floer.StripClassCore
import all JainFirst.StripRelativeClassSquare
import all JainFirst.StripRelativeClass
import all JainFirst.StripCapsHomotopy

/-!
# The labelled class of a native strip with constant ends

The native compactified square and the extended-real compactification used by
the radial-cap construction differ only by an endpoint-preserving change of
the length parameter. Their integral labelled classes agree. The two boundary
labels are retained by a bijective reindexing between `Bool` and `Fin 2`.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {M : Type} [TopologicalSpace M]

private theorem labelledSquare_ext {L : Fin 2 → Set M} {xm xp : M}
    {w v : LabelledSquare L xm xp} (h : w.toContinuousMap = v.toContinuousMap) : w = v := by
  cases w
  cases v
  cases h
  rfl

/-- The two native boundary labels, indexed in the order of a labelled square. -/
@[expose]
def nativeTwoLabels (L₀ L₁ : Set M) : Fin 2 → Set M :=
  stripLabels L₀ L₁ ∘ finTwoEquiv

private theorem nativeClassUnrelabel_mapsTo (L₀ L₁ : Set M) (b : Bool) :
    MapsTo (TopCat.ofHom (ContinuousMap.id M)) (stripLabels L₀ L₁ b)
      (nativeTwoLabels L₀ L₁ (finTwoEquiv.symm b)) := by
  intro y hy
  change y ∈ stripLabels L₀ L₁ (finTwoEquiv (finTwoEquiv.symm b))
  rwa [Equiv.apply_symm_apply]

/-- Reindex the native integral class without identifying its two boundary labels. -/
def nativeClassUnrelabel (L₀ L₁ : Set M) :
    PolygonClass (TopCat.of M) (stripLabels L₀ L₁) ⟶
      PolygonClass (TopCat.of M) (nativeTwoLabels L₀ L₁) :=
  PolygonClass.map (stripLabels L₀ L₁) (nativeTwoLabels L₀ L₁)
    (X := TopCat.of M) (Y := TopCat.of M)
    (TopCat.ofHom (ContinuousMap.id _)) finTwoEquiv.symm (nativeClassUnrelabel_mapsTo L₀ L₁)

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁} {xMinus xPlus : M}

/-- The actual native compactified map is a labelled square when its chords are constant. -/
def Strip.nativeLabelledSquare (u : Strip D input output)
    (hendMinus : ∀ t, output.val t = xMinus) (hendPlus : ∀ t, input.val t = xPlus) :
    LabelledSquare (nativeTwoLabels L₀ L₁) xMinus xPlus where
  toContinuousMap := u.map
  mem_bottom := u.atLower
  mem_top := u.atUpper
  apply_left t := (u.atOutput t).trans (hendMinus t)
  apply_right t := (u.atInput t).trans (hendPlus t)

/-- The labelled square carries the actual native polygon class, with the same signed triangles. -/
theorem Strip.nativeClassUnrelabel_polygonClass (u : Strip D input output)
    (hendMinus : ∀ t, output.val t = xMinus) (hendPlus : ∀ t, input.val t = xPlus) :
    nativeClassUnrelabel L₀ L₁ u.polygonClass =
      (u.nativeLabelledSquare hendMinus hendPlus).polygonClass := by
  unfold nativeClassUnrelabel Strip.polygonClass LabelledSquare.polygonClass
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

section Compactification

private theorem parameter_compactification :
    ∃ v : C(EReal × Icc (0 : ℝ) 1, ChordInterval),
      (∀ s : ℝ, ∀ t, v (s, t) = stripParameter s) ∧
        (∀ t, v (⊥, t) = chordStart) ∧ (∀ t, v (⊤, t) = chordFinish) :=
  exists_continuous_stripCompactification
    (continuous_stripParameter.comp continuous_fst).continuousOn
    (stripParameter_tendsto_atBot.tendstoUniformlyOn_const _)
    (stripParameter_tendsto_atTop.tendstoUniformlyOn_const _)

/-- The native compactifying length parameter, including its two ideal endpoints. -/
def nativeExtendedParameter : C(EReal, ChordInterval) :=
  parameter_compactification.choose.comp
    ⟨fun e ↦ (e, 0), continuous_id.prodMk continuous_const⟩

@[simp] theorem nativeExtendedParameter_coe (s : ℝ) :
    nativeExtendedParameter (s : EReal) = stripParameter s :=
  parameter_compactification.choose_spec.1 s 0

@[simp] theorem nativeExtendedParameter_bot : nativeExtendedParameter ⊥ = chordStart :=
  parameter_compactification.choose_spec.2.1 0

@[simp] theorem nativeExtendedParameter_top : nativeExtendedParameter ⊤ = chordFinish :=
  parameter_compactification.choose_spec.2.2 0

/-- The native compactified map read on the extended-real strip. -/
def Strip.extendedCompactification (u : Strip D input output) :
    C(EReal × Icc (0 : ℝ) 1, M) :=
  u.map.comp (nativeExtendedParameter.prodMap (ContinuousMap.id _))

theorem Strip.extendedCompactification_coe (u : Strip D input output)
    (s : ℝ) (t : Icc (0 : ℝ) 1) :
    u.extendedCompactification (s, t) = stripMap u.map (s, t) := by
  simp only [Strip.extendedCompactification, ContinuousMap.comp_apply,
    ContinuousMap.prodMap_apply, Prod.map_apply, nativeExtendedParameter_coe,
    ContinuousMap.id_apply]
  rw [stripMap, show chordParameter (t : ℝ) = t from projIcc_of_mem zero_le_one t.property]

theorem Strip.extendedCompactification_bot (u : Strip D input output)
    (hendMinus : ∀ t, output.val t = xMinus) (t : Icc (0 : ℝ) 1) :
    u.extendedCompactification (⊥, t) = xMinus := by
  change u.map (nativeExtendedParameter ⊥, t) = _
  rw [nativeExtendedParameter_bot, u.atOutput, hendMinus]

theorem Strip.extendedCompactification_top (u : Strip D input output)
    (hendPlus : ∀ t, input.val t = xPlus) (t : Icc (0 : ℝ) 1) :
    u.extendedCompactification (⊤, t) = xPlus := by
  change u.map (nativeExtendedParameter ⊤, t) = _
  rw [nativeExtendedParameter_top, u.atInput, hendPlus]

theorem Strip.extendedCompactification_lower (u : Strip D input output) (e : EReal) :
    u.extendedCompactification (e, 0) ∈ nativeTwoLabels L₀ L₁ 0 := u.atLower _

theorem Strip.extendedCompactification_upper (u : Strip D input output) (e : EReal) :
    u.extendedCompactification (e, 1) ∈ nativeTwoLabels L₀ L₁ 1 := u.atUpper _

/-- The compactification used by the radial-cap homotopy has the native integral class. -/
theorem Strip.compactStripClass_eq_nativeClass (u : Strip D input output)
    (hendMinus : ∀ t, output.val t = xMinus) (hendPlus : ∀ t, input.val t = xPlus) :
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

end Compactification

end JainFirst.Floer
