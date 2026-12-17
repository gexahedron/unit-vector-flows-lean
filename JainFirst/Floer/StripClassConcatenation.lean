module

public import JainFirst.Native.BlockG2SquareMapClass
public import JainFirst.Floer.StripClassCore
import all JainFirst.Native.BlockG2SquareMapClass
import all JainFirst.Native.BlockG2ClassSubdivision
import all JainFirst.StripRelativeClassSquareCore
import all JainFirst.Floer.StripClassCore

/-!
# Sewing the integral classes of Hamiltonian strips

The matching end is a complete Hamiltonian chord, not necessarily a constant
point. Concatenation is performed in the space of continuous transverse paths.
Its integral class is computed from its actual compactified map and retained
horizontal boundary labels. Analytic gluing and its compactification remain
separate constructions.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped ContDiff Manifold unitInterval Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "SI" => unitInterval

variable {M : Type} [TopologicalSpace M] (L₀ L₁ : Set M)

/-- The two horizontal labels, indexed in the order used by square subdivision. -/
abbrev squareBoundaryLabels : Fin 2 → Set M := stripLabels L₀ L₁ ∘ finTwoEquiv

/-- Relabel the two genuine horizontal chains without changing their ambient map. -/
def squareBoundaryRelabel :
    PolygonClass (TopCat.of M) (squareBoundaryLabels L₀ L₁) ⟶
      PolygonClass (TopCat.of M) (stripLabels L₀ L₁) :=
  PolygonClass.map (squareBoundaryLabels L₀ L₁) (stripLabels L₀ L₁)
    (X := TopCat.of M) (Y := TopCat.of M)
    (TopCat.ofHom (ContinuousMap.id _)) finTwoEquiv (fun _ _ h ↦ h)

/-- The actual two-triangle class of a continuous square; the vertical ends stay open. -/
def openSquareClass (F : C(SI × SI, M))
    (h₀ : ∀ s, F (s, 0) ∈ L₀) (h₁ : ∀ s, F (s, 1) ∈ L₁) :
    PolygonClass (TopCat.of M) (stripLabels L₀ L₁) :=
  squareBoundaryRelabel L₀ L₁
    (JainFirst.Native.BlockG2.squareMapClass (squareBoundaryLabels L₀ L₁) F h₀ h₁)

/-- The exact integral class adds under source subdivision, with no end constancy
or analytic class-conservation assumption. -/
theorem openSquareClass_subdivision (F : C(SI × SI, M))
    (h₀ : ∀ s, F (s, 0) ∈ L₀) (h₁ : ∀ s, F (s, 1) ∈ L₁) :
    openSquareClass L₀ L₁ F h₀ h₁ =
      openSquareClass L₀ L₁ (F.comp (JainFirst.Native.BlockG2.halfSquare false))
        (JainFirst.Native.BlockG2.halfMap_lower (squareBoundaryLabels L₀ L₁) F h₀ false)
        (JainFirst.Native.BlockG2.halfMap_upper (squareBoundaryLabels L₀ L₁) F h₁ false) +
      openSquareClass L₀ L₁ (F.comp (JainFirst.Native.BlockG2.halfSquare true))
        (JainFirst.Native.BlockG2.halfMap_lower (squareBoundaryLabels L₀ L₁) F h₀ true)
        (JainFirst.Native.BlockG2.halfMap_upper (squareBoundaryLabels L₀ L₁) F h₁ true) := by
  unfold openSquareClass
  rw [JainFirst.Native.BlockG2.squareMapClass_subdivision, map_add]

private theorem openSquareClass_congr {F G : C(SI × SI, M)}
    {h₀ : ∀ s, F (s, 0) ∈ L₀} {h₁ : ∀ s, F (s, 1) ∈ L₁}
    {k₀ : ∀ s, G (s, 0) ∈ L₀} {k₁ : ∀ s, G (s, 1) ∈ L₁} (h : F = G) :
    openSquareClass L₀ L₁ F h₀ h₁ = openSquareClass L₀ L₁ G k₀ k₁ := by
  subst G
  rfl

variable {L₀ L₁}

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {Iₘ : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold Iₘ ∞ M]
  {form : SmoothTwoForm Iₘ M} {D : StripData form}
  {input middle output : HamiltonianChord D L₀ L₁}

/-- The generic square-class construction agrees with the existing native strip class. -/
theorem Strip.openSquareClass_eq (u : Strip D input output) :
    openSquareClass L₀ L₁ u.map u.atLower u.atUpper = u.polygonClass := by
  unfold openSquareClass squareBoundaryRelabel JainFirst.Native.BlockG2.squareMapClass
  simp only [JainFirst.Native.BlockG2.areaChain, JainFirst.Native.BlockG2.edgeChain,
    map_sub, chainComplexMap_squareSimplexChain]
  rw [PolygonClass.map_ofChains]
  simp only [map_sub]
  rw [PolygonClass.labelledMap_side (X := TopCat.of M) (Y := TopCat.of M),
    PolygonClass.labelledMap_side (X := TopCat.of M) (Y := TopCat.of M)]
  have hid (j : Fin 2) : PolygonClass.labelRestriction (squareBoundaryLabels L₀ L₁)
      (stripLabels L₀ L₁) (X := TopCat.of M) (Y := TopCat.of M)
      (TopCat.ofHom (ContinuousMap.id _)) finTwoEquiv (fun _ _ h ↦ h) j =
        𝟙 (TopCat.of (squareBoundaryLabels L₀ L₁ j)) := by
    ext
    rfl
  simp only [hid, chainComplexMap_squareSimplexChain]
  rfl

/-- A compactified Hamiltonian strip is a path of transverse paths with its actual chords
as endpoints. This requires no zero-Hamiltonian hypothesis. -/
def Strip.compactifiedPath (u : Strip D input output) : Path output.val input.val where
  toContinuousMap := u.map.curry
  source' := by ext t; exact u.atOutput t
  target' := by ext t; exact u.atInput t

/-- Sew two actual compactified strips along their entire shared Hamiltonian chord. -/
def Strip.concatenationMap (u : Strip D middle output) (v : Strip D input middle) :
    C(SI × SI, M) :=
  ((u.compactifiedPath).trans (v.compactifiedPath)).toContinuousMap.uncurry

theorem Strip.concatenationMap_lower (u : Strip D middle output)
    (v : Strip D input middle) (s : SI) : u.concatenationMap v (s, 0) ∈ L₀ := by
  change (((u.compactifiedPath).trans (v.compactifiedPath)) s) 0 ∈ L₀
  rw [Path.trans_apply]
  split_ifs
  · exact u.atLower _
  · exact v.atLower _

theorem Strip.concatenationMap_upper (u : Strip D middle output)
    (v : Strip D input middle) (s : SI) : u.concatenationMap v (s, 1) ∈ L₁ := by
  change (((u.compactifiedPath).trans (v.compactifiedPath)) s) 1 ∈ L₁
  rw [Path.trans_apply]
  split_ifs
  · exact u.atUpper _
  · exact v.atUpper _

/-- The negative end of the sewn square is the original output chord. -/
@[simp] theorem Strip.concatenationMap_start (u : Strip D middle output)
    (v : Strip D input middle) (t : SI) :
    u.concatenationMap v (0, t) = output.val t := by
  change (((u.compactifiedPath).trans (v.compactifiedPath)) 0) t = _
  rw [Path.source]

/-- The positive end of the sewn square is the original input chord. -/
@[simp] theorem Strip.concatenationMap_finish (u : Strip D middle output)
    (v : Strip D input middle) (t : SI) :
    u.concatenationMap v (1, t) = input.val t := by
  change (((u.compactifiedPath).trans (v.compactifiedPath)) 1) t = _
  rw [Path.target]

/-- The left half of the sewn map is exactly the first native compactification. -/
theorem Strip.concatenationMap_comp_half_false (u : Strip D middle output)
    (v : Strip D input middle) :
    (u.concatenationMap v).comp (JainFirst.Native.BlockG2.halfSquare false) = u.map := by
  apply ContinuousMap.ext
  rintro ⟨s, t⟩
  change (((u.compactifiedPath).trans (v.compactifiedPath))
    (JainFirst.Native.BlockG2.halfInterval false s)) t = (u.compactifiedPath s) t
  have hhalf : (JainFirst.Native.BlockG2.halfInterval false s : ℝ) ≤ 1 / 2 := by
    change (s : ℝ) / 2 ≤ 1 / 2
    linarith [s.property.2]
  have he := congrArg (fun f : C(SI, M) ↦ f t)
    (Path.extend_trans_of_le_half (u.compactifiedPath) (v.compactifiedPath) hhalf)
  rw [Path.extend_apply _ (JainFirst.Native.BlockG2.halfInterval false s).property] at he
  have hparam : 2 * (JainFirst.Native.BlockG2.halfInterval false s : ℝ) = (s : ℝ) := by
    change 2 * ((s : ℝ) / 2) = (s : ℝ)
    ring
  rw [hparam, Path.extend_apply _ s.property] at he
  exact he

/-- The right half of the sewn map is exactly the second native compactification. -/
theorem Strip.concatenationMap_comp_half_true (u : Strip D middle output)
    (v : Strip D input middle) :
    (u.concatenationMap v).comp (JainFirst.Native.BlockG2.halfSquare true) = v.map := by
  apply ContinuousMap.ext
  rintro ⟨s, t⟩
  change (((u.compactifiedPath).trans (v.compactifiedPath))
    (JainFirst.Native.BlockG2.halfInterval true s)) t = (v.compactifiedPath s) t
  have hhalf : 1 / 2 ≤ (JainFirst.Native.BlockG2.halfInterval true s : ℝ) := by
    change 1 / 2 ≤ ((s : ℝ) + 1) / 2
    linarith [s.property.1]
  have he := congrArg (fun f : C(SI, M) ↦ f t)
    (Path.extend_trans_of_half_le (u.compactifiedPath) (v.compactifiedPath) hhalf)
  rw [Path.extend_apply _ (JainFirst.Native.BlockG2.halfInterval true s).property] at he
  have hparam : 2 * (JainFirst.Native.BlockG2.halfInterval true s : ℝ) - 1 = (s : ℝ) := by
    change 2 * (((s : ℝ) + 1) / 2) - 1 = (s : ℝ)
    ring
  rw [hparam, Path.extend_apply _ s.property] at he
  exact he

/-- The whole matching chord is present at the actual sewing seam. -/
theorem Strip.concatenationMap_seam (u : Strip D middle output)
    (v : Strip D input middle) (t : SI) :
    u.concatenationMap v (⟨1 / 2, by norm_num, by norm_num⟩, t) = middle.val t := by
  have he := congrArg (fun F : C(SI × SI, M) ↦ F (1, t))
    (u.concatenationMap_comp_half_false v)
  change u.concatenationMap v (JainFirst.Native.BlockG2.halfInterval false 1, t) =
    u.map (1, t) at he
  have hhalf : JainFirst.Native.BlockG2.halfInterval false 1 =
      (⟨1 / 2, by norm_num, by norm_num⟩ : SI) := by
    apply Subtype.ext
    norm_num [JainFirst.Native.BlockG2.halfInterval]
  rw [hhalf] at he
  exact he.trans (u.atInput t)

/-- The sewn class is evaluated on the genuine concatenated map, not assigned as a sum. -/
def Strip.concatenationClass (u : Strip D middle output) (v : Strip D input middle) :
    PolygonClass (TopCat.of M) (stripLabels L₀ L₁) :=
  openSquareClass L₀ L₁ (u.concatenationMap v)
    (u.concatenationMap_lower v) (u.concatenationMap_upper v)

/-- Integral class addition holds for actual native strips with arbitrary Hamiltonian chords. -/
theorem Strip.concatenationClass_eq_add (u : Strip D middle output) (v : Strip D input middle) :
    u.concatenationClass v = u.polygonClass + v.polygonClass := by
  unfold Strip.concatenationClass
  rw [openSquareClass_subdivision]
  rw [openSquareClass_congr L₀ L₁ (k₀ := u.atLower) (k₁ := u.atUpper)
      (u.concatenationMap_comp_half_false v),
    openSquareClass_congr L₀ L₁ (k₀ := v.atLower) (k₁ := v.atUpper)
      (u.concatenationMap_comp_half_true v),
    Strip.openSquareClass_eq, Strip.openSquareClass_eq]

end JainFirst.Floer
