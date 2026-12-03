module

public import JainFirst.Pairwise.HamiltonianImageContinuationData
public import JainFirst.Pairwise.ContinuationNativeLabelledClass
public import JainFirst.Pairwise.NativeGraphStrips
public import JainFirst.Floer.StripClassConcatenation
import all JainFirst.Floer.StripClassConcatenation
import all JainFirst.Pairwise.ContinuationNativeLabelledClass
import all JainFirst.Floer.SignedSquareClassCore

/-!
# Labelled weights for independent graph-stage continuation

The actual native compactified continuation square has its geometric class
with both original graph labels. The class adds on the literal sewn square
for any two adjacent continuation levels, even for independently chosen
Hamiltonians at each end. In particular this also covers ordinary levels
through their unchanged continuation embedding. This is the topological
coefficient identity, not an assertion that every compactified moduli end is
already obtained by analytic gluing.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Set TauCeti
open scoped ContDiff Manifold BigOperators unitInterval Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local notation "SI" => unitInterval

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {Iₘ : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold Iₘ ∞ M]
  {form : SmoothTwoForm Iₘ M} {D D' : ContinuationData form} {L₀ L₁ : Set M}
  {input middle output : C(ChordInterval, M)}

/-- The actual two labelled sides of a continuation square recover exactly
the open class used in subdivision; no continuation equation hypothesis
beyond being a native strip or constant-end hypothesis is needed. -/
theorem ContinuationStrip.openSquareClass_eq
    (u : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output) :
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
  unfold ContinuationStrip.polygonClass
  rfl

/-- The literal compactification is a path of transverse paths with its
actual, potentially nonconstant Hamiltonian limiting paths. -/
def ContinuationStrip.compactifiedPath
    (u : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) input output) : Path output input where
  toContinuousMap := u.map.curry
  source' := by ext t; exact u.atOutput t
  target' := by ext t; exact u.atInput t

namespace ContinuationStrip

variable (u : ContinuationStrip D (fun _ ↦ L₀) (fun _ ↦ L₁) middle output)
  (v : ContinuationStrip D' (fun _ ↦ L₀) (fun _ ↦ L₁) input middle)

/-- Sew native squares from independently chosen continuation data at their
actual shared Hamiltonian path, not merely its two endpoints. -/
def sewMap : C(SI × SI, M) :=
  (u.compactifiedPath.trans v.compactifiedPath).toContinuousMap.uncurry

theorem sewMap_lower (s : SI) : u.sewMap v (s, 0) ∈ L₀ := by
  change ((u.compactifiedPath.trans v.compactifiedPath) s) 0 ∈ L₀
  rw [Path.trans_apply]
  split_ifs
  · exact u.atLower _
  · exact v.atLower _

theorem sewMap_upper (s : SI) : u.sewMap v (s, 1) ∈ L₁ := by
  change ((u.compactifiedPath.trans v.compactifiedPath) s) 1 ∈ L₁
  rw [Path.trans_apply]
  split_ifs
  · exact u.atUpper _
  · exact v.atUpper _

/-- The negative end of the literal sewn square is the first actual output. -/
@[simp] theorem sewMap_start (t : SI) : u.sewMap v (0, t) = output t := by
  change ((u.compactifiedPath.trans v.compactifiedPath) 0) t = _
  rw [Path.source]

/-- The positive end of the literal sewn square is the second actual input. -/
@[simp] theorem sewMap_finish (t : SI) : u.sewMap v (1, t) = input t := by
  change ((u.compactifiedPath.trans v.compactifiedPath) 1) t = _
  rw [Path.target]

theorem sewMap_left :
    (u.sewMap v).comp (JainFirst.Native.BlockG2.halfSquare false) = u.map := by
  apply ContinuousMap.ext
  rintro ⟨s,t⟩
  change ((u.compactifiedPath.trans v.compactifiedPath)
    (JainFirst.Native.BlockG2.halfInterval false s)) t = (u.compactifiedPath s) t
  have hhalf : (JainFirst.Native.BlockG2.halfInterval false s : ℝ) ≤ 1 / 2 := by
    change (s : ℝ) / 2 ≤ 1 / 2
    linarith [s.property.2]
  have he := congrArg (fun f : C(SI, M) ↦ f t)
    (Path.extend_trans_of_le_half u.compactifiedPath v.compactifiedPath hhalf)
  rw [Path.extend_apply _ (JainFirst.Native.BlockG2.halfInterval false s).property] at he
  have hparam : 2 * (JainFirst.Native.BlockG2.halfInterval false s : ℝ) = (s : ℝ) := by
    change 2 * ((s : ℝ) / 2) = (s : ℝ)
    ring
  rw [hparam, Path.extend_apply _ s.property] at he
  exact he

theorem sewMap_right :
    (u.sewMap v).comp (JainFirst.Native.BlockG2.halfSquare true) = v.map := by
  apply ContinuousMap.ext
  rintro ⟨s,t⟩
  change ((u.compactifiedPath.trans v.compactifiedPath)
    (JainFirst.Native.BlockG2.halfInterval true s)) t = (v.compactifiedPath s) t
  have hhalf : 1 / 2 ≤ (JainFirst.Native.BlockG2.halfInterval true s : ℝ) := by
    change 1 / 2 ≤ ((s : ℝ) + 1) / 2
    linarith [s.property.1]
  have he := congrArg (fun f : C(SI, M) ↦ f t)
    (Path.extend_trans_of_half_le u.compactifiedPath v.compactifiedPath hhalf)
  rw [Path.extend_apply _ (JainFirst.Native.BlockG2.halfInterval true s).property] at he
  have hparam : 2 * (JainFirst.Native.BlockG2.halfInterval true s : ℝ) - 1 = (s : ℝ) := by
    change 2 * (((s : ℝ) + 1) / 2) - 1 = (s : ℝ)
    ring
  rw [hparam, Path.extend_apply _ s.property] at he
  exact he

/-- The sewn class is evaluated on the genuine concatenated map. -/
def sewClass : PolygonClass (TopCat.of M) (stripLabels L₀ L₁) :=
  openSquareClass L₀ L₁ (u.sewMap v) (u.sewMap_lower v) (u.sewMap_upper v)

/-- Integral class addition on two actual independent-data levels. -/
theorem sewClass_eq_add : u.sewClass v = u.polygonClass + v.polygonClass := by
  unfold sewClass
  rw [openSquareClass_subdivision]
  rw [openSquareClass_congr L₀ L₁ (k₀ := u.atLower) (k₁ := u.atUpper) (u.sewMap_left v),
    openSquareClass_congr L₀ L₁ (k₀ := v.atLower) (k₁ := v.atUpper) (u.sewMap_right v),
    u.openSquareClass_eq, v.openSquareClass_eq]

end ContinuationStrip

end JainFirst.Floer

namespace JainFirst.Pairwise.GraphCoefficients

open JainFirst.Floer

variable {V E : Type} [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {s : Finset E}

/-- The actual parametrized native continuation fibre between the graph-stage
chord and the chord of the selected common-image Hamiltonian. This is before
the final-frame generator change. Both graph branes keep their labels. -/
abbrev StageContinuation (P Q : StripData (sphereProductForm (Dart E)))
    (x : HamiltonianChord Q G.vertexConstraint (edgeStage s))
    (y : HamiltonianChord P G.vertexConstraint (edgeStage s)) :=
  ContinuationStrip (cylindricalContinuationBetween P Q)
    (fun _ ↦ G.vertexConstraint) (fun _ ↦ edgeStage s) x.val y.val

variable {D D' : ContinuationData (sphereProductForm (Dart E))}
  {input middle output : C(ChordInterval, Ambient E)}

/-- A native continuation solution gets its exponent from the same labelled
graph evaluation as the two ordinary strip matrices. -/
def stageContinuationExponent
    (u : ContinuationStrip D (fun _ ↦ G.vertexConstraint) (fun _ ↦ edgeStage s) input output) :
    E → ℤ := stageExponent G φ s u.polygonClass

variable {K : Type} [Field K]

/-- Specialize an actual continuation solution at the common edge units. -/
def stageContinuationWeight (f : E → Kˣ)
    (u : ContinuationStrip D (fun _ ↦ G.vertexConstraint) (fun _ ↦ edgeStage s) input output) :
    Kˣ := stripWeight f (stageContinuationExponent G φ u)

/-- Length-independent strips use exactly the same weight after embedding
into the actual domain-dependent equation. -/
@[simp] theorem stageContinuationWeight_toContinuation
    {P : StripData (sphereProductForm (Dart E))}
    {x y : HamiltonianChord P G.vertexConstraint (edgeStage s)} (u : Strip P x y) (f : E → Kˣ) :
    stageContinuationWeight G φ f u.toContinuation = stageStripWeight G φ f u := by
  rw [stageContinuationWeight, stageContinuationExponent, Strip.toContinuation_polygonClass]
  rfl

/-- The monomial of the actual sewn square is the product of those of the
two native levels. No separate gluing weight or endpoint rescaling is supplied. -/
theorem stageContinuationWeight_sew (f : E → Kˣ)
    (u : ContinuationStrip D (fun _ ↦ G.vertexConstraint) (fun _ ↦ edgeStage s) middle output)
    (v : ContinuationStrip D' (fun _ ↦ G.vertexConstraint) (fun _ ↦ edgeStage s) input middle) :
    stripWeight f (stageExponent G φ s (u.sewClass v)) =
      stageContinuationWeight G φ f u * stageContinuationWeight G φ f v := by
  simp only [ContinuationStrip.sewClass_eq_add, map_add, stageContinuationWeight,
    stageContinuationExponent, stripWeight, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

end JainFirst.Pairwise.GraphCoefficients
