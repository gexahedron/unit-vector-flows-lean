module

public import JainFirst.Unconditional.OrdinaryStage.Interfaces
public import JainFirst.Pairwise.TrineKleinHilbertHeightStationary
public import JainFirst.Native.SliceBlockGeometry
public import JainFirst.Native.BlockGDiscCoordinates
import all JainFirst.Native.BlockGDiscCoordinates

/-!
# Round time boundaries of every stage (action `ordinary-stage-data--round-boundary-data`)

Manuscript: paragraph "Fixed boundary structures" (`s2_flows_bridgeless_graphs.tex`, 740–763).
For every member `P` of `OrdinaryStageFamily G φ a F aL`, every stage `s` and `t ∈ {0, 1}`, the
complex structure of `P.data s` on the time slice `t` is the round product structure
`potentialProductStructure (Dart E)`.

* For `s ≠ ∅` this is the field `boundary_round` (the paper chooses these structures).
* For the protected base stage `s = ∅` it is derived from the selected local datum: `P.base`
  identifies `P.data ∅` with the vertex product of `F.data aL`; the block readout
  `vertexProductStripData_structure` and the reindexing naturality `piData_structure` reduce the
  claim to the local round boundary value `TrineKleinHilbertHeightFamily.roundBoundary`
  (the cutoff of the local family vanishes on both time-boundary slices); finally the regrouped
  local round structure is `potentialProductStructure (Fin 3)` (`pullback_triangleProductStructure`)
  and the block product of these is `potentialProductStructure (Dart E)`, dart by dart
  (`productStructure_apply`). The identification is coordinatewise, not definitional.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Unconditional.OrdinaryStage

open JainFirst.Floer JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iπ" => sphereProductModel (Fin 3)

/-- The coordinate regrouping used by the trine reindexing is the regrouping of the block
geometry. -/
theorem trineCoordinateDiffeomorph_eq_triangleCoordinates :
    TrineReindex.coordinateDiffeomorph = Native.BlockG.triangleCoordinates :=
  Diffeomorph.ext fun _ ↦ rfl

/-- At a time where a local datum is the round triangle structure, its coordinate reindexing is
the round product structure of `Fin 3 → UnitSphere`. -/
theorem piData_structure_eq_potentialProduct (D : StripData trineProductForm) (t : ℝ)
    (hD : ∀ p : TrineProduct, D.complexStructure.tangentEndomorphism (t, p) =
      triangleProductStructure.toEndomorphism p)
    (y : Fin 3 → UnitSphere) :
    (TrineReindex.piData D).complexStructure.tangentEndomorphism (t, y) =
      (V4.potentialProductStructure (Fin 3)).toEndomorphism y := by
  have hP : V4.potentialProductStructure (Fin 3) = SmoothAlmostComplexStructure.pullback
      TrineReindex.coordinateDiffeomorph triangleProductStructure := by
    rw [trineCoordinateDiffeomorph_eq_triangleCoordinates]
    exact Native.BlockG.pullback_triangleProductStructure.symm
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hinj :=
    (TrineReindex.coordinateDiffeomorph.isInvertible_mfderiv (by simp) (x := y)).injective
  change Function.Injective (mfderiv Iπ I₃ TrineReindex.toTuple y) at hinj
  apply hinj
  rw [TrineReindex.piData_structure, hD, hP]
  exact (SmoothAlmostComplexStructure.mfderiv_pullback_apply
    TrineReindex.coordinateDiffeomorph triangleProductStructure y v).symm

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

omit [DecidableEq E] in
/-- The vertex product of local data that are round at the time `t` is the round product
structure of `Dart E → UnitSphere` at the time `t`. -/
theorem vertexProductStripData_structure_eq_potentialProduct
    (D : V → StripData trineProductForm) (t : ℝ)
    (hD : ∀ (v : V) (p : TrineProduct), (D v).complexStructure.tangentEndomorphism (t, p) =
      triangleProductStructure.toEndomorphism p)
    (x : Dart E → UnitSphere) :
    (GraphCoefficients.vertexProductStripData G φ D).complexStructure.tangentEndomorphism (t, x) =
      (V4.potentialProductStructure (Dart E)).toEndomorphism x := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  funext d
  obtain ⟨⟨v, i⟩, rfl⟩ := (Unconditional.PSS.vertexDartEquiv G φ).surjective d
  rw [GraphCoefficients.vertexProductStripData_structure,
    piData_structure_eq_potentialProduct (D v) t (hD v)]
  change V4.potentialProductStructure (Fin 3) _ _ i = V4.potentialProductStructure (Dart E) x w _
  rw [Native.Slice.Block.productStructure_apply, Native.Slice.Block.productStructure_apply]
  rfl

variable (a : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
  (aL : JainFirst.Analysis.HilbertParameters)

/-- The selected local datum is the round triangle structure on both time-boundary slices
(`TrineKleinHilbertHeightFamily.roundBoundary`). -/
theorem localRoundBoundary (t : ℝ) (ht : t = 0 ∨ t = 1) (p : TrineProduct) :
    (F.data aL).complexStructure.tangentEndomorphism (t, p) =
      triangleProductStructure.toEndomorphism p := by
  rcases ht with rfl | rfl
  · exact F.roundBoundary aL false p
  · exact F.roundBoundary aL true p

/-- The protected base stage of every member is round at both time-boundary slices. -/
theorem baseRoundBoundary (P : OrdinaryStageFamily G φ a F aL) (t : ℝ) (ht : t = 0 ∨ t = 1)
    (x : Dart E → UnitSphere) :
    (P.data ∅).complexStructure.tangentEndomorphism (t, x) =
      (V4.potentialProductStructure (Dart E)).toEndomorphism x := by
  rw [P.base]
  exact vertexProductStripData_structure_eq_potentialProduct G φ (fun _ ↦ F.data aL) t
    (fun _ ↦ localRoundBoundary F aL t ht) x

/-- Action `ordinary-stage-data--round-boundary-data`: every stage of every member, including the
protected base stage, carries the round product structure at both time-boundary slices. -/
theorem roundBoundaryData : RoundBoundaryData G φ a F aL := by
  intro P s t ht x
  by_cases hs : s = ∅
  · subst hs
    exact baseRoundBoundary G φ a F aL P t ht x
  · exact P.boundary_round s hs t ht x

end JainFirst.Unconditional.OrdinaryStage
