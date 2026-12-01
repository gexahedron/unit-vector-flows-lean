module

public import JainFirst.Pairwise.GraphInsertedCoefficients
public import JainFirst.Pairwise.TrineGlobalCapWeights

/-! Insert the two actual global native arcs at a chosen graph vertex and
stationary native chords at all other vertices. Their common graph coefficients
are equal, their characteristic-two sum vanishes, and their odd marked sum is
nonzero. No coefficient or gauge comparison is assumed. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Classical TauCeti Set
open scoped BigOperators Manifold

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.SplitProduct NativeTorusWeights TrineAmbient

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 300000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (v : V) (other : Bool) (ε : ℝ)
    (c : V → HamiltonianChord (globalData ε) (nativeLabels false) (nativeLabels true))

/-- The factor inputs of the literal insertion; inactive chords are arbitrary. -/
def arcInsertionInput (w : V) :
    HamiltonianChord (globalData ε) (nativeLabels false) (nativeLabels true) :=
  if w = v then labelledGlobalArcChord other ε true else c w

/-- Only the chosen factor changes its chord at the other end. -/
def arcInsertionOutput (w : V) :
    HamiltonianChord (globalData ε) (nativeLabels false) (nativeLabels true) :=
  if w = v then labelledGlobalArcChord other ε false else c w

/-- Both actual endpoints agree in every inactive factor. -/
theorem arcInsertionInactive (w : V) (hw : w ≠ v) :
    arcInsertionInput v other ε c w = arcInsertionOutput v other ε c w := by
  simp only [arcInsertionInput, arcInsertionOutput, ite_eq_right hw]

/-- The actual native global arc, with its insertion endpoint labels. -/
def arcInsertionActiveStrip (negative : Bool) (hε : 0 < ε) :
    Strip (globalData ε) (arcInsertionInput v other ε c v) (arcInsertionOutput v other ε c v) where
  map := (labelledGlobalArcStrip other negative ε hε).map
  atOutput t := by
    simpa [arcInsertionOutput] using (labelledGlobalArcStrip other negative ε hε).atOutput t
  atInput t := by
    simpa [arcInsertionInput] using (labelledGlobalArcStrip other negative ε hε).atInput t
  atLower := (labelledGlobalArcStrip other negative ε hε).atLower
  atUpper := (labelledGlobalArcStrip other negative ε hε).atUpper
  smooth := (labelledGlobalArcStrip other negative ε hε).smooth
  equation := (labelledGlobalArcStrip other negative ε hε).equation
  finiteEnergy := (labelledGlobalArcStrip other negative ε hε).finiteEnergy

/-- Relabelling the two chord endpoints does not change the actual arc map. -/
theorem arcInsertionActiveStrip_map (negative : Bool) (hε : 0 < ε) :
    (arcInsertionActiveStrip v other ε c negative hε).map =
      (labelledGlobalArcStrip other negative ε hε).map := rfl

/-- The actual graph square containing the displayed native arc and the
stationary strips at all other vertices. -/
def insertedGlobalArcSquare (negative : Bool) (hε : 0 < ε) :
    C(ChordInterval × ChordInterval, Ambient E) :=
  assembledVertexSquare G φ (fun w ↦
    (nativeInsertedFamily v (arcInsertionInactive v other ε c)
      (arcInsertionActiveStrip v other ε c negative hε) w).map)

/-- The chosen vertex projection recovers the literal global arc map. -/
theorem insertedGlobalArcSquare_activeProjection (negative : Bool) (hε : 0 < ε) :
    (vertexProjection G φ v).comp (insertedGlobalArcSquare G φ v other ε c negative hε) =
      globalArcMap other negative ε hε := by
  rw [insertedGlobalArcSquare, vertexProjection_assembledSquare,
    nativeInsertedFamily_self, arcInsertionActiveStrip_map, labelledGlobalArcStrip_map]

/-- The actual first graph-dart path is the native first-sphere path used
to define the winding mark. -/
theorem insertedGlobalArcSquare_firstSphere (negative : Bool) (hε : 0 < ε) :
    (ContinuousMap.eval (φ v 0).val).comp
        (insertedGlobalArcSquare G φ v other ε c negative hε) =
      (trineSphereProjection 0).comp (globalArcMap other negative ε hε) := by
  rw [← vertexProjection_coordinate G φ v 0, ContinuousMap.comp_assoc,
    insertedGlobalArcSquare_activeProjection]

variable {K : Type} [Field K]

/-- The insertion endpoint labels retain the already computed native arc weight. -/
theorem arcInsertionActiveStrip_weight (lambda : Fin 3 → Kˣ)
    (negative : Bool) (hε : 0 < ε) :
    nativeStripWeight lambda (arcInsertionActiveStrip v other ε c negative hε) =
      globalArcWeight lambda other negative ε hε := by
  have hc : (arcInsertionActiveStrip v other ε c negative hε).polygonClass =
      (labelledGlobalArcStrip other negative ε hε).polygonClass := by
    rw [Strip.polygonClass_eq_signedSquareClass, Strip.polygonClass_eq_signedSquareClass]
    congr 1
  change nativePolygonWeight lambda _ = nativePolygonWeight lambda _
  rw [hc]

/-- The actual common graph coefficient of one displayed global arc inserted
at the chosen vertex, with arbitrary stationary native chords elsewhere. -/
def insertedGlobalArcWeight (f : E → Kˣ) (negative : Bool) (hε : 0 < ε) : Kˣ :=
  insertedStripWeight G φ v (arcInsertionInactive v other ε c) f
    (arcInsertionActiveStrip v other ε c negative hε)

/-- The two displayed native global arcs have equal coefficients after
literal insertion into the common graph system. -/
theorem insertedGlobalArcWeight_pair_eq (f : E → Kˣ) (hε : 0 < ε) :
    insertedGlobalArcWeight G φ v other ε c f true hε =
      insertedGlobalArcWeight G φ v other ε c f false hε := by
  apply insertedStripWeight_eq_of_local
  rw [arcInsertionActiveStrip_weight, arcInsertionActiveStrip_weight]
  exact globalArcWeight_pair_eq _ other ε hε

/-- The actual inserted global pair cancels in characteristic two. -/
theorem insertedGlobalArcWeight_pair_sum [CharP K 2] (f : E → Kˣ) (hε : 0 < ε) :
    (insertedGlobalArcWeight G φ v other ε c f false hε : K) +
      insertedGlobalArcWeight G φ v other ε c f true hε = 0 := by
  rw [insertedGlobalArcWeight_pair_eq]
  exact CharTwo.add_self_eq_zero _

/-- The actual local winding mark selects one nonzero common graph coefficient
from the inserted displayed pair. -/
theorem insertedGlobalArcWeight_marked_pair_sum (f : E → Kˣ) (hε : 0 < ε)
    (reference : ∀ b, Path (0 : AddCircle (2 * Real.pi))
      (BoundaryWindingParity.semicirclePoint (2 * Real.pi) b)) :
    (if globalArcOddMark false ε hε reference then
        (insertedGlobalArcWeight G φ v other ε c f false hε : K) else 0) +
      (if globalArcOddMark true ε hε reference then
        (insertedGlobalArcWeight G φ v other ε c f true hε : K) else 0) =
      (insertedGlobalArcWeight G φ v other ε c f false hε : K) := by
  rw [insertedGlobalArcWeight_pair_eq, globalArcOddMark_opposite]
  cases globalArcOddMark true ε hε reference <;> simp

/-- The selected odd coefficient of the displayed inserted pair is nonzero. -/
theorem insertedGlobalArcWeight_marked_pair_ne_zero (f : E → Kˣ) (hε : 0 < ε)
    (reference : ∀ b, Path (0 : AddCircle (2 * Real.pi))
      (BoundaryWindingParity.semicirclePoint (2 * Real.pi) b)) :
    (if globalArcOddMark false ε hε reference then
        (insertedGlobalArcWeight G φ v other ε c f false hε : K) else 0) +
      (if globalArcOddMark true ε hε reference then
        (insertedGlobalArcWeight G φ v other ε c f true hε : K) else 0) ≠ 0 := by
  rw [insertedGlobalArcWeight_marked_pair_sum]
  exact Units.ne_zero _

end JainFirst.Pairwise.GraphCoefficients
