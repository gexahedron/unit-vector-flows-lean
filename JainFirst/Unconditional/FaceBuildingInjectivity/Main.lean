module

public import JainFirst.Unconditional.FaceBuildingInjectivity.UnaryFaces
public import JainFirst.Unconditional.DiscFaceBuildings.Main

/-!
# Distinct faces of the required pairs have distinct full buildings

Blueprint action `face-list--face-building-injectivity` ("Distinguish the full buildings of distinct
faces").

The required pairs `Q` are the local trine datum `S = F.data aL` and every ordinary stage `P(s)`, the base
stage `s = ∅` included, with the retained native geometry of
`ordinary-low-dimensional-compactification--native-geometry` (`NativeRetainedUnaryGeometry.Trine.geometry`,
`NativeRetainedUnaryGeometry.Stage.geometry`), its actual frozen boundary structures and its native
determinant Maslov functions. The face buildings are the published ones: `positiveFaceBuilding` on the
complete broken-pair carrier `Floer.V2.PositiveBroken` (with the published stability input
`Stage.componentStable` / `Trine.componentStable`; the buildings do not depend on this proof), and the SINGLE
stationary-disc assignment `DiscFaceBuildings.stageDiscFaceBuilding` / `trineDiscFaceBuilding` of
`ordinary-low-dimensional-compactification--disc-face-buildings`, whose reference representative is the
normalized chosen marked representative (`DiscFaceBuildings.faceRepOut_spec`). Together they are the face
map `Extraction.faceMap` of the assembled buildings. Equality is in `FullBuilding`, modulo the generated
`BuildingReparametrizes` relation.

* `stage_faceMap_injective` (every stage, `s = ∅` included), `base_faceMap_injective`,
  `trine_faceMap_injective`: **the action**: in every fibre of the retained geometry, distinct faces
  (broken pairs and minimal-disc faces) have distinct full buildings.
* `stage_unary_faceMap_injective`, `trine_unary_faceMap_injective`: the same, read on the designated
  unary strip fibre of `Q` (labels `![none, some s]`, resp. `![false, true]`, original chords).
* `stage_carrier_faceBuilding_injective`, `trine_carrier_faceBuilding_injective`: on the pair-level
  members `(mid, q₀, q₁)` of the complete broken-pair carriers (isolated strip classes of the original
  datum, `NativeStripConvergence.isolatedFace` on any unary domain `d`): equal buildings force the same
  middle chord and the same two isolated classes.
* `stage_toFull_injective`, `base_toFull_injective`, `trine_toFull_injective`: the consumer adapter
  (hypothesis `hinj`, G3-INV, of `Extraction.gate3Accepted_of_assembled`) for the same assignments.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.FaceBuildingInjectivity

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction
  JainFirst.Unconditional.NativeRetainedUnaryGeometry JainFirst.Unconditional.DiscFaceBuildings
  _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! ### Every ordinary stage, the base stage included -/

section Stage

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ}
  {F : TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL) (s : Finset E)

/-- **The action for the stage `P(s)`** (every `s`, the base stage included). In every fibre
`(n, X, x, z)` of the retained stage geometry, the face map of the assembled buildings — the published
`positiveFaceBuilding` on broken pairs and the single stationary-disc assignment `stageDiscFaceBuilding`
on minimal-disc faces — is injective: distinct faces have distinct full buildings, modulo the generated
reparametrizations. -/
theorem stage_faceMap_injective (n : ℕ) (X : Fin (n + 1) → Option (Finset E))
    (x : ∀ i : Fin n, (Stage.geometry G φ P s).Generators (X i.castSucc) (X i.succ))
    (z : (Stage.geometry G φ P s).Generators (X 0) (X (Fin.last n))) :
    Injective (faceMap (Stage.geometry G φ P s) (Stage.boundaryStructure (E := E))
      (Stage.boundaryMaslov G φ) (Stage.componentStable G φ P s) (stageDiscFaceBuilding G φ P s)
      n X x z) :=
  faceMap_injective (Stage.boundaryMaslov G φ) (stage_inputs G φ P s) (Stage.componentStable G φ P s)
    n X x z

/-- **The base stage `P(∅)`**, with no nonemptiness premise. -/
theorem base_faceMap_injective (n : ℕ) (X : Fin (n + 1) → Option (Finset E))
    (x : ∀ i : Fin n, (Stage.geometry G φ P ∅).Generators (X i.castSucc) (X i.succ))
    (z : (Stage.geometry G φ P ∅).Generators (X 0) (X (Fin.last n))) :
    Injective (faceMap (Stage.geometry G φ P ∅) (Stage.boundaryStructure (E := E))
      (Stage.boundaryMaslov G φ) (Stage.componentStable G φ P ∅) (stageDiscFaceBuilding G φ P ∅)
      n X x z) :=
  stage_faceMap_injective G φ P ∅ n X x z

/-- **The faces of the strip space of `P(s)`**: on the designated unary fibre (labels `none`, `some s`,
input and output chords of the original datum `P.data s`), distinct faces have distinct full
buildings. -/
theorem stage_unary_faceMap_injective (input output : mixedStageChord G (P.data s) s) :
    Injective (faceMap (Stage.geometry G φ P s) (Stage.boundaryStructure (E := E))
      (Stage.boundaryMaslov G φ) (Stage.componentStable G φ P s) (stageDiscFaceBuilding G φ P s)
      1 ![none, some s] (unaryInputs (Stage.geometry G φ P s) none (some s) input) output) :=
  stage_faceMap_injective G φ P s 1 _ _ _

/-- **The broken pairs of the complete carrier of `P(s)`**: two pair-level members `(mid, q₀, q₁)`
(isolated strip classes of the original datum `P.data s`, read on any unary domain `d`) whose published
positive faces have the same full building are equal. -/
theorem stage_carrier_faceBuilding_injective (d : PolygonDomain 1)
    (input output : (Stage.geometry G φ P s).Generators none (some s)) :
    Injective (fun t : Σ mid : (Stage.geometry G φ P s).Generators none (some s),
        Floer.SplitProduct.IsolatedStrip mid output × Floer.SplitProduct.IsolatedStrip input mid ↦
      positiveFaceBuilding (Stage.geometry G φ P s) (Stage.boundaryStructure (E := E))
        ![none, some s] (unaryInputs (Stage.geometry G φ P s) none (some s) input) output
        (Stage.componentStable G φ P s)
        (NativeStripConvergence.isolatedFace (Stage.markedStripData G φ P s none (some s)) d
          (Stage.label_closed G φ none) (Stage.label_closed G φ (some s)) t.1 t.2.1 t.2.2)) :=
  isolatedFaceBuilding_injective (Stage.boundaryStructure (E := E))
    (Stage.markedStripData G φ P s none (some s)) (Stage.componentStable G φ P s) d
    (Stage.label_closed G φ none) (Stage.label_closed G φ (some s))

/-- **Consumer adapter for the stage `P(s)`** (hypothesis `hinj` of
`Extraction.gate3Accepted_of_assembled`): the full-building map of the assembled buildings is injective on
the stable compactification set of every class, in every positive arity. -/
theorem stage_toFull_injective
    [Nonempty (FullBuilding (Stage.geometry G φ P s) (Stage.boundaryStructure (E := E)))]
    (n : ℕ) (hn : 0 < n) (X : Fin (n + 1) → Option (Finset E))
    (x : ∀ i : Fin n, (Stage.geometry G φ P s).Generators (X i.castSucc) (X i.succ))
    (z : (Stage.geometry G φ P s).Generators (X 0) (X (Fin.last n)))
    (B : NativeInterface.RelativeClass (mixedStageLabels G)) :
    Injective ((assembledFaceBuildings (Stage.geometry G φ P s) (Stage.boundaryStructure (E := E))
      (Stage.boundaryMaslov G φ) (Stage.componentStable G φ P s)
      (stageDiscFaceBuilding G φ P s)).toFull n X x z B) :=
  assembled_toFull_injective (Stage.boundaryMaslov G φ) (stage_inputs G φ P s)
    (Stage.componentStable G φ P s) n hn X x z B

/-- **Consumer adapter for the base stage `P(∅)`.** -/
theorem base_toFull_injective
    [Nonempty (FullBuilding (Stage.geometry G φ P ∅) (Stage.boundaryStructure (E := E)))]
    (n : ℕ) (hn : 0 < n) (X : Fin (n + 1) → Option (Finset E))
    (x : ∀ i : Fin n, (Stage.geometry G φ P ∅).Generators (X i.castSucc) (X i.succ))
    (z : (Stage.geometry G φ P ∅).Generators (X 0) (X (Fin.last n)))
    (B : NativeInterface.RelativeClass (mixedStageLabels G)) :
    Injective ((assembledFaceBuildings (Stage.geometry G φ P ∅) (Stage.boundaryStructure (E := E))
      (Stage.boundaryMaslov G φ) (Stage.componentStable G φ P ∅)
      (stageDiscFaceBuilding G φ P ∅)).toFull n X x z B) :=
  stage_toFull_injective G φ P ∅ n hn X x z B

end Stage

/-! ### The local trine datum -/

section Trine

variable {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
  (aL : JainFirst.Analysis.HilbertParameters)

/-- **The action for the local trine datum `S = F.data aL`.** In every fibre `(n, X, x, z)` of the
retained local geometry, the face map of the assembled buildings — the published `positiveFaceBuilding`
on broken pairs and the single stationary-disc assignment `trineDiscFaceBuilding` on minimal-disc
faces — is injective: distinct faces have distinct full buildings, modulo the generated
reparametrizations. -/
theorem trine_faceMap_injective (n : ℕ) (X : Fin (n + 1) → Bool)
    (x : ∀ i : Fin n, (Trine.geometry F aL).Generators (X i.castSucc) (X i.succ))
    (z : (Trine.geometry F aL).Generators (X 0) (X (Fin.last n))) :
    Injective (faceMap (Trine.geometry F aL) Trine.boundaryStructure Trine.boundaryMaslov
      (Trine.componentStable F aL) (trineDiscFaceBuilding F aL) n X x z) :=
  faceMap_injective Trine.boundaryMaslov (trine_inputs F aL) (Trine.componentStable F aL) n X x z

/-- **The faces of the strip space of `S`**: on the designated unary fibre (labels `false` (trine),
`true` (equators), input and output chords of the original datum `F.data aL`), distinct faces have
distinct full buildings. -/
theorem trine_unary_faceMap_injective
    (input output : HamiltonianChord (F.data aL) globalTrine globalEquators) :
    Injective (faceMap (Trine.geometry F aL) Trine.boundaryStructure Trine.boundaryMaslov
      (Trine.componentStable F aL) (trineDiscFaceBuilding F aL)
      1 ![false, true] (unaryInputs (Trine.geometry F aL) false true input) output) :=
  trine_faceMap_injective F aL 1 _ _ _

/-- **The broken pairs of the complete carrier of `S`**: two pair-level members `(mid, q₀, q₁)`
(isolated strip classes of the original datum `F.data aL`, read on any unary domain `d`) whose published
positive faces have the same full building are equal. -/
theorem trine_carrier_faceBuilding_injective (d : PolygonDomain 1)
    (input output : (Trine.geometry F aL).Generators false true) :
    Injective (fun t : Σ mid : (Trine.geometry F aL).Generators false true,
        Floer.SplitProduct.IsolatedStrip mid output × Floer.SplitProduct.IsolatedStrip input mid ↦
      positiveFaceBuilding (Trine.geometry F aL) Trine.boundaryStructure
        ![false, true] (unaryInputs (Trine.geometry F aL) false true input) output
        (Trine.componentStable F aL)
        (NativeStripConvergence.isolatedFace (Trine.markedStripData F aL false true) d
          (Trine.label_closed false) (Trine.label_closed true) t.1 t.2.1 t.2.2)) :=
  isolatedFaceBuilding_injective Trine.boundaryStructure (Trine.markedStripData F aL false true)
    (Trine.componentStable F aL) d (Trine.label_closed false) (Trine.label_closed true)

/-- **Consumer adapter for the local trine datum** (hypothesis `hinj` of
`Extraction.gate3Accepted_of_assembled`). -/
theorem trine_toFull_injective
    [Nonempty (FullBuilding (Trine.geometry F aL) Trine.boundaryStructure)]
    (n : ℕ) (hn : 0 < n) (X : Fin (n + 1) → Bool)
    (x : ∀ i : Fin n, (Trine.geometry F aL).Generators (X i.castSucc) (X i.succ))
    (z : (Trine.geometry F aL).Generators (X 0) (X (Fin.last n)))
    (B : NativeInterface.RelativeClass (stripLabels globalTrine globalEquators)) :
    Injective ((assembledFaceBuildings (Trine.geometry F aL) Trine.boundaryStructure
      Trine.boundaryMaslov (Trine.componentStable F aL)
      (trineDiscFaceBuilding F aL)).toFull n X x z B) :=
  assembled_toFull_injective Trine.boundaryMaslov (trine_inputs F aL) (Trine.componentStable F aL)
    n hn X x z B

end Trine

end JainFirst.Unconditional.FaceBuildingInjectivity
