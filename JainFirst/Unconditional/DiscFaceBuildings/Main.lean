module

public import JainFirst.Unconditional.DiscFaceBuildings.Face
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Trine

/-!
# Minimal-disc face buildings of the local trine datum and of every ordinary stage

Blueprint action `ordinary-low-dimensional-compactification--disc-face-buildings`
("Realize each minimal-disc face as one native building").

The required pairs `Q` are the local trine datum `S = F.data aL` and every ordinary stage `P(s)`,
the base stage `s = ∅` included, with their retained native realizations `D_Q`
(`NativeRetainedUnaryGeometry.Trine.geometry F aL`, `NativeRetainedUnaryGeometry.Stage.geometry G φ P s`),
their actual frozen boundary structures (`Trine.boundaryStructure`, `Stage.boundaryStructure`) and
their native determinant Maslov functions (`Trine.boundaryMaslov`, `Stage.boundaryMaslov G φ`).

* `stage_inputs`, `trine_inputs`: the inputs `DiscFaceInputs` of `Face` are published facts of these
  very data: the marked strip data (`Stage.markedStripData`, `Trine.markedStripData`), closed labels,
  the round frozen structure at both strip times (`Stage.lower_structure`/`upper_structure`, i.e.
  `roundBoundaryData`; `Trine.lower_structure`/`upper_structure`, i.e. `F.roundBoundary`), and
  additivity of the native Maslov functions (`μ a 0 = 0`).
* `stageDiscFaceBuilding`, `trineDiscFaceBuilding`: the single assignment of full buildings.
* `stage_discFaceBuildings`, `base_discFaceBuildings`, `trine_discFaceBuildings`: for every
  stationary-bubble face `f` (either side), every unary domain `d`, every point `q` of the arc of `d`
  on the side of `f` and every representative of `f` normalized to the mark `1`, the stationary strip
  at the chord of `f` filled on `d` with that disc attached by the flags `(q, 1)` is a valid
  parametrized building whose class in the published quotient is the assigned building `b_f`; `b_f`
  realizes `f` and has class `stationaryBubbleClass f`.
* `stage_discFaceBuilding_hstat`, `trine_discFaceBuilding_hstat`: the stationary hypothesis of
  `Extraction.gate3Accepted_of_assembled` for these assignments.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscFaceBuildings

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction
  JainFirst.Unconditional.NativeRetainedUnaryGeometry _root_.JainFirst.Pairwise
  _root_.JainFirst.Pairwise.TrineAmbient JainFirst.Unconditional.OrdinaryStage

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

/-- The inputs of the face buildings are published facts of the retained stage geometry: marked strip
data, closed labels, the round frozen structure at both strip times (`roundBoundaryData`, the empty
stage included) and additivity of the native determinant Maslov function. -/
theorem stage_inputs :
    DiscFaceInputs (Stage.geometry G φ P s) (Stage.boundaryStructure (E := E))
      (Stage.boundaryMaslov G φ) where
  markedStripData := Stage.markedStripData G φ P s
  closed := Stage.label_closed G φ
  lower _ _ y := Stage.lower_structure G φ P s y
  upper _ _ y := Stage.upper_structure G φ P s y
  maslov_zero a := by
    have h : Stage.boundaryMaslov G φ a 0 = 0 := map_zero (mixedStageDiscMaslov G φ a)
    rw [h]
    decide

/-- **The minimal-disc face buildings of the stage `P(s)`**: the single assignment. -/
def stageDiscFaceBuilding :
    ∀ n (X : Fin (n + 1) → Option (Finset E))
      (x : ∀ i : Fin n, (Stage.geometry G φ P s).Generators (X i.castSucc) (X i.succ))
      (z : (Stage.geometry G φ P s).Generators (X 0) (X (Fin.last n))),
      Floer.V2.StationaryBubbles (Stage.geometry G φ P s) (Stage.boundaryStructure (E := E))
        (Stage.boundaryMaslov G φ) n X x z →
      FullBuilding (Stage.geometry G φ P s) (Stage.boundaryStructure (E := E)) :=
  discFaceBuilding (Stage.boundaryMaslov G φ) (stage_inputs G φ P s)

/-- **The action for the stage `P(s)`** (every `s`, the base stage included). For every
stationary-bubble face `f` of the retained native geometry (on the first or the second label), every
unary root domain `d`, every point `q` of the arc of `d` on the side of `f` and every representative `v`
of `f` normalized to the mark `1`: the stationary strip at the chord of `f` filled on `d`, with `v`
attached by the node flags `(q, 1)`, is a valid parametrized building whose class in the published
building quotient is `b_f = stageDiscFaceBuilding … f` (so it does not depend on `d`, `q`, `v`); `b_f`
realizes `f` and has class `stationaryBubbleClass f`. -/
theorem stage_discFaceBuildings (X : Fin 2 → Option (Finset E))
    (x : ∀ i : Fin 1, (Stage.geometry G φ P s).Generators (X i.castSucc) (X i.succ))
    (z : (Stage.geometry G φ P s).Generators (X 0) (X (Fin.last 1)))
    (f : Floer.V2.StationaryBubbles (Stage.geometry G φ P s) (Stage.boundaryStructure (E := E))
      (Stage.boundaryMaslov G φ) 1 X x z) :
    (∀ (d : PolygonDomain 1) (q : ℂ) (hq : q ∈ d.side (faceSideIndex (bubblesAt f)))
        (v : FaceRep (bubblesAt f)),
        (faceData (stage_inputs G φ P s) (bubblesAt f) d q v).Valid _ _ ∧
        Quotient.mk (buildingSetoid _ _)
            (faceParametrized (stage_inputs G φ P s) (bubblesAt f) d hq v) =
          stageDiscFaceBuilding G φ P s 1 X x z f) ∧
      FaceRealization _ _ (Stage.boundaryMaslov G φ) X x z (Sum.inr f)
        (stageDiscFaceBuilding G φ P s 1 X x z f) ∧
      (stageDiscFaceBuilding G φ P s 1 X x z f).class _ _ =
        Floer.V2.stationaryBubbleClass _ _ (Stage.boundaryMaslov G φ) 1 X x z f :=
  ⟨fun d _ hq v ↦ ⟨faceData_valid (stage_inputs G φ P s) (bubblesAt f) d hq v,
      faceData_mk (stage_inputs G φ P s) (bubblesAt f) d hq v⟩,
    discFaceBuilding_faceRealization (stage_inputs G φ P s) X x z f,
    discFaceBuilding_class (stage_inputs G φ P s) X x z f⟩

/-- **The base stage `P(∅)`** is covered by the same statement, with no nonemptiness premise. -/
theorem base_discFaceBuildings (X : Fin 2 → Option (Finset E))
    (x : ∀ i : Fin 1, (Stage.geometry G φ P ∅).Generators (X i.castSucc) (X i.succ))
    (z : (Stage.geometry G φ P ∅).Generators (X 0) (X (Fin.last 1)))
    (f : Floer.V2.StationaryBubbles (Stage.geometry G φ P ∅) (Stage.boundaryStructure (E := E))
      (Stage.boundaryMaslov G φ) 1 X x z) :
    (∀ (d : PolygonDomain 1) (q : ℂ) (hq : q ∈ d.side (faceSideIndex (bubblesAt f)))
        (v : FaceRep (bubblesAt f)),
        (faceData (stage_inputs G φ P ∅) (bubblesAt f) d q v).Valid _ _ ∧
        Quotient.mk (buildingSetoid _ _)
            (faceParametrized (stage_inputs G φ P ∅) (bubblesAt f) d hq v) =
          stageDiscFaceBuilding G φ P ∅ 1 X x z f) ∧
      FaceRealization _ _ (Stage.boundaryMaslov G φ) X x z (Sum.inr f)
        (stageDiscFaceBuilding G φ P ∅ 1 X x z f) ∧
      (stageDiscFaceBuilding G φ P ∅ 1 X x z f).class _ _ =
        Floer.V2.stationaryBubbleClass _ _ (Stage.boundaryMaslov G φ) 1 X x z f :=
  stage_discFaceBuildings G φ P ∅ X x z f

/-- The stage assignment meets the stationary hypothesis of `Extraction.gate3Accepted_of_assembled`. -/
theorem stage_discFaceBuilding_hstat :
    ∀ n, 0 < n → ∀ (X : Fin (n + 1) → Option (Finset E))
      (x : ∀ i : Fin n, (Stage.geometry G φ P s).Generators (X i.castSucc) (X i.succ))
      (z : (Stage.geometry G φ P s).Generators (X 0) (X (Fin.last n)))
      (f : Floer.V2.StationaryBubbles (Stage.geometry G φ P s) (Stage.boundaryStructure (E := E))
        (Stage.boundaryMaslov G φ) n X x z),
      FaceRealization _ _ (Stage.boundaryMaslov G φ) X x z (Sum.inr f)
          (stageDiscFaceBuilding G φ P s n X x z f) ∧
        (stageDiscFaceBuilding G φ P s n X x z f).class _ _ =
          Floer.V2.stationaryBubbleClass _ _ (Stage.boundaryMaslov G φ) n X x z f :=
  discFaceBuilding_hstat (stage_inputs G φ P s)

end Stage

/-! ### The local trine datum -/

section Trine

variable {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
  (aL : JainFirst.Analysis.HilbertParameters)

/-- The native trine Maslov function vanishes on the zero class. -/
theorem trine_boundaryMaslov_zero (side : Bool) : Trine.boundaryMaslov side 0 = 0 := by
  have h0 : ∀ upper, trineNativeBoundaryClosedClass upper 0 = 0 := by
    intro upper
    apply Subtype.ext
    cases upper
    · rw [trineNativeBoundaryClosedClass_false_val]
      exact map_zero _
    · rw [trineNativeBoundaryClosedClass_true_val]
      exact map_zero _
  cases side
  · change trineNativeBoundaryMaslov false 0 = 0
    rw [trineNativeBoundaryMaslov, h0, map_zero]
  · change trineNativeBoundaryMaslov true 0 = 0
    rw [trineNativeBoundaryMaslov, h0, map_zero]

/-- The inputs of the face buildings are published facts of the retained local geometry: marked strip
data, closed trine and equator labels, the round frozen structure at both strip times
(`F.roundBoundary`) and additivity of the native determinant Maslov function. -/
theorem trine_inputs :
    DiscFaceInputs (Trine.geometry F aL) Trine.boundaryStructure Trine.boundaryMaslov where
  markedStripData := Trine.markedStripData F aL
  closed := Trine.label_closed
  lower _ _ y := Trine.lower_structure F aL y
  upper _ _ y := Trine.upper_structure F aL y
  maslov_zero side := by
    rw [trine_boundaryMaslov_zero]
    decide

/-- **The minimal-disc face buildings of the local trine datum**: the single assignment. -/
def trineDiscFaceBuilding :
    ∀ n (X : Fin (n + 1) → Bool)
      (x : ∀ i : Fin n, (Trine.geometry F aL).Generators (X i.castSucc) (X i.succ))
      (z : (Trine.geometry F aL).Generators (X 0) (X (Fin.last n))),
      Floer.V2.StationaryBubbles (Trine.geometry F aL) Trine.boundaryStructure
        Trine.boundaryMaslov n X x z →
      FullBuilding (Trine.geometry F aL) Trine.boundaryStructure :=
  discFaceBuilding Trine.boundaryMaslov (trine_inputs F aL)

/-- **The action for the local trine datum `S = F.data aL`.** For every stationary-bubble face `f`
of the retained native geometry (on the first or the second label), every unary root domain `d`, every
point `q` of the arc of `d` on the side of `f` and every representative `v` of `f` normalized to the
mark `1`: the stationary strip at the chord of `f` filled on `d`, with `v` attached by the node flags
`(q, 1)`, is a valid parametrized building whose class in the published building quotient is
`b_f = trineDiscFaceBuilding … f`; `b_f` realizes `f` and has class `stationaryBubbleClass f`. -/
theorem trine_discFaceBuildings (X : Fin 2 → Bool)
    (x : ∀ i : Fin 1, (Trine.geometry F aL).Generators (X i.castSucc) (X i.succ))
    (z : (Trine.geometry F aL).Generators (X 0) (X (Fin.last 1)))
    (f : Floer.V2.StationaryBubbles (Trine.geometry F aL) Trine.boundaryStructure
      Trine.boundaryMaslov 1 X x z) :
    (∀ (d : PolygonDomain 1) (q : ℂ) (hq : q ∈ d.side (faceSideIndex (bubblesAt f)))
        (v : FaceRep (bubblesAt f)),
        (faceData (trine_inputs F aL) (bubblesAt f) d q v).Valid _ _ ∧
        Quotient.mk (buildingSetoid _ _)
            (faceParametrized (trine_inputs F aL) (bubblesAt f) d hq v) =
          trineDiscFaceBuilding F aL 1 X x z f) ∧
      FaceRealization _ _ Trine.boundaryMaslov X x z (Sum.inr f)
        (trineDiscFaceBuilding F aL 1 X x z f) ∧
      (trineDiscFaceBuilding F aL 1 X x z f).class _ _ =
        Floer.V2.stationaryBubbleClass _ _ Trine.boundaryMaslov 1 X x z f :=
  ⟨fun d _ hq v ↦ ⟨faceData_valid (trine_inputs F aL) (bubblesAt f) d hq v,
      faceData_mk (trine_inputs F aL) (bubblesAt f) d hq v⟩,
    discFaceBuilding_faceRealization (trine_inputs F aL) X x z f,
    discFaceBuilding_class (trine_inputs F aL) X x z f⟩

/-- The trine assignment meets the stationary hypothesis of `Extraction.gate3Accepted_of_assembled`. -/
theorem trine_discFaceBuilding_hstat :
    ∀ n, 0 < n → ∀ (X : Fin (n + 1) → Bool)
      (x : ∀ i : Fin n, (Trine.geometry F aL).Generators (X i.castSucc) (X i.succ))
      (z : (Trine.geometry F aL).Generators (X 0) (X (Fin.last n)))
      (f : Floer.V2.StationaryBubbles (Trine.geometry F aL) Trine.boundaryStructure
        Trine.boundaryMaslov n X x z),
      FaceRealization _ _ Trine.boundaryMaslov X x z (Sum.inr f)
          (trineDiscFaceBuilding F aL n X x z f) ∧
        (trineDiscFaceBuilding F aL n X x z f).class _ _ =
          Floer.V2.stationaryBubbleClass _ _ Trine.boundaryMaslov n X x z f :=
  discFaceBuilding_hstat (trine_inputs F aL)

end Trine

end JainFirst.Unconditional.DiscFaceBuildings
