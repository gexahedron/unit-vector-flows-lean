module

public import JainFirst.Unconditional.DiscNativeConvergence.Main
public import JainFirst.Unconditional.DiscFaceBuildings.Main
public import JainFirst.Unconditional.NativeStripConvergence.SphereCharts
public import JainFirst.Unconditional.DiscResidual.Faces
public import JainFirst.Pairwise.GraphVertexNativeEnergy
public import JainFirst.Pairwise.GraphStageNativeMaslov
import all JainFirst.Floer.V2.Bubbling
import all JainFirst.Unconditional.DiscFaceBuildings.Face
import all JainFirst.Native.NativeDiscFacePreglueFaces

/-!
# Disc native convergence: the required families

Blueprint action `collar-coverage--disc-native-convergence`.

The required pairs are every ordinary stage `P(s)`, the base stage `s = ∅` included, and the local trine
datum `S = F.data aL`, with their retained native realizations `D_Q` (`NativeRetainedUnaryGeometry.Stage`,
`…Trine`) at their designated labels (`none, some s`; `false, true`), the published face-building inputs
(`DiscFaceBuildings.stage_inputs`, `trine_inputs`) and the designated face buildings
(`stageDiscFaceBuilding`, `trineDiscFaceBuilding`).

* `faceUpper_eq_stationaryBubbleSide`, `faceDiscRead_eq_stationaryBubbleDisc` (generic): the side and the limit
  disc of the reading are the published `stationaryBubbleSide f` and `stationaryBubbleDisc f` of the native face
  — the fixed marked representative `fibreDisc a` of its labelled fibre element `a`
  (`NativeDiscFacePreglue.stationaryBubbleDisc_lower`/`_upper`), the representative inserted by the published
  preglue `stationaryBubblePreglue` of the same face; `stripDiscConverges_stationaryBubble` is the generic
  reading in that form.
* `faceRepOut_area_eq`: when area is `π` times the Maslov index on every label (monotonicity), the attached
  disc of every face has area `2π`; `stage_area`, `trine_area` give the published monotonicity identities.
* `stage_stripDiscConverges`, `base_stripDiscConverges`, `trine_stripDiscConverges`: every sequence of native
  unary configurations from `z` to `z` converging natively to the designated building
  (`stageDiscFaceBuilding`, `trineDiscFaceBuilding`) of a face `f` is read at strip level by its published
  native strips (`Stage.toStrip`, `Trine.toStrip`), at the side `stationaryBubbleSide f`, with the limit
  `ζ ↦ (stationaryBubbleDisc f).disc (mark · standardCayley ζ)` and energies tending to `2π`;
  `stageDiscReading`, `trineDiscReading` are the retained readings.
-/

@[expose] public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.UnaryStrip JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Extraction JainFirst.Unconditional.NativeStripConvergence
  JainFirst.Unconditional.DiscFaceBuildings JainFirst.Unconditional.NativeRetainedUnaryGeometry
  JainFirst.NativeDiscFacePreglue JainFirst.Unconditional.DiscResidual
  _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
  JainFirst.Unconditional.OrdinaryStage
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DiscNativeConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! ### The energy of a face -/

section Area

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {μ : ∀ a, DiscClass (L a) → ℤ}

/-- **The attached disc of a face has area `2π`** when area is `π` times the Maslov index on every
label. -/
theorem faceRepOut_area_eq
    (harea : ∀ (l : O) (d : Disc I (L l)), d.area form = Real.pi * (μ l d.relClass : ℝ))
    {a b : O} {input z : D.Generators a b} (f : Floer.V2.StationaryBubbleAt D J μ a b input z) :
    (faceRepOut f).val.map.val.area form = 2 * Real.pi := by
  rw [harea, normalizedRep_class (faceRepOut f), (faceFibre f).2.2.1.property]
  push_cast
  ring

/-- The side of a face is the published side of the native face. -/
theorem faceUpper_eq_stationaryBubbleSide {a b : O} {input z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input z) : faceUpper f = stationaryBubbleSide f := by
  rcases f with ⟨u | u, h⟩ <;> rfl

/-- The limit disc of the reading is the published marked representative `stationaryBubbleDisc f` of the
native face (`fibreDisc a` of its labelled fibre element), read at `mark · standardCayley ζ`. -/
theorem faceDiscRead_eq_stationaryBubbleDisc {a b : O} {input z : D.Generators a b}
    (f : Floer.V2.StationaryBubbleAt D J μ a b input z) (ζ : ℂ) :
    faceDiscRead f ζ = (stationaryBubbleDisc f).disc
      (((stationaryBubbleDisc f).mark : ℂ) * standardCayley ζ) := by
  rw [faceDiscRead_eq]
  rcases f with ⟨u | u, h⟩ <;> rfl

/-- **The generic reading with the published disc of the native face.** Under the hypotheses of
`stripDiscConverges_of_fullConverges`, the reading holds at the side `stationaryBubbleSide f` with the limit
`ζ ↦ (stationaryBubbleDisc f).disc (mark · standardCayley ζ)`. -/
theorem stripDiscConverges_stationaryBubble [CompactSpace M]
    (hTP : NativeStripConvergence.TwoPointCharts I M) (hI : DiscFaceInputs D J μ) {a b : O}
    (hab : a ≠ b) {input z : D.Generators a b} (f : Floer.V2.StationaryBubbleAt D J μ a b input z)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b z) z)
    (h : FullConverges D J ![a, b] (unaryInputs D a b z) z u (faceBuildingAt hI f)) :
    StripDiscConverges I z (stationaryBubbleSide f)
      (fun ζ ↦ (stationaryBubbleDisc f).disc (((stationaryBubbleDisc f).mark : ℂ) * standardCayley ζ))
      ((faceRepOut f).val.map.val.area form)
      (fun m ↦ unaryConfigurationStrip D a b z z (hI.markedStripData a b) (u m)) := by
  have h1 := stripDiscConverges_of_fullConverges hTP hI hab f u h
  rw [faceUpper_eq_stationaryBubbleSide, show faceDiscRead f = fun ζ ↦ (stationaryBubbleDisc f).disc
    (((stationaryBubbleDisc f).mark : ℂ) * standardCayley ζ) from
      funext (faceDiscRead_eq_stationaryBubbleDisc f)] at h1
  exact h1

end Area

/-! ### Every ordinary stage, the base stage included -/

section Stage

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL) (s : Finset E)

/-- Monotonicity on every stage label: area is `π` times the native determinant Maslov index. -/
theorem stage_area (j : Option (Finset E))
    (d : Disc (sphereProductModel (Dart E)) (mixedStageLabels G j)) :
    d.area (sphereProductForm (Dart E)) =
      Real.pi * (Stage.boundaryMaslov G φ j d.relClass : ℝ) := by
  cases j with
  | none => exact GraphCoefficients.graphVertexDisc_area_eq_pi_nativeMaslov G φ d
  | some s' => exact NativeGraphStage.disc_area_eq_pi_mul_maslov G φ s' d

/-- **The action for the stage `P(s)`** (every `s`, the base stage included). Unary configurations of the
retained stage geometry from the chord `z` to `z`, converging natively to the designated building of a
stationary-bubble face `f` (either side), are read at strip level by their published native strips: nodes,
positive scales tending to zero, smooth convergence of the translated strips to the stationary strip of
`z` away from the node and of the side-coordinate rescalings to the normalized chosen representative of
`f` in the half-plane coordinate, energies tending to `2π`. -/
theorem stage_stripDiscConverges
    (z : (Stage.geometry G φ P s).Generators none (some s))
    (f : Floer.V2.StationaryBubbles (Stage.geometry G φ P s) (Stage.boundaryStructure (E := E))
      (Stage.boundaryMaslov G φ) 1 ![none, some s]
      (unaryInputs (Stage.geometry G φ P s) none (some s) z) z)
    (u : ℕ → (Stage.geometry G φ P s).Configurations ![none, some s]
      (unaryInputs (Stage.geometry G φ P s) none (some s) z) z)
    (h : FullConverges (Stage.geometry G φ P s) (Stage.boundaryStructure (E := E)) ![none, some s]
      (unaryInputs (Stage.geometry G φ P s) none (some s) z) z u
      (stageDiscFaceBuilding G φ P s 1 ![none, some s]
        (unaryInputs (Stage.geometry G φ P s) none (some s) z) z f)) :
    StripDiscConverges (sphereProductModel (Dart E)) z (stationaryBubbleSide (bubblesAt f))
      (fun ζ ↦ (stationaryBubbleDisc (bubblesAt f)).disc
        (((stationaryBubbleDisc (bubblesAt f)).mark : ℂ) * standardCayley ζ))
      (2 * Real.pi) (fun m ↦ Stage.toStrip G φ P s z z (u m)) := by
  have hb : stageDiscFaceBuilding G φ P s 1 ![none, some s]
      (unaryInputs (Stage.geometry G φ P s) none (some s) z) z f =
        faceBuildingAt (stage_inputs G φ P s) (bubblesAt f) :=
    discFaceBuilding_one (stage_inputs G φ P s) _ _ _ f
  rw [hb] at h
  have h1 := stripDiscConverges_stationaryBubble (twoPointCharts_sphereProduct (Dart E))
    (stage_inputs G φ P s) (a := none) (b := some s) (Option.some_ne_none s).symm
    (bubblesAt (X := ![none, some s]) (x := unaryInputs (Stage.geometry G φ P s) none (some s) z)
      (z := z) f) u h
  rw [faceRepOut_area_eq (stage_area G φ)] at h1
  exact h1

/-- **The base stage `P(∅)`**, with no nonemptiness premise. -/
theorem base_stripDiscConverges
    (z : (Stage.geometry G φ P ∅).Generators none (some ∅))
    (f : Floer.V2.StationaryBubbles (Stage.geometry G φ P ∅) (Stage.boundaryStructure (E := E))
      (Stage.boundaryMaslov G φ) 1 ![none, some ∅]
      (unaryInputs (Stage.geometry G φ P ∅) none (some ∅) z) z)
    (u : ℕ → (Stage.geometry G φ P ∅).Configurations ![none, some ∅]
      (unaryInputs (Stage.geometry G φ P ∅) none (some ∅) z) z)
    (h : FullConverges (Stage.geometry G φ P ∅) (Stage.boundaryStructure (E := E)) ![none, some ∅]
      (unaryInputs (Stage.geometry G φ P ∅) none (some ∅) z) z u
      (stageDiscFaceBuilding G φ P ∅ 1 ![none, some ∅]
        (unaryInputs (Stage.geometry G φ P ∅) none (some ∅) z) z f)) :
    StripDiscConverges (sphereProductModel (Dart E)) z (stationaryBubbleSide (bubblesAt f))
      (fun ζ ↦ (stationaryBubbleDisc (bubblesAt f)).disc
        (((stationaryBubbleDisc (bubblesAt f)).mark : ℂ) * standardCayley ζ))
      (2 * Real.pi) (fun m ↦ Stage.toStrip G φ P ∅ z z (u m)) :=
  stage_stripDiscConverges G φ P ∅ z f u h

/-- **The retained stage reading**: the chosen nodes, scales and clauses. -/
def stageDiscReading (z : (Stage.geometry G φ P s).Generators none (some s))
    (f : Floer.V2.StationaryBubbles (Stage.geometry G φ P s) (Stage.boundaryStructure (E := E))
      (Stage.boundaryMaslov G φ) 1 ![none, some s]
      (unaryInputs (Stage.geometry G φ P s) none (some s) z) z)
    (u : ℕ → (Stage.geometry G φ P s).Configurations ![none, some s]
      (unaryInputs (Stage.geometry G φ P s) none (some s) z) z)
    (h : FullConverges (Stage.geometry G φ P s) (Stage.boundaryStructure (E := E)) ![none, some s]
      (unaryInputs (Stage.geometry G φ P s) none (some s) z) z u
      (stageDiscFaceBuilding G φ P s 1 ![none, some s]
        (unaryInputs (Stage.geometry G φ P s) none (some s) z) z f)) :
    StripDiscReading (sphereProductModel (Dart E)) z (stationaryBubbleSide (bubblesAt f))
      (fun ζ ↦ (stationaryBubbleDisc (bubblesAt f)).disc
        (((stationaryBubbleDisc (bubblesAt f)).mark : ℂ) * standardCayley ζ))
      (2 * Real.pi) (fun m ↦ Stage.toStrip G φ P s z z (u m)) :=
  Classical.choice (stage_stripDiscConverges G φ P s z f u h)

end Stage

/-! ### The local trine datum -/

section Trine

variable {εL : ℝ} (F : TrineKleinHilbertHeightFamily εL)
  (aL : JainFirst.Analysis.HilbertParameters)

/-- Monotonicity on both trine labels. -/
theorem trine_area (side : Bool)
    (d : Disc triangleModel (stripLabels globalTrine globalEquators side)) :
    d.area trineProductForm = Real.pi * (Trine.boundaryMaslov side d.relClass : ℝ) := by
  cases side with
  | false => exact trineNativeBoundaryDisc_area_eq_pi_mul_maslov false d
  | true => exact trineNativeBoundaryDisc_area_eq_pi_mul_maslov true d

/-- **The action for the local trine datum `S = F.data aL`.** -/
theorem trine_stripDiscConverges
    (z : (Trine.geometry F aL).Generators false true)
    (f : Floer.V2.StationaryBubbles (Trine.geometry F aL) Trine.boundaryStructure
      Trine.boundaryMaslov 1 ![false, true] (unaryInputs (Trine.geometry F aL) false true z) z)
    (u : ℕ → (Trine.geometry F aL).Configurations ![false, true]
      (unaryInputs (Trine.geometry F aL) false true z) z)
    (h : FullConverges (Trine.geometry F aL) Trine.boundaryStructure ![false, true]
      (unaryInputs (Trine.geometry F aL) false true z) z u
      (trineDiscFaceBuilding F aL 1 ![false, true]
        (unaryInputs (Trine.geometry F aL) false true z) z f)) :
    StripDiscConverges triangleModel z (stationaryBubbleSide (bubblesAt f))
      (fun ζ ↦ (stationaryBubbleDisc (bubblesAt f)).disc
        (((stationaryBubbleDisc (bubblesAt f)).mark : ℂ) * standardCayley ζ))
      (2 * Real.pi) (fun m ↦ Trine.toStrip F aL z z (u m)) := by
  have hb : trineDiscFaceBuilding F aL 1 ![false, true]
      (unaryInputs (Trine.geometry F aL) false true z) z f =
        faceBuildingAt (trine_inputs F aL) (bubblesAt f) :=
    discFaceBuilding_one (trine_inputs F aL) _ _ _ f
  rw [hb] at h
  have h1 := stripDiscConverges_stationaryBubble twoPointCharts_trineProduct
    (trine_inputs F aL) (a := false) (b := true) Bool.false_ne_true
    (bubblesAt (X := ![false, true]) (x := unaryInputs (Trine.geometry F aL) false true z)
      (z := z) f) u h
  rw [faceRepOut_area_eq trine_area] at h1
  exact h1

/-- **The retained trine reading.** -/
def trineDiscReading (z : (Trine.geometry F aL).Generators false true)
    (f : Floer.V2.StationaryBubbles (Trine.geometry F aL) Trine.boundaryStructure
      Trine.boundaryMaslov 1 ![false, true] (unaryInputs (Trine.geometry F aL) false true z) z)
    (u : ℕ → (Trine.geometry F aL).Configurations ![false, true]
      (unaryInputs (Trine.geometry F aL) false true z) z)
    (h : FullConverges (Trine.geometry F aL) Trine.boundaryStructure ![false, true]
      (unaryInputs (Trine.geometry F aL) false true z) z u
      (trineDiscFaceBuilding F aL 1 ![false, true]
        (unaryInputs (Trine.geometry F aL) false true z) z f)) :
    StripDiscReading triangleModel z (stationaryBubbleSide (bubblesAt f))
      (fun ζ ↦ (stationaryBubbleDisc (bubblesAt f)).disc
        (((stationaryBubbleDisc (bubblesAt f)).mark : ℂ) * standardCayley ζ))
      (2 * Real.pi) (fun m ↦ Trine.toStrip F aL z z (u m)) :=
  Classical.choice (trine_stripDiscConverges F aL z f u h)

end Trine

end JainFirst.Unconditional.DiscNativeConvergence
