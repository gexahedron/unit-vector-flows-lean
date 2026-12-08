module

public import JainFirst.Unconditional.DiscNativeConvergence.Families
public import JainFirst.Native.NativeDiscFacePreglueOrdinary
public import JainFirst.Native.NativeDiscFacePreglueTrineFibre
import all JainFirst.Floer.V2.Bubbling
import all JainFirst.Unconditional.DiscFaceBuildings.Face
import all JainFirst.Native.NativeDiscFacePreglueFaces

/-!
# Disc native convergence: the readings at the members of the face carriers

Blueprint action `collar-coverage--disc-native-convergence`.

The record reads native convergence at the face carriers of `nonlinear-estimates--disc-face-sections`: the
complete ordinary carrier `OrdinaryFaceCarrier P s` (every stage, `∅` included) and the trine carrier
`TrineFaceCarrier F aL`, whose members are triples `c = (z, upper, a)` of a full chord, a side and an element
`a` of the original Maslov-two fibre on that side, with the fixed marked representative `fibreDisc a` and the
published preglues `ordinaryPreglue a`, `trineFibrePreglue a`.

* `stage_lowerFibre_eq`, `stage_upperFibre_eq`, `trine_lowerFibre_eq`, `trine_upperFibre_eq`: the carrier
  fibres are literally the native face fibres of the retained unary geometries (`rfl`).
* `faceOfData`: the published native face `stationaryBubbleOfData` at a chord with a given summand, as a
  unary stationary-bubble face; `stageCarrierFace c`, `trineCarrierFace c`: the native face of a carrier
  member; `exists_stageCarrierFace`, `exists_trineCarrierFace`: every native face at `z` is one.
* `stageCarrierFace_side`, `_mark`, `_disc`, `_preglue` (and the trine versions): the side, the marked
  representative and the published preglue `stationaryBubblePreglue` of the native face are `upper`,
  `fibreDisc a` and `ordinaryPreglue a` / `trineFibrePreglue a`.
* `stageCarrier_stripDiscConverges`, `trineCarrier_stripDiscConverges`: the reading of
  `stage_stripDiscConverges` / `trine_stripDiscConverges` at the designated building of the native face of
  a carrier member, with the side `upper`, the limit `ζ ↦ (fibreDisc a).disc (mark · standardCayley ζ)` and
  energies tending to `2π`; `stageCarrierDiscReading`, `trineCarrierDiscReading` are the retained readings.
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

/-! ### Generic: changing the presentation of the side and of the limit -/

section Generic

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- The reading only depends on the values of the side and of the limit map. -/
theorem stripDiscConverges_congr {A : StripData form} {L₀ L₁ : Set M} {x : HamiltonianChord A L₀ L₁}
    {upper upper' : Bool} {disc disc' : ℂ → M} {En : ℝ} {w : ℕ → {v : Strip A x x // v.Nonstationary}}
    (hu : upper = upper') (hd : ∀ ζ, disc ζ = disc' ζ) (h : StripDiscConverges I x upper disc En w) :
    StripDiscConverges I x upper' disc' En w := by
  obtain rfl := funext hd
  subst hu
  exact h

variable {L : O → Set M} {D : NativeInterface.Geometry (form := form) L}
  {J : O → SmoothAlmostComplexStructure I M} {μ : ∀ a, DiscClass (L a) → ℤ}

/-- **The native face at the chord `z` with the summand `e`**: the published original carrier
`stationaryBubbleOfData` (input = output = `z`), as a unary stationary-bubble face. -/
@[no_expose] def faceOfData {a b : O} (z : D.Generators a b)
    (e : MaslovTwoEvaluationFiber (J a) (μ a) ⟨z.val chordStart, z.property.1⟩ ⊕
      MaslovTwoEvaluationFiber (J b) (μ b) ⟨z.val chordFinish, z.property.2.1⟩) :
    Floer.V2.StationaryBubbles D J μ 1 ![a, b] (unaryInputs D a b z) z :=
  stationaryBubbleOfData (D := D) (J := J) (μ := μ) (X := a) (Y := b)
    (input := unaryInputs D a b z 0) (output := z) rfl e

end Generic

/-! ### Every ordinary stage, the base stage included -/

section Stage

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters}
  (P : OrdinaryStageFamily G φ axes F aL) (s : Finset E)

/-- The lower carrier fibre at a stage chord is the lower native face fibre of the retained stage. -/
theorem stage_lowerFibre_eq (z : mixedStageChord G (P.data s) s) :
    OrdinaryFaceFibre G φ P s z false =
      MaslovTwoEvaluationFiber (Stage.boundaryStructure (E := E) none) (Stage.boundaryMaslov G φ none)
        (L := mixedStageLabels G none) ⟨z.val chordStart, z.property.1⟩ := rfl

/-- The upper carrier fibre at a stage chord is the upper native face fibre of the retained stage. -/
theorem stage_upperFibre_eq (z : mixedStageChord G (P.data s) s) :
    OrdinaryFaceFibre G φ P s z true =
      MaslovTwoEvaluationFiber (Stage.boundaryStructure (E := E) (some s))
        (Stage.boundaryMaslov G φ (some s))
        (L := mixedStageLabels G (some s)) ⟨z.val chordFinish, z.property.2.1⟩ := rfl

/-- The native summand of a carrier fibre element: the same element on the same side. -/
def stageCarrierSummand (z : mixedStageChord G (P.data s) s) :
    ∀ upper : Bool, OrdinaryFaceFibre G φ P s z upper →
      MaslovTwoEvaluationFiber (Stage.boundaryStructure (E := E) none) (Stage.boundaryMaslov G φ none)
          (L := mixedStageLabels G none) ⟨z.val chordStart, z.property.1⟩ ⊕
        MaslovTwoEvaluationFiber (Stage.boundaryStructure (E := E) (some s))
          (Stage.boundaryMaslov G φ (some s))
          (L := mixedStageLabels G (some s)) ⟨z.val chordFinish, z.property.2.1⟩
  | false, a => Sum.inl (cast (stage_lowerFibre_eq G φ P s z) a)
  | true, a => Sum.inr (cast (stage_upperFibre_eq G φ P s z) a)

/-- **The native face of a member `c = (z, upper, a)` of the complete stage disc-face carrier.** -/
def stageCarrierFace (c : OrdinaryFaceCarrier P s) :
    Floer.V2.StationaryBubbles (Stage.geometry G φ P s) (Stage.boundaryStructure (E := E))
      (Stage.boundaryMaslov G φ) 1 ![none, some s]
      (unaryInputs (Stage.geometry G φ P s) none (some s) c.1) c.1 :=
  faceOfData (D := Stage.geometry G φ P s) (J := Stage.boundaryStructure (E := E))
    (μ := Stage.boundaryMaslov G φ) (a := none) (b := some s) c.1
    (stageCarrierSummand G φ P s c.1 c.2.1 c.2.2)

/-- The native face of a carrier member, read as a face of its two labels. -/
abbrev stageCarrierBubble (c : OrdinaryFaceCarrier P s) :=
  bubblesAt (X := ![none, some s]) (x := unaryInputs (Stage.geometry G φ P s) none (some s) c.1)
    (z := c.1) (stageCarrierFace G φ P s c)

/-- **Every native face at a stage chord is the face of a carrier member.** -/
theorem exists_stageCarrierFace (z : mixedStageChord G (P.data s) s)
    (f : Floer.V2.StationaryBubbles (Stage.geometry G φ P s) (Stage.boundaryStructure (E := E))
      (Stage.boundaryMaslov G φ) 1 ![none, some s]
      (unaryInputs (Stage.geometry G φ P s) none (some s) z) z) :
    ∃ (upper : Bool) (a : OrdinaryFaceFibre G φ P s z upper), stageCarrierFace G φ P s ⟨z, upper, a⟩ = f := by
  obtain ⟨e | e, h⟩ := f
  · exact ⟨false, cast (stage_lowerFibre_eq G φ P s z).symm e, rfl⟩
  · exact ⟨true, cast (stage_upperFibre_eq G φ P s z).symm e, rfl⟩

/-- The side of the native face of a carrier member is its side. -/
theorem stageCarrierFace_side (c : OrdinaryFaceCarrier P s) :
    stationaryBubbleSide (stageCarrierBubble G φ P s c) = c.2.1 := by
  rcases c with ⟨z, _ | _, a⟩ <;> rfl

/-- The mark of the native face of a carrier member is the mark of `fibreDisc a`. -/
theorem stageCarrierFace_mark (c : OrdinaryFaceCarrier P s) :
    ((stationaryBubbleDisc (stageCarrierBubble G φ P s c)).mark : ℂ) = (fibreDisc c.2.2).mark := by
  rcases c with ⟨z, _ | _, a⟩ <;> rfl

/-- The disc of the native face of a carrier member is the disc of `fibreDisc a`. -/
theorem stageCarrierFace_disc (c : OrdinaryFaceCarrier P s) (w : ℂ) :
    (stationaryBubbleDisc (stageCarrierBubble G φ P s c)).disc w = (fibreDisc c.2.2).disc w := by
  rcases c with ⟨z, _ | _, a⟩ <;> rfl

/-- The published preglue of the native face of a carrier member is `ordinaryPreglue a`. -/
theorem stageCarrierFace_preglue (c : OrdinaryFaceCarrier P s) (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    stationaryBubblePreglue (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
      (stageCarrierBubble G φ P s c) node hε = ordinaryPreglue c.2.2 node hε := by
  rcases c with ⟨z, _ | _, a⟩ <;> rfl

/-- **The action at a member `c = (z, upper, a)` of the stage carrier** (every `s`, the base stage
included). Unary configurations of the retained stage geometry from `z` to `z` converging natively to the
designated building of the native face of `c` are read at strip level by their published native strips, at
the side `upper`, with the limit `ζ ↦ (fibreDisc a).disc (mark · standardCayley ζ)` and energies tending to
`2π`. -/
theorem stageCarrier_stripDiscConverges (c : OrdinaryFaceCarrier P s)
    (u : ℕ → (Stage.geometry G φ P s).Configurations ![none, some s]
      (unaryInputs (Stage.geometry G φ P s) none (some s) c.1) c.1)
    (h : FullConverges (Stage.geometry G φ P s) (Stage.boundaryStructure (E := E)) ![none, some s]
      (unaryInputs (Stage.geometry G φ P s) none (some s) c.1) c.1 u
      (stageDiscFaceBuilding G φ P s 1 ![none, some s]
        (unaryInputs (Stage.geometry G φ P s) none (some s) c.1) c.1 (stageCarrierFace G φ P s c))) :
    StripDiscConverges (sphereProductModel (Dart E)) c.1 c.2.1
      (fun ζ ↦ (fibreDisc c.2.2).disc (((fibreDisc c.2.2).mark : ℂ) * standardCayley ζ))
      (2 * Real.pi) (fun m ↦ Stage.toStrip G φ P s c.1 c.1 (u m)) := by
  have h1 := stage_stripDiscConverges G φ P s c.1 (stageCarrierFace G φ P s c) u h
  refine stripDiscConverges_congr (stageCarrierFace_side G φ P s c) (fun ζ ↦ ?_) h1
  simp only [stageCarrierFace_mark, stageCarrierFace_disc]

/-- **The retained reading at a stage carrier member.** -/
def stageCarrierDiscReading (c : OrdinaryFaceCarrier P s)
    (u : ℕ → (Stage.geometry G φ P s).Configurations ![none, some s]
      (unaryInputs (Stage.geometry G φ P s) none (some s) c.1) c.1)
    (h : FullConverges (Stage.geometry G φ P s) (Stage.boundaryStructure (E := E)) ![none, some s]
      (unaryInputs (Stage.geometry G φ P s) none (some s) c.1) c.1 u
      (stageDiscFaceBuilding G φ P s 1 ![none, some s]
        (unaryInputs (Stage.geometry G φ P s) none (some s) c.1) c.1 (stageCarrierFace G φ P s c))) :
    StripDiscReading (sphereProductModel (Dart E)) c.1 c.2.1
      (fun ζ ↦ (fibreDisc c.2.2).disc (((fibreDisc c.2.2).mark : ℂ) * standardCayley ζ))
      (2 * Real.pi) (fun m ↦ Stage.toStrip G φ P s c.1 c.1 (u m)) :=
  Classical.choice (stageCarrier_stripDiscConverges G φ P s c u h)

end Stage

/-! ### The local trine datum -/

section Trine

variable {εL : ℝ} (F : TrineKleinHilbertHeightFamily εL)
  (aL : JainFirst.Analysis.HilbertParameters)

/-- The lower carrier fibre of the trine datum is the lower native face fibre. -/
theorem trine_lowerFibre_eq (z : HamiltonianChord (F.data aL) globalTrine globalEquators) :
    TrineFaceFibre F aL z false =
      MaslovTwoEvaluationFiber (Trine.boundaryStructure false) (Trine.boundaryMaslov false)
        (L := stripLabels globalTrine globalEquators false) ⟨z.val chordStart, z.property.1⟩ := rfl

/-- The upper carrier fibre of the trine datum is the upper native face fibre. -/
theorem trine_upperFibre_eq (z : HamiltonianChord (F.data aL) globalTrine globalEquators) :
    TrineFaceFibre F aL z true =
      MaslovTwoEvaluationFiber (Trine.boundaryStructure true) (Trine.boundaryMaslov true)
        (L := stripLabels globalTrine globalEquators true) ⟨z.val chordFinish, z.property.2.1⟩ := rfl

/-- The native summand of a trine carrier fibre element: the same element on the same side. -/
def trineCarrierSummand (z : HamiltonianChord (F.data aL) globalTrine globalEquators) :
    ∀ upper : Bool, TrineFaceFibre F aL z upper →
      MaslovTwoEvaluationFiber (Trine.boundaryStructure false) (Trine.boundaryMaslov false)
          (L := stripLabels globalTrine globalEquators false) ⟨z.val chordStart, z.property.1⟩ ⊕
        MaslovTwoEvaluationFiber (Trine.boundaryStructure true) (Trine.boundaryMaslov true)
          (L := stripLabels globalTrine globalEquators true) ⟨z.val chordFinish, z.property.2.1⟩
  | false, b => Sum.inl (cast (trine_lowerFibre_eq F aL z) b)
  | true, b => Sum.inr (cast (trine_upperFibre_eq F aL z) b)

/-- **The native face of a member `c = (z, upper, b)` of the complete trine disc-face carrier.** -/
def trineCarrierFace (c : TrineFaceCarrier F aL) :
    Floer.V2.StationaryBubbles (Trine.geometry F aL) Trine.boundaryStructure Trine.boundaryMaslov 1
      ![false, true] (unaryInputs (Trine.geometry F aL) false true c.1) c.1 :=
  faceOfData (D := Trine.geometry F aL) (J := Trine.boundaryStructure) (μ := Trine.boundaryMaslov)
    (a := false) (b := true) c.1 (trineCarrierSummand F aL c.1 c.2.1 c.2.2)

/-- The native face of a trine carrier member, read as a face of its two labels. -/
abbrev trineCarrierBubble (c : TrineFaceCarrier F aL) :=
  bubblesAt (X := ![false, true]) (x := unaryInputs (Trine.geometry F aL) false true c.1) (z := c.1)
    (trineCarrierFace F aL c)

/-- **Every native face at a trine chord is the face of a carrier member.** -/
theorem exists_trineCarrierFace (z : HamiltonianChord (F.data aL) globalTrine globalEquators)
    (f : Floer.V2.StationaryBubbles (Trine.geometry F aL) Trine.boundaryStructure Trine.boundaryMaslov 1
      ![false, true] (unaryInputs (Trine.geometry F aL) false true z) z) :
    ∃ (upper : Bool) (b : TrineFaceFibre F aL z upper), trineCarrierFace F aL ⟨z, upper, b⟩ = f := by
  obtain ⟨e | e, h⟩ := f
  · exact ⟨false, cast (trine_lowerFibre_eq F aL z).symm e, rfl⟩
  · exact ⟨true, cast (trine_upperFibre_eq F aL z).symm e, rfl⟩

/-- The side of the native face of a trine carrier member is its side. -/
theorem trineCarrierFace_side (c : TrineFaceCarrier F aL) :
    stationaryBubbleSide (trineCarrierBubble F aL c) = c.2.1 := by
  rcases c with ⟨z, _ | _, b⟩ <;> rfl

/-- The mark of the native face of a trine carrier member is the mark of `fibreDisc b`. -/
theorem trineCarrierFace_mark (c : TrineFaceCarrier F aL) :
    ((stationaryBubbleDisc (trineCarrierBubble F aL c)).mark : ℂ) = (fibreDisc c.2.2).mark := by
  rcases c with ⟨z, _ | _, b⟩ <;> rfl

/-- The disc of the native face of a trine carrier member is the disc of `fibreDisc b`. -/
theorem trineCarrierFace_disc (c : TrineFaceCarrier F aL) (w : ℂ) :
    (stationaryBubbleDisc (trineCarrierBubble F aL c)).disc w = (fibreDisc c.2.2).disc w := by
  rcases c with ⟨z, _ | _, b⟩ <;> rfl

/-- The published preglue of the native face of a trine carrier member is `trineFibrePreglue b`. -/
theorem trineCarrierFace_preglue (c : TrineFaceCarrier F aL) (node : ℝ) {ε : ℝ} (hε : 0 < ε) :
    stationaryBubblePreglue isSymplectic_trineProductForm.isNondegenerate
      (trineCarrierBubble F aL c) node hε = trineFibrePreglue c.2.2 node hε := by
  rcases c with ⟨z, _ | _, b⟩ <;> rfl

/-- **The action at a member `c = (z, upper, b)` of the trine carrier.** -/
theorem trineCarrier_stripDiscConverges (c : TrineFaceCarrier F aL)
    (u : ℕ → (Trine.geometry F aL).Configurations ![false, true]
      (unaryInputs (Trine.geometry F aL) false true c.1) c.1)
    (h : FullConverges (Trine.geometry F aL) Trine.boundaryStructure ![false, true]
      (unaryInputs (Trine.geometry F aL) false true c.1) c.1 u
      (trineDiscFaceBuilding F aL 1 ![false, true]
        (unaryInputs (Trine.geometry F aL) false true c.1) c.1 (trineCarrierFace F aL c))) :
    StripDiscConverges triangleModel c.1 c.2.1
      (fun ζ ↦ (fibreDisc c.2.2).disc (((fibreDisc c.2.2).mark : ℂ) * standardCayley ζ))
      (2 * Real.pi) (fun m ↦ Trine.toStrip F aL c.1 c.1 (u m)) := by
  have h1 := trine_stripDiscConverges F aL c.1 (trineCarrierFace F aL c) u h
  refine stripDiscConverges_congr (trineCarrierFace_side F aL c) (fun ζ ↦ ?_) h1
  simp only [trineCarrierFace_mark, trineCarrierFace_disc]

/-- **The retained reading at a trine carrier member.** -/
def trineCarrierDiscReading (c : TrineFaceCarrier F aL)
    (u : ℕ → (Trine.geometry F aL).Configurations ![false, true]
      (unaryInputs (Trine.geometry F aL) false true c.1) c.1)
    (h : FullConverges (Trine.geometry F aL) Trine.boundaryStructure ![false, true]
      (unaryInputs (Trine.geometry F aL) false true c.1) c.1 u
      (trineDiscFaceBuilding F aL 1 ![false, true]
        (unaryInputs (Trine.geometry F aL) false true c.1) c.1 (trineCarrierFace F aL c))) :
    StripDiscReading triangleModel c.1 c.2.1
      (fun ζ ↦ (fibreDisc c.2.2).disc (((fibreDisc c.2.2).mark : ℂ) * standardCayley ζ))
      (2 * Real.pi) (fun m ↦ Trine.toStrip F aL c.1 c.1 (u m)) :=
  Classical.choice (trineCarrier_stripDiscConverges F aL c u h)

end Trine

end JainFirst.Unconditional.DiscNativeConvergence
