module

public import JainFirst.Unconditional.BrokenEndAcceptance.FibreCollar
public import JainFirst.Pairwise.NativeOrdinaryCoherentCollar
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage

/-!
# Broken-end acceptance at every ordinary stage, the base stage included

Blueprint action `strip-gluing--broken-end-acceptance`, family `P(s)`.

`K` is a punctured collar `NativeOrdinaryCoherentCollar.CollarFamily C` of the ordinary-stage correction family
`C` (the chosen collar of `collar-coverage--broken-collar` is the field `.ordinary` of its
`CommonCollarFamily`, over `C.toGeneral` of the coherent producer). For a member `b` of the complete carrier
`AllStageBrokenConfigurations G φ P` (every stage, `∅` included):

* `stageCollarStrip K b t`: the original collar strip at parameter `t`, i.e. the literal native recovery
  `C.nativeStrip b (1 / t)` of `C` at neck `1 / t` (`stageCollarStrip_val`), whose class is the collar point
  `(K.chart b t).val` (`stageCollarStrip_stripPoint`);
* `stripClassWithLabels_stageCollarStrip`: in every native geometry attached to `P.data b.stage`, the labelled
  class of every transported collar strip is the class `positiveBrokenClass` of the designated broken face of
  `b` (from the collar's retained class addition `K.class_add` and the classes of the two designated
  representatives);
* `stageClassFibreCollar`: the collar of `b` transported through `unaryConfigurationModuliHomeomorph` into the
  one-dimensional stratum of the class fibre (a `ClassFibreCollar` with parameter interval `Ioo 0 (1 / K.neck)`);
  `stageClassFibreCollar_passage`: passage back to `StripModuli` gives exactly the (transported) original
  collar point; `stageClassFibreCollar_unaryPolygonStripPoint`: the same in the form of the published consumers;
* `stageRetainedCollar`, `stage_brokenEndAcceptance`: on the retained native geometry
  `NativeRetainedUnaryGeometry.Stage.geometry G φ P b.stage` with literal attachments, in the class
  `(positiveFaceBuilding … face).class` of the designated broken face (`positiveFace_class`), every clause of
  the record; `base_brokenEndAcceptance`: the base-stage members.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology JainFirst.Floer
open JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction
open JainFirst.Unconditional.NativeStripConvergence
open JainFirst.Analysis.NativeCoherentBrokenCollar
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.BrokenEndAcceptance

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open JainFirst.Pairwise JainFirst.Unconditional.OrdinaryStage JainFirst.Analysis
open JainFirst.Unconditional.StageGluing.BaseCorrection JainFirst.Unconditional.StageGluing.Recovery
open JainFirst.Unconditional.SelectedWeight

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {G : Graph V E}
  {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
  {C : StageCorrectionFamily P hw}

/-! ### The original collar strips -/

section Collar

variable (K : NativeOrdinaryCoherentCollar.CollarFamily C) (b : AllStageBrokenConfigurations G φ P)

/-- **The original collar strip** of `b` at parameter `t`: the native representative `K.nativeStrip b t` of the
collar, with its retained nonstationarity. -/
def stageCollarStrip (t : Ioo (0 : ℝ) (1 / K.neck)) :
    {v : Strip (P.data b.stage) b.input b.output // v.Nonstationary} :=
  ⟨K.nativeStrip b t, K.nonstationary b (reciprocalNeckHomeomorph K.neck_pos t)⟩

/-- The collar strip is literally the native recovery of `C` at neck `1 / t`. -/
theorem stageCollarStrip_val (t : Ioo (0 : ℝ) (1 / K.neck)) :
    (stageCollarStrip K b t).val = C.nativeStrip b (1 / (t : ℝ))
      (K.threshold_le.trans (reciprocalNeckHomeomorph K.neck_pos t).property.le) := rfl

/-- The class of the collar strip is the collar point. -/
theorem stageCollarStrip_stripPoint (t : Ioo (0 : ℝ) (1 / K.neck)) :
    stripPoint (P.data b.stage) b.input b.output (stageCollarStrip K b t) = (K.chart b t).val :=
  (K.chart_eq_stripPoint b t).symm

/-- The quotient curve of the collar strips is an open embedding (it is the collar chart). -/
theorem isOpenEmbedding_stageCollarStrip :
    IsOpenEmbedding (fun t ↦ stripPoint (P.data b.stage) b.input b.output (stageCollarStrip K b t)) := by
  have h : (fun t ↦ stripPoint (P.data b.stage) b.input b.output (stageCollarStrip K b t)) =
      fun t ↦ ((K.chart b t : range _) : StripModuli b.input b.output) :=
    funext (stageCollarStrip_stripPoint K b)
  rw [h]
  exact (K.open_image b).isOpenEmbedding_subtypeVal.comp (K.chart b).isOpenEmbedding

/-- The retained class addition of the collar. -/
theorem stageCollarStrip_polygonClass (t : Ioo (0 : ℝ) (1 / K.neck)) :
    (stageCollarStrip K b t).val.polygonClass = b.left.val.polygonClass + b.right.val.polygonClass :=
  K.nativeStrip_class b t

end Collar

/-! ### Any native geometry attached to the stage -/

section Generic

variable {O : Type} {L : O → Set (Dart E → UnitSphere)}
  {D : NativeInterface.Geometry (form := sphereProductForm (Dart E)) L} {l₀ l₁ : O}
  (K : NativeOrdinaryCoherentCollar.CollarFamily C) (b : AllStageBrokenConfigurations G φ P)
  (hA : P.data b.stage = D.pairData l₀ l₁) (h₀ : G.vertexConstraint = L l₀)
  (h₁ : edgeStage b.stage = L l₁)
  (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![l₀, l₁] d =
    ⟨UnaryStrip.polygonData (D.pairData l₀ l₁) d,
      explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData l₀ l₁) d)⟩)
  (d : PolygonDomain 1) (hLa : IsClosed (L l₀)) (hLb : IsClosed (L l₁))

/-- **The class of the collar.** Every transported collar strip of `b` has labelled class the class of the
designated broken face of `b`. -/
theorem stripClassWithLabels_stageCollarStrip (t : Ioo (0 : ℝ) (1 / K.neck)) :
    stripClassWithLabels D l₀ l₁ (nonstationaryTransport hA h₀ h₁ (stageCollarStrip K b t)).val =
      Floer.V2.positiveBrokenClass D ![l₀, l₁] (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ b.input))
        (chordTransport hA h₀ h₁ b.output)
        (isolatedFace hData d hLa hLb (chordTransport hA h₀ h₁ b.middle)
          (isolatedTransport hA h₀ h₁ (leftClass b)) (isolatedTransport hA h₀ h₁ (rightClass b))) := by
  rw [positiveBrokenClass_isolatedFace hData d hLa hLb _ _ (nonstationaryTransport hA h₀ h₁ b.left)
      (nonstationaryTransport hA h₀ h₁ b.right)
      (stripPoint_nonstationaryTransport hA h₀ h₁ b.left _ rfl)
      (stripPoint_nonstationaryTransport hA h₀ h₁ b.right _ rfl),
    stripClassWithLabels_add _ _ _ (polygonClass_transport_add hA h₀ h₁ _ b.left b.right
      (stageCollarStrip_polygonClass K b t)), add_comm]

/-- **The broken end of `b` realized in its native class fibre.** The chosen collar `K` of `b`, transported
through `unaryConfigurationModuliHomeomorph` into the one-dimensional stratum of the class fibre of `B`, the
class of the designated broken face of `b` (`hB` names it). The parameter interval is the collar's own
`Ioo 0 (1 / K.neck)`; the native configuration at `t` is the transported collar strip filled at the mark `d`. -/
def stageClassFibreCollar (B : NativeInterface.RelativeClass L)
    (hB : Floer.V2.positiveBrokenClass D ![l₀, l₁] (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ b.input))
      (chordTransport hA h₀ h₁ b.output)
      (isolatedFace hData d hLa hLb (chordTransport hA h₀ h₁ b.middle)
        (isolatedTransport hA h₀ h₁ (leftClass b)) (isolatedTransport hA h₀ h₁ (rightClass b))) = B) :
    ClassFibreCollar D l₀ l₁ (chordTransport hA h₀ h₁ b.input) (chordTransport hA h₀ h₁ b.output) hData d
      hLa hLb B :=
  ClassFibreCollar.ofStrip hData d hLa hLb (1 / K.neck) (one_div_pos.2 K.neck_pos)
    (fun t ↦ nonstationaryTransport hA h₀ h₁ (stageCollarStrip K b t))
    (isOpenEmbedding_stripPoint_transport hA h₀ h₁ _ (isOpenEmbedding_stageCollarStrip K b))
    (fun t ↦ (stripClassWithLabels_stageCollarStrip K b hA h₀ h₁ hData d hLa hLb t).trans hB)

variable (B : NativeInterface.RelativeClass L)
  (hB : Floer.V2.positiveBrokenClass D ![l₀, l₁] (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ b.input))
    (chordTransport hA h₀ h₁ b.output)
    (isolatedFace hData d hLa hLb (chordTransport hA h₀ h₁ b.middle)
      (isolatedTransport hA h₀ h₁ (leftClass b)) (isolatedTransport hA h₀ h₁ (rightClass b))) = B)

/-- The parameter interval is the collar's own interval. -/
theorem stageClassFibreCollar_radius :
    (stageClassFibreCollar K b hA h₀ h₁ hData d hLa hLb B hB).radius = 1 / K.neck := rfl

/-- The strip at `t` is the transported original collar strip. -/
theorem stageClassFibreCollar_strip (t : Ioo (0 : ℝ) (1 / K.neck)) :
    (stageClassFibreCollar K b hA h₀ h₁ hData d hLa hLb B hB).strip t =
      nonstationaryTransport hA h₀ h₁ (stageCollarStrip K b t) := rfl

/-- **Represented by the literal coherent recovery.** The native strip read back from the native configuration
at `t` has literally the map of the native recovery `C.nativeStrip b (1 / t)` of `C` at neck `1 / t`. -/
theorem stageClassFibreCollar_native_map (t : Ioo (0 : ℝ) (1 / K.neck)) :
    (unaryConfigurationStrip D l₀ l₁ _ _ hData
        ((stageClassFibreCollar K b hA h₀ h₁ hData d hLa hLb B hB).native t)).val.map =
      (C.nativeStrip b (1 / (t : ℝ))
        (K.threshold_le.trans (reciprocalNeckHomeomorph K.neck_pos t).property.le)).map :=
  ((stageClassFibreCollar K b hA h₀ h₁ hData d hLa hLb B hB).native_map t).trans
    (nonstationaryTransport_map hA h₀ h₁ _)

/-- The native configuration at `t` is the transported collar strip filled at the mark `d`. -/
theorem stageClassFibreCollar_native (t : Ioo (0 : ℝ) (1 / K.neck)) :
    (stageClassFibreCollar K b hA h₀ h₁ hData d hLa hLb B hB).native t =
      unaryConfigurationOfStrip D l₀ l₁ _ _ hData d hLa hLb
        (nonstationaryTransport hA h₀ h₁ (stageCollarStrip K b t)) := rfl

/-- **Passage back to `StripModuli`** gives exactly the original collar point `(K.chart b t).val`, transported
along the attachment of `D`. -/
theorem stageClassFibreCollar_passage (t : Ioo (0 : ℝ) (1 / K.neck)) :
    unaryConfigurationModuliHomeomorph D l₀ l₁ _ _ hData d hLa hLb
        ((stageClassFibreCollar K b hA h₀ h₁ hData d hLa hLb B hB).chart t).val.val.val =
      stripModuliTransport hA h₀ h₁ b.input b.output (K.chart b t).val := by
  rw [(stageClassFibreCollar K b hA h₀ h₁ hData d hLa hLb B hB).passage t,
    ← stageCollarStrip_stripPoint K b t, stripModuliTransport_stripPoint]
  rfl

/-- The collar point at `t` is the transport of the original collar point through the inverse of the published
homeomorphism. -/
theorem stageClassFibreCollar_chart (t : Ioo (0 : ℝ) (1 / K.neck)) :
    ((stageClassFibreCollar K b hA h₀ h₁ hData d hLa hLb B hB).chart t).val.val.val =
      (unaryConfigurationModuliHomeomorph D l₀ l₁ _ _ hData d hLa hLb).symm
        (stripModuliTransport hA h₀ h₁ b.input b.output (K.chart b t).val) := by
  rw [← stageClassFibreCollar_passage K b hA h₀ h₁ hData d hLa hLb B hB t, Homeomorph.symm_apply_apply]

/-- **Consumer form.** The collar points are represented, through `unaryPolygonStripPoint`, by the transported
native representatives of the collar: the hypothesis `hRep` of the published converse
`NativeBreakingFaceParameterLimit.tendsto_stage_collar_parameter_of_nativeConv` for the sequence of collar
points at any parameters. -/
theorem stageClassFibreCollar_unaryPolygonStripPoint (t : Ioo (0 : ℝ) (1 / K.neck)) :
    stripPoint (D.pairData l₀ l₁) _ _ (nonstationaryTransport hA h₀ h₁
        ⟨K.nativeStrip b t, K.nonstationary b (reciprocalNeckHomeomorph K.neck_pos t)⟩) =
      unaryPolygonStripPoint hData d hLa hLb _ _ B
        ((stageClassFibreCollar K b hA h₀ h₁ hData d hLa hLb B hB).chart t).val :=
  ((stageClassFibreCollar K b hA h₀ h₁ hData d hLa hLb B hB).unaryPolygonStripPoint_chart t).symm

end Generic

/-! ### The retained native geometry of the stage -/

section Retained

open JainFirst.Unconditional.NativeRetainedUnaryGeometry

variable (K : NativeOrdinaryCoherentCollar.CollarFamily C) (b : AllStageBrokenConfigurations G φ P)
  (d : PolygonDomain 1)

/-- The designated broken face of `b` on the retained geometry of its stage. -/
abbrev stageRetainedFace :
    Floer.V2.PositiveBroken (Stage.geometry G φ P b.stage) ![none, some b.stage]
      (unaryInputs (Stage.geometry G φ P b.stage) none (some b.stage) b.input) b.output :=
  isolatedFace (Stage.markedStripData G φ P b.stage none (some b.stage)) d
    (Stage.label_closed G φ none) (Stage.label_closed G φ (some b.stage)) b.middle (leftClass b)
    (rightClass b)

/-- **The broken end of `b` on the retained native geometry** of its stage, in the class fibre of `B`, the class
of the designated broken face (`hB` names it). All attachments are literal (`rfl`). -/
def stageRetainedCollar (B : NativeInterface.RelativeClass (mixedStageLabels G))
    (hB : Floer.V2.positiveBrokenClass (Stage.geometry G φ P b.stage) ![none, some b.stage]
      (unaryInputs (Stage.geometry G φ P b.stage) none (some b.stage) b.input) b.output
      (stageRetainedFace b d) = B) :
    ClassFibreCollar (Stage.geometry G φ P b.stage) none (some b.stage) b.input b.output
      (Stage.markedStripData G φ P b.stage none (some b.stage)) d (Stage.label_closed G φ none)
      (Stage.label_closed G φ (some b.stage)) B :=
  stageClassFibreCollar (D := Stage.geometry G φ P b.stage) (l₀ := none) (l₁ := some b.stage) K b rfl rfl
    rfl (Stage.markedStripData G φ P b.stage none (some b.stage)) d (Stage.label_closed G φ none)
    (Stage.label_closed G φ (some b.stage)) B hB

/-- The class of the designated broken face is `positiveFace_class`, for every family `J` of structures. -/
theorem stageRetained_class
    (J : Option (Finset E) →
      SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)) :
    Floer.V2.positiveBrokenClass (Stage.geometry G φ P b.stage) ![none, some b.stage]
        (unaryInputs (Stage.geometry G φ P b.stage) none (some b.stage) b.input) b.output
        (stageRetainedFace b d) =
      (positiveFaceBuilding (Stage.geometry G φ P b.stage) J ![none, some b.stage]
        (unaryInputs (Stage.geometry G φ P b.stage) none (some b.stage) b.input) b.output
        (unaryComponentStable_of_markedStripData (Stage.markedStripData G φ P b.stage))
        (stageRetainedFace b d)).class (Stage.geometry G φ P b.stage) J :=
  (positiveFace_class _ _ _ _ _ _ _).symm

/-- The retained quotient homeomorphism reads the same forward map as the published homeomorphism at any
mark. -/
theorem stage_quotientHomeomorph_apply (input output : mixedStageChord G (P.data b.stage) b.stage)
    (q : (Stage.geometry G φ P b.stage).Moduli ![none, some b.stage]
      (unaryInputs (Stage.geometry G φ P b.stage) none (some b.stage) input) output) :
    Stage.quotientHomeomorph G φ P b.stage input output q =
      unaryConfigurationModuliHomeomorph (Stage.geometry G φ P b.stage) none (some b.stage) input output
        (Stage.markedStripData G φ P b.stage none (some b.stage)) d (Stage.label_closed G φ none)
        (Stage.label_closed G φ (some b.stage)) q :=
  homeomorph_apply_mark _ _ _ _ d _ _ q

/-- **Passage back** on the retained geometry: the retained quotient homeomorphism sends the collar point at `t`
to exactly the original collar point `(K.chart b t).val`. -/
theorem stageRetainedCollar_passage (B : NativeInterface.RelativeClass (mixedStageLabels G))
    (hB : Floer.V2.positiveBrokenClass (Stage.geometry G φ P b.stage) ![none, some b.stage]
      (unaryInputs (Stage.geometry G φ P b.stage) none (some b.stage) b.input) b.output
      (stageRetainedFace b d) = B)
    (t : Ioo (0 : ℝ) (1 / K.neck)) :
    Stage.quotientHomeomorph G φ P b.stage b.input b.output
        ((stageRetainedCollar K b d B hB).chart t).val.val.val = (K.chart b t).val :=
  (stage_quotientHomeomorph_apply b d b.input b.output _).trans
    (stageClassFibreCollar_passage (D := Stage.geometry G φ P b.stage) (l₀ := none)
      (l₁ := some b.stage) K b rfl rfl rfl _ d _ _ B hB t)

/-- **The action at every ordinary stage, on the retained native geometry** `Stage.geometry G φ P b.stage`
(every stage, the base stage `∅` included; any structures `J`, any mark `d`). Let
`c := stageRetainedCollar K b d B (stageRetained_class b d J)` with `B` the class
`(positiveFaceBuilding … (stageRetainedFace b d)).class` of the designated broken face of `b`. Then:
the parameter interval of `c` is the collar's `Ioo 0 (1 / K.neck)`; `c.chart` is a homeomorphism onto the open
subset `c.image` of `OneDimensionalPolygons` of class `B`, and an open embedding into it; at every parameter `t`,
the collar point is the image of the original collar point `(K.chart b t).val` under the inverse of the
retained quotient homeomorphism, passage back gives exactly `(K.chart b t).val`, the native configuration
`c.native t` represents the collar point and its read-back strip (`Stage.toStrip`) is literally the collar's
native representative `K.nativeStrip b t`, which is the native recovery `C.nativeStrip b (1 / t)` of `C`. -/
theorem stage_brokenEndAcceptance
    (J : Option (Finset E) →
      SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)) :
    (stageRetainedCollar K b d _ (stageRetained_class b d J)).radius = 1 / K.neck ∧
      IsOpen (stageRetainedCollar K b d _ (stageRetained_class b d J)).image ∧
      IsOpenEmbedding (fun t ↦ ((stageRetainedCollar K b d _ (stageRetained_class b d J)).chart t).val) ∧
      ∀ t : Ioo (0 : ℝ) (1 / K.neck),
        ((stageRetainedCollar K b d _ (stageRetained_class b d J)).chart t).val.val.val =
            (Stage.quotientHomeomorph G φ P b.stage b.input b.output).symm (K.chart b t).val ∧
          Stage.quotientHomeomorph G φ P b.stage b.input b.output
              ((stageRetainedCollar K b d _ (stageRetained_class b d J)).chart t).val.val.val =
            (K.chart b t).val ∧
          (Stage.geometry G φ P b.stage).moduliClass ![none, some b.stage]
              (unaryInputs (Stage.geometry G φ P b.stage) none (some b.stage) b.input) b.output
              ((stageRetainedCollar K b d _ (stageRetained_class b d J)).chart t).val.val.val =
            (positiveFaceBuilding (Stage.geometry G φ P b.stage) J ![none, some b.stage]
              (unaryInputs (Stage.geometry G φ P b.stage) none (some b.stage) b.input) b.output
              (unaryComponentStable_of_markedStripData (Stage.markedStripData G φ P b.stage))
              (stageRetainedFace b d)).class (Stage.geometry G φ P b.stage) J ∧
          moduliPoint (Stage.geometry G φ P b.stage) ![none, some b.stage]
              (unaryInputs (Stage.geometry G φ P b.stage) none (some b.stage) b.input) b.output
              ((stageRetainedCollar K b d _ (stageRetained_class b d J)).native t) =
            ((stageRetainedCollar K b d _ (stageRetained_class b d J)).chart t).val.val.val ∧
          Stage.toStrip G φ P b.stage b.input b.output
              ((stageRetainedCollar K b d _ (stageRetained_class b d J)).native t) =
            ⟨K.nativeStrip b t, K.nonstationary b (reciprocalNeckHomeomorph K.neck_pos t)⟩ ∧
          K.nativeStrip b t = C.nativeStrip b (1 / (t : ℝ))
            (K.threshold_le.trans (reciprocalNeckHomeomorph K.neck_pos t).property.le) :=
  ⟨rfl, (stageRetainedCollar K b d _ (stageRetained_class b d J)).isOpen_image,
    (stageRetainedCollar K b d _ (stageRetained_class b d J)).isOpenEmbedding_chart, fun t ↦
    ⟨(Homeomorph.eq_symm_apply _).2 (stageRetainedCollar_passage K b d _ _ t),
      stageRetainedCollar_passage K b d _ _ t,
      (stageRetainedCollar K b d _ (stageRetained_class b d J)).moduliClass_chart t,
      (stageRetainedCollar K b d _ (stageRetained_class b d J)).native_moduliPoint t,
      (stageRetainedCollar K b d _ (stageRetained_class b d J)).native_strip t, rfl⟩⟩

/-- **The base stage.** The same for every member `Sum.inr b₀` of the base-stage carrier: its stage is `∅`, its
retained geometry is that of `P.data ∅`. -/
theorem base_brokenEndAcceptance (b₀ : BaseBrokenConfigurations G φ P)
    (J : Option (Finset E) →
      SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)) :
    AllStageBrokenConfigurations.stage (G := G) (φ := φ) (P := P) (Sum.inr b₀) = ∅ ∧
      (stageRetainedCollar K (Sum.inr b₀) d _ (stageRetained_class (Sum.inr b₀) d J)).radius =
        1 / K.neck ∧
      ∀ t : Ioo (0 : ℝ) (1 / K.neck),
        Stage.quotientHomeomorph G φ P ∅ (AllStageBrokenConfigurations.input (Sum.inr b₀))
            (AllStageBrokenConfigurations.output (Sum.inr b₀))
            ((stageRetainedCollar K (Sum.inr b₀) d _
              (stageRetained_class (Sum.inr b₀) d J)).chart t).val.val.val =
          (K.chart (Sum.inr b₀) t).val :=
  ⟨rfl, rfl, fun t ↦ (stage_brokenEndAcceptance K (Sum.inr b₀) d J).2.2.2 t |>.2.1⟩

end Retained

end JainFirst.Unconditional.BrokenEndAcceptance
