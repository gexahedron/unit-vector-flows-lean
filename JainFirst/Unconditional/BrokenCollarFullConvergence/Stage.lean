module

public import JainFirst.Unconditional.BrokenCollarFullConvergence.Neck
public import JainFirst.Pairwise.NativeOrdinaryCoherentCollar
public import JainFirst.Pairwise.NativeOrdinaryCoherentApplications
public import JainFirst.Unconditional.NativeRetainedUnaryGeometry.Stage
public import JainFirst.Unconditional.NativeStripConvergence.Dictionary
public import JainFirst.Unconditional.NativeStripConvergence.SphereCharts
public import JainFirst.NativeInterface.V2.UnaryConfigurationFill
import all JainFirst.Unconditional.Extraction.Interface
import all JainFirst.Unconditional.Extraction.FaceAssembly

/-!
# Broken-collar full convergence on every ordinary stage, the base stage included

Blueprint action `collar-coverage--broken-collar-full-convergence`, ordinary stages `P(s)`.

`K` is the coherent ordinary-stage correction family (`StageCoherentCorrectionFamily`, its general
projection `K.toGeneral = K.family`) and `L'` the published punctured collar of that same family
(`NativeOrdinaryCoherentCollar.CollarFamily K.family`). For a member `b` of the complete carrier
`AllStageBrokenConfigurations G φ P` (every stage, the base stage `∅` included) the collar point at
parameter `t` is represented by the native recovery `L'.nativeStrip b t` of `K` at neck `1 / t`.

* `fullConverges_stage_collar`: for a native geometry `D` attached to `P.data b.stage` (the
  attachment equalities of the published converse `tendsto_stage_collar_parameter_of_nativeConv`)
  and every parameter sequence `t m → 0`, native configurations whose native strips are these
  recoveries `FullConverge` to the published face building of `b`.
* `nativeConv_stage_collar`: the same in the form of the consumers: every sequence of
  one-dimensional native polygons representing the collar points converges natively (`nativeConv`)
  to the face `f` of `b` for the published `assembledFaceBuildings`.
* `fullConverges_retained_stage`: on the retained native geometry
  `NativeRetainedUnaryGeometry.Stage.geometry G φ P b.stage` itself, with all attachments literal,
  the filled recoveries `stageCollarConfiguration` fully converge to the face building, which is the
  class of the two-level strip chain of the orbit representatives of `b`'s two classes.
* `fullConverges_retained_baseStage`: the base-stage members.

Inputs, all applied to the same `K`, `L'`, `b`: the coherent physical jets
(`NativeOrdinaryCoherentApplications.physicalJets K`, original shifts `-R`, `+R`), the exact
energy and class addition retained by the collar (`L'.nativeStrip_energy`, `L'.nativeStrip_class`),
and its nonstationarity. Nothing is chosen again.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology JainFirst.Floer
open JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction JainFirst.Unconditional.Gluing
open JainFirst.Unconditional.NativeStripConvergence
open JainFirst.Analysis.NativeCoherentBrokenCollar
open JainFirst.Floer.SplitProduct (IsolatedStrip)
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.BrokenCollarFullConvergence

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 240000

open JainFirst.Pairwise JainFirst.Unconditional.OrdinaryStage JainFirst.Analysis
open JainFirst.Unconditional.StageGluing.BaseCorrection
open JainFirst.Unconditional.SelectedWeight
open JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices
open JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource
open JainFirst.Unconditional.StageCoherentCorrections (StageCoherentCorrectionFamily)

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {G : Graph V E}
  {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
  {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL}
  {δ : ℝ} {hw : StageWeight G φ P δ} {S : AllStageTwistedSourceThreshold G φ hw}
  {C : AllStagePhysicalPhaseSlices G φ hw S}

section Generic

variable {O : Type} {L : O → Set (Dart E → UnitSphere)}
  {D : NativeInterface.Geometry (form := sphereProductForm (Dart E)) L}
  {J : O → SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {μ : ∀ a, DiscClass (L a) → ℤ} {l₀ l₁ : O}

/-- **Ordinary stages: collar parameter tending to zero gives full convergence.**

For a native geometry `D` attached to the stage of `b` (`P.data b.stage = D.pairData l₀ l₁`,
`G.vertexConstraint = L l₀`, `edgeStage b.stage = L l₁`) with explicit unary strip data at
`(l₀, l₁)`, every sequence `t m → 0` of parameters of the collar `L'` of the coherent family `K`,
and every sequence of native configurations whose native strips are the recoveries
`L'.nativeStrip b (t m)` of `K` at neck `1 / t m`: the configurations `FullConverge` to the
published face building of the transported member, `positiveFaceBuilding … (isolatedFace …
(leftClass b) (rightClass b))`. -/
theorem fullConverges_stage_collar (b : AllStageBrokenConfigurations G φ P)
    (hA : P.data b.stage = D.pairData l₀ l₁)
    (h₀ : G.vertexConstraint = L l₀) (h₁ : edgeStage b.stage = L l₁)
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![l₀, l₁] d =
      ⟨UnaryStrip.polygonData (D.pairData l₀ l₁) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData l₀ l₁) d)⟩)
    (hU : UnaryComponentStable D J) (d : PolygonDomain 1)
    {K : StageCoherentCorrectionFamily S C}
    (L' : NativeOrdinaryCoherentCollar.CollarFamily K.family)
    (ts : ℕ → Ioo (0 : ℝ) (1 / L'.neck)) (hts : Tendsto (fun m ↦ (ts m).val) atTop (𝓝 0))
    (u : ℕ → D.Configurations ![l₀, l₁]
      (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ b.input)) (chordTransport hA h₀ h₁ b.output))
    (hu : ∀ m, (unaryConfigurationStrip D l₀ l₁ _ _ hData (u m)).val.map =
      (L'.nativeStrip b (ts m)).map) :
    FullConverges D J ![l₀, l₁] (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ b.input))
      (chordTransport hA h₀ h₁ b.output) u
      (positiveFaceBuilding D J ![l₀, l₁] (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ b.input))
        (chordTransport hA h₀ h₁ b.output) hU
        (isolatedFace hData d (h₀ ▸ Floer.V4.isClosed_vertexConstraint G)
          (h₁ ▸ isClosed_edgeStage b.stage) (chordTransport hA h₀ h₁ b.middle)
          (isolatedTransport hA h₀ h₁ (leftClass b)) (isolatedTransport hA h₀ h₁ (rightClass b)))) := by
  let R : ℕ → ℝ := fun m ↦ ((reciprocalNeckHomeomorph L'.neck_pos (ts m) : Ioi L'.neck) : ℝ)
  have hNeck : ∀ m, K.toGeneral.threshold ≤ R m := fun m ↦
    L'.threshold_le.trans (reciprocalNeckHomeomorph L'.neck_pos (ts m)).property.le
  have hR : Tendsto R atTop atTop := tendsto_reciprocalNeck L'.neck_pos ts hts
  obtain ⟨jL, jR⟩ := NativeOrdinaryCoherentApplications.physicalJets K b R hR hNeck
  let w : ℕ → {v : Strip (P.data b.stage) b.input b.output // v.Nonstationary} := fun m ↦
    ⟨L'.nativeStrip b (ts m), L'.nonstationary b (reciprocalNeckHomeomorph L'.neck_pos (ts m))⟩
  refine fullConverges_isolatedFace_of_chartJets hData (twoPointCharts_sphereProduct (Dart E)) hU d
    (h₀ ▸ Floer.V4.isClosed_vertexConstraint G) (h₁ ▸ isClosed_edgeStage b.stage)
    (chordTransport hA h₀ h₁ b.middle) (isolatedTransport hA h₀ h₁ (leftClass b))
    (isolatedTransport hA h₀ h₁ (rightClass b))
    (nonstationaryTransport hA h₀ h₁ b.left) (nonstationaryTransport hA h₀ h₁ b.right)
    (stripPoint_nonstationaryTransport hA h₀ h₁ b.left _ rfl)
    (stripPoint_nonstationaryTransport hA h₀ h₁ b.right _ rfl)
    (fun m ↦ (nonstationaryTransport hA h₀ h₁ (w m)).val) R hR ?_ ?_ ?_ ?_ u
    (fun m ↦ (hu m).trans (nonstationaryTransport_map hA h₀ h₁ (w m)).symm)
  · have e1 : (fun m (z : ℝ × ℝ) ↦
          stripMap (nonstationaryTransport hA h₀ h₁ (w m)).val.map (z.1 - R m, z.2)) =
        fun m ↦ stripMap ((K.toGeneral.nativeStrip b (R m) (hNeck m)).longitudinalShift
          (-(R m))).map := by
      funext m z
      rw [nonstationaryTransport_map, Strip.longitudinalShift_map, stripMap_compactStripShift,
        ← sub_eq_add_neg]
      rfl
    have e2 : stripMap (nonstationaryTransport hA h₀ h₁ b.left).val.map = stripMap b.left.val.map := by
      rw [nonstationaryTransport_map]
    rw [e1, e2]
    exact jL
  · have e1 : (fun m (z : ℝ × ℝ) ↦
          stripMap (nonstationaryTransport hA h₀ h₁ (w m)).val.map (z.1 + R m, z.2)) =
        fun m ↦ stripMap ((K.toGeneral.nativeStrip b (R m) (hNeck m)).longitudinalShift
          (R m)).map := by
      funext m z
      rw [nonstationaryTransport_map, Strip.longitudinalShift_map, stripMap_compactStripShift]
      rfl
    have e2 : stripMap (nonstationaryTransport hA h₀ h₁ b.right).val.map =
        stripMap b.right.val.map := by
      rw [nonstationaryTransport_map]
    rw [e1, e2]
    exact jR
  · have hE : (fun m ↦ (nonstationaryTransport hA h₀ h₁ (w m)).val.energy) = fun _ ↦
        (nonstationaryTransport hA h₀ h₁ b.left).val.energy +
          (nonstationaryTransport hA h₀ h₁ b.right).val.energy := by
      funext m
      rw [nonstationaryTransport_energy, nonstationaryTransport_energy,
        nonstationaryTransport_energy]
      exact L'.nativeStrip_energy b (ts m)
    rw [hE]
    exact tendsto_const_nhds
  · exact Eventually.of_forall fun m ↦ nonstationaryTransport_polygonClass_add hA h₀ h₁ (w m)
      b.left b.right (L'.nativeStrip_class b (ts m))

/-- **Ordinary stages, consumer form.** For the published face buildings
`assembledFaceBuildings D J μ hU stat` (any stationary assignment), a face `f` of class `B` whose
codimension-one face is the face of the transported member `b`, and every sequence of
one-dimensional native polygons representing the collar points at parameters `t m → 0` (the
hypothesis `hRep` of the published converse `tendsto_stage_collar_parameter_of_nativeConv`), the
sequence converges natively to `f`: the filled recoveries are lifts that `FullConverge` to the face
building. -/
theorem nativeConv_stage_collar [Nonempty (FullBuilding D J)]
    (b : AllStageBrokenConfigurations G φ P) (hA : P.data b.stage = D.pairData l₀ l₁)
    (h₀ : G.vertexConstraint = L l₀) (h₁ : edgeStage b.stage = L l₁)
    (hData : ∀ d : PolygonDomain 1, unaryMarkedData D ![l₀, l₁] d =
      ⟨UnaryStrip.polygonData (D.pairData l₀ l₁) d,
        explicitPolygonExpansion (UnaryStrip.polygonData (D.pairData l₀ l₁) d)⟩)
    (hU : UnaryComponentStable D J)
    (stat : ∀ n (X : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
      (z : D.Generators (X 0) (X (Fin.last n))),
      Floer.V2.StationaryBubbles D J μ n X x z → FullBuilding D J)
    (d : PolygonDomain 1) {B : NativeInterface.RelativeClass L}
    (f : FacesOfClass D J μ ![l₀, l₁] (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ b.input))
      (chordTransport hA h₀ h₁ b.output) B)
    (hf : f.val = Sum.inl (isolatedFace hData d (h₀ ▸ Floer.V4.isClosed_vertexConstraint G)
      (h₁ ▸ isClosed_edgeStage b.stage) (chordTransport hA h₀ h₁ b.middle)
      (isolatedTransport hA h₀ h₁ (leftClass b)) (isolatedTransport hA h₀ h₁ (rightClass b))))
    {K : StageCoherentCorrectionFamily S C}
    (L' : NativeOrdinaryCoherentCollar.CollarFamily K.family)
    (seq : ℕ → D.OneDimensionalPolygons ![l₀, l₁]
      (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ b.input)) (chordTransport hA h₀ h₁ b.output) B)
    (ts : ℕ → Ioo (0 : ℝ) (1 / L'.neck))
    (hRep : ∀ n, stripPoint (D.pairData l₀ l₁) _ _ (nonstationaryTransport hA h₀ h₁
        ⟨L'.nativeStrip b (ts n), L'.nonstationary b (reciprocalNeckHomeomorph L'.neck_pos (ts n))⟩) =
        unaryPolygonStripPoint hData d (h₀ ▸ Floer.V4.isClosed_vertexConstraint G)
          (h₁ ▸ isClosed_edgeStage b.stage) _ _ B (seq n))
    (hts : Tendsto (fun n ↦ (ts n).val) atTop (𝓝 (0 : ℝ))) :
    nativeConv (assembledFaceBuildings D J μ hU stat) ![l₀, l₁]
      (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ b.input))
      (chordTransport hA h₀ h₁ b.output) B seq (Sum.inr f) := by
  have hLa : IsClosed (L l₀) := h₀ ▸ Floer.V4.isClosed_vertexConstraint G
  have hLb : IsClosed (L l₁) := h₁ ▸ isClosed_edgeStage b.stage
  let w : ℕ → {v : Strip (D.pairData l₀ l₁) (chordTransport hA h₀ h₁ b.input)
      (chordTransport hA h₀ h₁ b.output) // v.Nonstationary} := fun n ↦
    nonstationaryTransport hA h₀ h₁
      ⟨L'.nativeStrip b (ts n), L'.nonstationary b (reciprocalNeckHomeomorph L'.neck_pos (ts n))⟩
  let u : ℕ → D.Configurations ![l₀, l₁]
      (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ b.input)) (chordTransport hA h₀ h₁ b.output) :=
    fun n ↦ unaryConfigurationOfStrip D l₀ l₁ _ _ hData d hLa hLb (w n)
  have hmap (n : ℕ) : (unaryConfigurationStrip D l₀ l₁ _ _ hData (u n)).val.map = (w n).val.map :=
    unaryConfigurationStrip_ofStrip_map D l₀ l₁ _ _ hData d hLa hLb (w n)
  refine ⟨u, fun n ↦ ?_, ?_⟩
  · apply (unaryConfigurationModuliHomeomorph D l₀ l₁ _ _ hData d hLa hLb).injective
    rw [← stripPoint_unaryConfigurationStrip hData _ _ d hLa hLb (u n)]
    exact (stripPoint_eq_of_map_eq (hmap n)).trans (hRep n)
  · have hF : (assembledFaceBuildings D J μ hU stat).toFull 1 ![l₀, l₁]
        (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ b.input)) (chordTransport hA h₀ h₁ b.output)
        B (Sum.inr f) =
        positiveFaceBuilding D J ![l₀, l₁] (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ b.input))
          (chordTransport hA h₀ h₁ b.output) hU
          (isolatedFace hData d (h₀ ▸ Floer.V4.isClosed_vertexConstraint G)
            (h₁ ▸ isClosed_edgeStage b.stage) (chordTransport hA h₀ h₁ b.middle)
            (isolatedTransport hA h₀ h₁ (leftClass b))
            (isolatedTransport hA h₀ h₁ (rightClass b))) := by
      change faceMap D J μ hU stat 1 ![l₀, l₁]
        (unaryInputs D l₀ l₁ (chordTransport hA h₀ h₁ b.input)) (chordTransport hA h₀ h₁ b.output)
        f.val = _
      rw [hf]
      rfl
    rw [hF]
    exact fullConverges_stage_collar b hA h₀ h₁ hData hU d L' ts hts u
      (fun n ↦ (hmap n).trans (nonstationaryTransport_map hA h₀ h₁ _))

end Generic

section Retained

/-- **The native configuration of a collar point** on the retained stage geometry
`NativeRetainedUnaryGeometry.Stage.geometry G φ P b.stage`: the native recovery
`L'.nativeStrip b t` of the coherent family at neck `1 / t`, filled at the mark `d`. Its native
strip is that recovery (`stageCollarConfiguration_map`). -/
def stageCollarConfiguration (b : AllStageBrokenConfigurations G φ P) (d : PolygonDomain 1)
    {K : StageCoherentCorrectionFamily S C}
    (L' : NativeOrdinaryCoherentCollar.CollarFamily K.family) (t : Ioo (0 : ℝ) (1 / L'.neck)) :
    (NativeRetainedUnaryGeometry.Stage.geometry G φ P b.stage).Configurations ![none, some b.stage]
      (unaryInputs (NativeRetainedUnaryGeometry.Stage.geometry G φ P b.stage) none (some b.stage)
        b.input) b.output :=
  unaryConfigurationOfStrip (NativeRetainedUnaryGeometry.Stage.geometry G φ P b.stage) none
    (some b.stage) b.input b.output
    (NativeRetainedUnaryGeometry.Stage.markedStripData G φ P b.stage none (some b.stage)) d
    (NativeRetainedUnaryGeometry.Stage.label_closed G φ none)
    (NativeRetainedUnaryGeometry.Stage.label_closed G φ (some b.stage))
    ⟨L'.nativeStrip b t, L'.nonstationary b (reciprocalNeckHomeomorph L'.neck_pos t)⟩

omit [DecidableEq V] in
/-- The native strip of the configuration of a collar point is the coherent recovery itself. -/
theorem stageCollarConfiguration_map (b : AllStageBrokenConfigurations G φ P)
    (d : PolygonDomain 1) {K : StageCoherentCorrectionFamily S C}
    (L' : NativeOrdinaryCoherentCollar.CollarFamily K.family) (t : Ioo (0 : ℝ) (1 / L'.neck)) :
    (unaryConfigurationStrip (NativeRetainedUnaryGeometry.Stage.geometry G φ P b.stage) none
      (some b.stage) b.input b.output
      (NativeRetainedUnaryGeometry.Stage.markedStripData G φ P b.stage none (some b.stage))
      (stageCollarConfiguration b d L' t)).val.map = (L'.nativeStrip b t).map :=
  unaryConfigurationStrip_ofStrip_map (NativeRetainedUnaryGeometry.Stage.geometry G φ P b.stage)
    none (some b.stage) b.input b.output
    (NativeRetainedUnaryGeometry.Stage.markedStripData G φ P b.stage none (some b.stage)) d
    (NativeRetainedUnaryGeometry.Stage.label_closed G φ none)
    (NativeRetainedUnaryGeometry.Stage.label_closed G φ (some b.stage))
    ⟨L'.nativeStrip b t, L'.nonstationary b (reciprocalNeckHomeomorph L'.neck_pos t)⟩

/-- **The action on the retained stage geometry.** For every member `b` of the complete ordinary
carrier (every stage, `∅` included), every parameter sequence `t m → 0` of the collar `L'` of the
coherent family `K`, any structures `J` and marks `d`, `d'`: the native configurations
`stageCollarConfiguration b d' L' (t m)` of the collar points (the recoveries of `K` at neck
`1 / t m`) `FullConverge` to the published face building of `b`, and that building is the class of
the two-level strip chain `![b.output, b.middle, b.input]` whose levels are the orbit
representatives of the classes of `b.left` and `b.right`. -/
theorem fullConverges_retained_stage (b : AllStageBrokenConfigurations G φ P)
    (J : Option (Finset E) →
      SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (d d' : PolygonDomain 1) {K : StageCoherentCorrectionFamily S C}
    (L' : NativeOrdinaryCoherentCollar.CollarFamily K.family)
    (ts : ℕ → Ioo (0 : ℝ) (1 / L'.neck)) (hts : Tendsto (fun m ↦ (ts m).val) atTop (𝓝 0)) :
    FullConverges (NativeRetainedUnaryGeometry.Stage.geometry G φ P b.stage) J
        ![none, some b.stage]
        (unaryInputs (NativeRetainedUnaryGeometry.Stage.geometry G φ P b.stage) none (some b.stage)
          b.input) b.output (fun m ↦ stageCollarConfiguration b d' L' (ts m))
        (positiveFaceBuilding (NativeRetainedUnaryGeometry.Stage.geometry G φ P b.stage) J
          ![none, some b.stage]
          (unaryInputs (NativeRetainedUnaryGeometry.Stage.geometry G φ P b.stage) none
            (some b.stage) b.input) b.output
          (unaryComponentStable_of_markedStripData
            (NativeRetainedUnaryGeometry.Stage.markedStripData G φ P b.stage))
          (isolatedFace
            (NativeRetainedUnaryGeometry.Stage.markedStripData G φ P b.stage none (some b.stage)) d
            (NativeRetainedUnaryGeometry.Stage.label_closed G φ none)
            (NativeRetainedUnaryGeometry.Stage.label_closed G φ (some b.stage))
            b.middle (leftClass b) (rightClass b))) ∧
      positiveFaceBuilding (NativeRetainedUnaryGeometry.Stage.geometry G φ P b.stage) J
          ![none, some b.stage]
          (unaryInputs (NativeRetainedUnaryGeometry.Stage.geometry G φ P b.stage) none
            (some b.stage) b.input) b.output
          (unaryComponentStable_of_markedStripData
            (NativeRetainedUnaryGeometry.Stage.markedStripData G φ P b.stage))
          (isolatedFace
            (NativeRetainedUnaryGeometry.Stage.markedStripData G φ P b.stage none (some b.stage)) d
            (NativeRetainedUnaryGeometry.Stage.label_closed G φ none)
            (NativeRetainedUnaryGeometry.Stage.label_closed G φ (some b.stage))
            b.middle (leftClass b) (rightClass b)) =
        Quotient.mk _ (stripChainBuilding (NativeRetainedUnaryGeometry.Stage.geometry G φ P b.stage)
          J (unaryComponentStable_of_markedStripData
            (NativeRetainedUnaryGeometry.Stage.markedStripData G φ P b.stage))
          (a := none) (b := some b.stage) (N := 1) ![b.output, b.middle, b.input]
          (faceLevels
            (orbitRep _ (rigidPoint _ _ _ _ (rigidOfIsolated
              (NativeRetainedUnaryGeometry.Stage.markedStripData G φ P b.stage none (some b.stage)) d
              (NativeRetainedUnaryGeometry.Stage.label_closed G φ none)
              (NativeRetainedUnaryGeometry.Stage.label_closed G φ (some b.stage)) (leftClass b))))
            (orbitRep _ (rigidPoint _ _ _ _ (rigidOfIsolated
              (NativeRetainedUnaryGeometry.Stage.markedStripData G φ P b.stage none (some b.stage)) d
              (NativeRetainedUnaryGeometry.Stage.label_closed G φ none)
              (NativeRetainedUnaryGeometry.Stage.label_closed G φ (some b.stage))
              (rightClass b)))))) :=
  ⟨fullConverges_stage_collar (D := NativeRetainedUnaryGeometry.Stage.geometry G φ P b.stage)
      (l₀ := none) (l₁ := some b.stage) b rfl rfl rfl
      (NativeRetainedUnaryGeometry.Stage.markedStripData G φ P b.stage none (some b.stage))
      (unaryComponentStable_of_markedStripData
        (NativeRetainedUnaryGeometry.Stage.markedStripData G φ P b.stage)) d L' ts hts _
      (fun m ↦ stageCollarConfiguration_map b d' L' (ts m)),
    positiveFaceBuilding_unaryFace _ _ _ _ _ _⟩

/-- **The base stage.** The same for every member of the base-stage carrier, on the retained
geometry of the empty stage `P.data ∅`. -/
theorem fullConverges_retained_baseStage (b₀ : BaseBrokenConfigurations G φ P)
    (J : Option (Finset E) →
      SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (d d' : PolygonDomain 1) {K : StageCoherentCorrectionFamily S C}
    (L' : NativeOrdinaryCoherentCollar.CollarFamily K.family)
    (ts : ℕ → Ioo (0 : ℝ) (1 / L'.neck)) (hts : Tendsto (fun m ↦ (ts m).val) atTop (𝓝 0)) :
    FullConverges (NativeRetainedUnaryGeometry.Stage.geometry G φ P ∅) J ![none, some ∅]
      (unaryInputs (NativeRetainedUnaryGeometry.Stage.geometry G φ P ∅) none (some ∅)
        (AllStageBrokenConfigurations.input (Sum.inr b₀)))
      (AllStageBrokenConfigurations.output (Sum.inr b₀))
      (fun m ↦ stageCollarConfiguration (Sum.inr b₀) d' L' (ts m))
      (positiveFaceBuilding (NativeRetainedUnaryGeometry.Stage.geometry G φ P ∅) J ![none, some ∅]
        (unaryInputs (NativeRetainedUnaryGeometry.Stage.geometry G φ P ∅) none (some ∅)
          (AllStageBrokenConfigurations.input (Sum.inr b₀)))
        (AllStageBrokenConfigurations.output (Sum.inr b₀))
        (unaryComponentStable_of_markedStripData
          (NativeRetainedUnaryGeometry.Stage.markedStripData G φ P ∅))
        (isolatedFace (NativeRetainedUnaryGeometry.Stage.markedStripData G φ P ∅ none (some ∅)) d
          (NativeRetainedUnaryGeometry.Stage.label_closed G φ none)
          (NativeRetainedUnaryGeometry.Stage.label_closed G φ (some ∅))
          (AllStageBrokenConfigurations.middle (Sum.inr b₀))
          (leftClass (Sum.inr b₀)) (rightClass (Sum.inr b₀)))) :=
  (fullConverges_retained_stage (Sum.inr b₀) J d d' L' ts hts).1

end Retained

end JainFirst.Unconditional.BrokenCollarFullConvergence
