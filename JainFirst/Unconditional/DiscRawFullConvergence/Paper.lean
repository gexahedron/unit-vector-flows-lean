module

public import JainFirst.Unconditional.DiscRawFullConvergence.Faces

/-!
# Raw full-building convergence for the original ordinary and local-S families

The state functions below are the supplied families in the original W.
Every member uses the original face, node and physical ε; no collar
parameter, quotient embedding or replacement correction is introduced.

The physical jets and original class-addition identities remain the
explicit unfinished producer inputs. The original same-gauge equation
clauses are retained. Native membership, energy positivity, exact total
energy, full labelled class, all map/smooth/gauge clauses and the assigned
full-building limit are derived.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscRawFullConvergence

open Floer Floer.V4 Floer.UnaryStrip NativeInterface.V2 DiscNonlinear DiscFiniteEnergy
open OrdinaryStage SelectedWeight NativeDiscFacePreglue JainFirst.Analysis DiscNonlinear.TrineFace
open DiscFaceBuildings Extraction PuncturedLevels
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section EquationClause

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L}
  {J : O → SmoothAlmostComplexStructure I M} {μ : ∀ a, DiscClass (L a) → ℤ}
  {a b : O} {z : D.Generators a b}

/-- The two original equation outputs, at the same fixed root and
π ε disc-window gauges. This is only the equation clause, not a native
map or full-convergence premise. -/
def OriginalFaceEquationClauses (hI : DiscFaceInputs D J μ)
    (f : Floer.V2.StationaryBubbleAt D J μ a b z z)
    (d : PolygonDomain 1) {q : ℂ} (hq : q ∈ d.side (faceSideIndex f)) (v : FaceRep f)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b z) z) (ε : ℕ → ℝ) : Prop :=
  ∀ w, EquationConverges
    (fun n ↦ NativeInterface.oneForm (D.polygonData 1 ![a, b] (u n).val.1))
    (fun n p ↦ ((D.polygonData 1 ![a, b] (u n).val.1).complexStructure p).toEndomorphism)
    (((faceParametrized hI f d hq v).val.component w).oneForm D J)
    (fun p ↦ ((faceParametrized hI f d hq v).val.component w).structure D J (p : OnePoint ℂ))
    (physicalFaceGauges f u d q (fun _ ↦ 0) ε w)
    (smoothBuildingLocus D J (faceParametrized hI f d hq v) w)

end EquationClause

section Ordinary

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ) (hw : StageWeight G φ P δ)
  (s : Finset E) (scale : ℝ) (node : RetainedOrdinaryDiscCarrier P s → ℝ)
  (state : OrdinaryStateFamily W s scale node)
  (c : RetainedOrdinaryDiscCarrier P s)
  (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hsmall : ∀ n, ε n ≤ scale)
  (hregion : ∀ n, state c (ε n) (hε n) (hsmall n) ∈
    (W.ordinaryMeasured s c (node c) (ε n) (hε n)).region)
  (hsmooth : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Dart E)) ∞
    (stripMap ((W.ordinaryMeasured s c (node c) (ε n) (hε n)).map
      (state c (ε n) (hε n) (hsmall n)))) Floer.closedStrip)
  (hEquation : ∀ n, ∀ p ∈ Floer.openStrip,
    stripResidual (P.data s) ((W.ordinaryMeasured s c (node c) (ε n) (hε n)).map
      (state c (ε n) (hε n) (hsmall n))) p = 0)

/-- The literal raw recoveries of the supplied ordinary state function. -/
def ordinaryRawStripSequence : ℕ → Strip (P.data s) c.1 c.1 :=
  fun n ↦ ordinaryRecoveredStrip W hw s c (node c) (ε n) (hε n)
    (state c (ε n) (hε n) (hsmall n)) (hregion n) (hsmooth n) (hEquation n)

/-- The original W map and correction state are unchanged. -/
theorem ordinaryRawStripSequence_map (n : ℕ) :
    ((ordinaryRawStripSequence W hw s scale node state c ε hε hsmall
        hregion hsmooth hEquation) n).map = (W.ordinaryMeasured s c (node c) (ε n) (hε n)).map
      (state c (ε n) (hε n) (hsmall n)) := rfl

variable (hclass : ∀ n, ((ordinaryRawStripSequence W hw s scale node state c ε hε hsmall
        hregion hsmooth hEquation) n).polygonClass =
  (chordStationaryStrip (P.data s) c.1).polygonClass +
    PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
      (stripLabels G.vertexConstraint (edgeStage s)) c.2.1
        (ordinaryFaceDiscClass G φ P c.2.2))
  (d : PolygonDomain 1)

/-- Native configurations of these same raw recoveries at the original
marked domain. Positivity follows from the original class-addition output. -/
def ordinaryRawConfigurations :
    ℕ → (NativeRetainedUnaryGeometry.Stage.geometry G φ P s).Configurations ![none, some s]
      (unaryInputs (NativeRetainedUnaryGeometry.Stage.geometry G φ P s) none (some s) c.1) c.1 :=
  recoveredSequence (D := NativeRetainedUnaryGeometry.Stage.geometry G φ P s)
    (a := none) (b := some s) (z := c.1) (stage_inputs G φ P s) d
    (ordinaryRawStripSequence W hw s scale node state c ε hε hsmall
        hregion hsmooth hEquation)
    (fun n ↦ ordinaryFace_energy_pos_of_class G φ P c.2.2
      ((ordinaryRawStripSequence W hw s scale node state c ε hε hsmall
        hregion hsmooth hEquation) n) (hclass n))

/-- Every original ordinary-stage raw recovery sequence, including the
empty stage and both boundary sides, converges to its SAME assigned full
stationary-bubble building. The sequence uses the original physical ε and
stays inside the supplied common correction/class-addition range. -/
theorem ordinaryRawSequence_fullConverges
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hroot : StripJetConvergesOff (I := sphereProductModel (Dart E))
      {originalNode c.2.1 (node c)}
      (fun n ζ ↦ stripMap ((W.ordinaryMeasured s c (node c) (ε n) (hε n)).map
        (state c (ε n) (hε n) (hsmall n))) (Complex.equivRealProdCLM ζ))
      (chordStationaryStrip (P.data s) c.1).complexMap)
    (hdisc : PhysicalDiscJets (I := sphereProductModel (Dart E))
      (fun n ζ ↦ stripMap ((W.ordinaryMeasured s c (node c) (ε n) (hε n)).map
        (state c (ε n) (hε n) (hsmall n)))
          (NativeDiscFacePreglue.rescaledPoint c.2.1 (node c) (ε n) ζ))
      (fun ζ ↦ (fibreRepresentative c.2.2).map.val
        (((fibreRepresentative c.2.2).mark 0 : ℂ) * ((ζ - Complex.I) / (ζ + Complex.I)))))
    (hequation : OriginalFaceEquationClauses (stage_inputs G φ P s)
      (ordinaryStationaryFace G φ P c.2.2) d
      (ordinaryStationaryFace_node_mem G φ P c.2.2 d (node c))
      (faceRepOut (ordinaryStationaryFace G φ P c.2.2))
      (ordinaryRawConfigurations W hw s scale node state c ε hε hsmall
        hregion hsmooth hEquation hclass d) ε) :
    FullConverges (NativeRetainedUnaryGeometry.Stage.geometry G φ P s)
      (NativeRetainedUnaryGeometry.Stage.boundaryStructure (E := E))
      ![none, some s]
      (unaryInputs (NativeRetainedUnaryGeometry.Stage.geometry G φ P s) none (some s) c.1)
      c.1 (ordinaryRawConfigurations W hw s scale node state c ε hε hsmall
        hregion hsmooth hEquation hclass d)
      (faceBuildingAt (stage_inputs G φ P s) (ordinaryStationaryFace G φ P c.2.2)) := by
  refine recoveredSequence_fullConverges_of_physicalJets
    (D := NativeRetainedUnaryGeometry.Stage.geometry G φ P s)
    (a := none) (b := some s) (z := c.1) (stage_inputs G φ P s)
    (ordinaryStationaryFace G φ P c.2.2) d
    (ordinaryStationaryFace_node_mem G φ P c.2.2 d (node c))
    (faceRepOut (ordinaryStationaryFace G φ P c.2.2))
      (ordinaryRawStripSequence W hw s scale node state c ε hε hsmall
        hregion hsmooth hEquation)
    (fun n ↦ ordinaryFace_energy_pos_of_class G φ P c.2.2
      ((ordinaryRawStripSequence W hw s scale node state c ε hε hsmall
        hregion hsmooth hEquation) n) (hclass n))
    ε hε hε0 ?_ ?_ hequation ?_ ?_
  · rw [stripCoordC_originalNodeFlag]
    refine stripJetConvergesOff_of_eqOn hroot ?_ ?_
    · intro n ζ hζ
      change stripMap ((ordinaryRawStripSequence W hw s scale node state c ε hε hsmall
        hregion hsmooth hEquation) n).map (Complex.equivRealProdCLM ζ) = _
      rw [ordinaryRawStripSequence_map]
    · intro ζ hζ
      rfl
  · have hfn : (fun n ζ ↦ ((ordinaryRawStripSequence W hw s scale node state c ε hε hsmall
        hregion hsmooth hEquation) n).complexMap
        (stripCoordC d (originalNodeFlag d c.2.1 (node c)) -
          ((2 * DiscFaceBuildings.sideTime (faceUpper (ordinaryStationaryFace G φ P c.2.2)) - 1 : ℝ) : ℂ) *
          (ε n : ℂ) * ζ)) =
        (fun n ζ ↦ stripMap ((W.ordinaryMeasured s c (node c) (ε n) (hε n)).map
          (state c (ε n) (hε n) (hsmall n)))
            (NativeDiscFacePreglue.rescaledPoint c.2.1 (node c) (ε n) ζ)) := by
      funext n ζ
      rw [stripCoordC_originalNodeFlag, ordinaryStationaryFace_upper]
      change stripMap ((ordinaryRawStripSequence W hw s scale node state c ε hε hsmall
        hregion hsmooth hEquation) n).map (Complex.equivRealProdCLM _) = _
      rw [originalRescaling_eq, ordinaryRawStripSequence_map]
    have hlimit := funext (ordinaryStationaryFace_markedReadout G φ P c.2.2)
    rw [hfn, hlimit]
    exact hdisc
  · exact Eventually.of_forall fun n ↦
      (ordinaryFace_energy_of_class G φ P c.2.2 ((ordinaryRawStripSequence W hw s scale node state c ε hε hsmall
        hregion hsmooth hEquation) n) (hclass n)).trans
        (ordinaryStationaryFace_area G φ P c.2.2 (faceRepOut (ordinaryStationaryFace G φ P c.2.2))).symm
  · exact Eventually.of_forall fun n ↦
      ordinaryStationaryFace_class G φ P c.2.2 ((ordinaryRawStripSequence W hw s scale node state c ε hε hsmall
        hregion hsmooth hEquation) n) (hclass n)

end Ordinary

section Trine

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ)
  (scale : ℝ) (node : RetainedOriginalTrineDiscCarrier F aL → ℝ)
  (state : TrineStateFamily W scale node)
  (c : RetainedOriginalTrineDiscCarrier F aL)
  (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hsmall : ∀ n, ε n ≤ scale)
  (hregion : ∀ n, state c (ε n) (hε n) (hsmall n) ∈
    (W.trineMeasured c.1 c.2.1 c.2.2 (node c) (ε n) (hε n)).region)
  (hzero : ∀ n, (W.trineMeasured c.1 c.2.1 c.2.2 (node c) (ε n) (hε n)).equation
    (state c (ε n) (hε n) (hsmall n)) = 0)

/-- The literal local-S recoveries of the same original state function. -/
def trineRawStripSequence : ℕ → Strip (F.data aL) c.1 c.1 :=
  fun n ↦ trineRecoveredStrip W P.local_pos P.local_lt_pi c (node c) (ε n) (hε n)
    (state c (ε n) (hε n) (hsmall n)) (hregion n) (hzero n)

/-- The original local-S map and correction state are unchanged. -/
theorem trineRawStripSequence_map (n : ℕ) :
    ((trineRawStripSequence W scale node state c ε hε hsmall
        hregion hzero) n).map = (W.trineMeasured c.1 c.2.1 c.2.2 (node c) (ε n) (hε n)).map
      (state c (ε n) (hε n) (hsmall n)) := rfl

variable (hclass : ∀ n, ((trineRawStripSequence W scale node state c ε hε hsmall
        hregion hzero) n).polygonClass =
  (chordStationaryStrip (F.data aL) c.1).polygonClass +
    (trineNativeBoundaryClosedClass c.2.1 c.2.2.1.val).val)
  (d : PolygonDomain 1)

/-- The same local raw strip as a native configuration; no native
membership is assumed and no new geometric datum is chosen. -/
def trineRawConfigurations :
    ℕ → (NativeRetainedUnaryGeometry.Trine.geometry F aL).Configurations ![false, true]
      (unaryInputs (NativeRetainedUnaryGeometry.Trine.geometry F aL) false true c.1) c.1 :=
  recoveredSequence (D := NativeRetainedUnaryGeometry.Trine.geometry F aL)
    (a := false) (b := true) (z := c.1) (trine_inputs F aL) d
    (trineRawStripSequence W scale node state c ε hε hsmall
        hregion hzero)
    (fun n ↦ trineFace_energy_pos_of_class P.local_pos P.local_lt_pi c.2.2
      ((trineRawStripSequence W scale node state c ε hε hsmall
        hregion hzero) n) (hclass n))

/-- Every local-S raw sequence on either original side converges to the
assigned full building of its SAME face, at the original physical scale
and original common correction/class-addition range. -/
theorem trineRawSequence_fullConverges
    (hε0 : Tendsto ε atTop (𝓝 0))
    (hroot : StripJetConvergesOff (I := triangleModel) {originalNode c.2.1 (node c)}
      (fun n ζ ↦ stripMap ((W.trineMeasured c.1 c.2.1 c.2.2 (node c) (ε n) (hε n)).map
        (state c (ε n) (hε n) (hsmall n))) (Complex.equivRealProdCLM ζ))
      (chordStationaryStrip (F.data aL) c.1).complexMap)
    (hdisc : PhysicalDiscJets (I := triangleModel)
      (fun n ζ ↦ stripMap ((W.trineMeasured c.1 c.2.1 c.2.2 (node c) (ε n) (hε n)).map
        (state c (ε n) (hε n) (hsmall n)))
          (NativeDiscFacePreglue.rescaledPoint c.2.1 (node c) (ε n) ζ))
      (fun ζ ↦ (fibreRepresentative c.2.2).map.val
        (((fibreRepresentative c.2.2).mark 0 : ℂ) * ((ζ - Complex.I) / (ζ + Complex.I)))))
    (hequation : OriginalFaceEquationClauses (trine_inputs F aL)
      (trineStationaryFace c.2.2) d (trineStationaryFace_node_mem c.2.2 d (node c))
      (faceRepOut (trineStationaryFace c.2.2))
      (trineRawConfigurations W scale node state c ε hε hsmall
        hregion hzero hclass d) ε) :
    FullConverges (NativeRetainedUnaryGeometry.Trine.geometry F aL)
      NativeRetainedUnaryGeometry.Trine.boundaryStructure ![false, true]
      (unaryInputs (NativeRetainedUnaryGeometry.Trine.geometry F aL) false true c.1) c.1
      (trineRawConfigurations W scale node state c ε hε hsmall
        hregion hzero hclass d)
      (faceBuildingAt (trine_inputs F aL) (trineStationaryFace c.2.2)) := by
  refine recoveredSequence_fullConverges_of_physicalJets
    (D := NativeRetainedUnaryGeometry.Trine.geometry F aL)
    (a := false) (b := true) (z := c.1) (trine_inputs F aL)
    (trineStationaryFace c.2.2) d (trineStationaryFace_node_mem c.2.2 d (node c))
    (faceRepOut (trineStationaryFace c.2.2))
      (trineRawStripSequence W scale node state c ε hε hsmall
        hregion hzero)
    (fun n ↦ trineFace_energy_pos_of_class P.local_pos P.local_lt_pi c.2.2
      ((trineRawStripSequence W scale node state c ε hε hsmall
        hregion hzero) n) (hclass n))
    ε hε hε0 ?_ ?_ hequation ?_ ?_
  · rw [stripCoordC_originalNodeFlag]
    refine stripJetConvergesOff_of_eqOn hroot ?_ ?_
    · intro n ζ hζ
      change stripMap ((trineRawStripSequence W scale node state c ε hε hsmall
        hregion hzero) n).map (Complex.equivRealProdCLM ζ) = _
      rw [trineRawStripSequence_map]
    · intro ζ hζ
      rfl
  · have hfn : (fun n ζ ↦ ((trineRawStripSequence W scale node state c ε hε hsmall
        hregion hzero) n).complexMap
        (stripCoordC d (originalNodeFlag d c.2.1 (node c)) -
          ((2 * DiscFaceBuildings.sideTime (faceUpper (trineStationaryFace c.2.2)) - 1 : ℝ) : ℂ) *
          (ε n : ℂ) * ζ)) =
        (fun n ζ ↦ stripMap ((W.trineMeasured c.1 c.2.1 c.2.2 (node c) (ε n) (hε n)).map
          (state c (ε n) (hε n) (hsmall n)))
            (NativeDiscFacePreglue.rescaledPoint c.2.1 (node c) (ε n) ζ)) := by
      funext n ζ
      rw [stripCoordC_originalNodeFlag, trineStationaryFace_upper]
      change stripMap ((trineRawStripSequence W scale node state c ε hε hsmall
        hregion hzero) n).map (Complex.equivRealProdCLM _) = _
      rw [originalRescaling_eq, trineRawStripSequence_map]
    have hlimit := funext (trineStationaryFace_markedReadout c.2.2)
    rw [hfn, hlimit]
    exact hdisc
  · exact Eventually.of_forall fun n ↦
      (trineFace_energy_of_class P.local_pos P.local_lt_pi c.2.2 ((trineRawStripSequence W scale node state c ε hε hsmall
        hregion hzero) n) (hclass n)).trans
        (trineStationaryFace_area c.2.2 (faceRepOut (trineStationaryFace c.2.2))).symm
  · exact Eventually.of_forall fun n ↦
      trineStationaryFace_class c.2.2 ((trineRawStripSequence W scale node state c ε hε hsmall
        hregion hzero) n) (hclass n)

end Trine

end JainFirst.Unconditional.DiscRawFullConvergence
