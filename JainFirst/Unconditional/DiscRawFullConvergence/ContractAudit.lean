module

public import JainFirst.Unconditional.DiscRawFullConvergence.Paper

/-!
# Independent original-contract checks for raw disc convergence

This audit spells out the physical jet input and the equation input without
using the implementation's input record or equation alias. It then applies
both final theorems to the original complete state families, fixed node
assignment, physical scale sequence, original class and full labelled limit.

These are kernel-checked contract applications, not additional producers.
They do not construct coherent corrections, physical jets or class addition.
No native convergence, collar, native membership, energy or area premise is
introduced. Exhaustive origin and recursive-axiom checks belong to Audit.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscRawFullConvergence.ContractAudit

open Floer Floer.V4 Floer.UnaryStrip NativeInterface.V2 DiscNonlinear DiscFiniteEnergy
open OrdinaryStage SelectedWeight NativeDiscFacePreglue JainFirst.Analysis DiscNonlinear.TrineFace
open DiscFaceBuildings DiscGaugeClauses DiscWindowData Extraction PuncturedLevels
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section PhysicalInputs

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L}
  {J : O → SmoothAlmostComplexStructure I M} {μ : ∀ a, DiscClass (L a) → ℤ}
  {a b : O} {z : D.Generators a b}

/-- Independent spelling of closed-half-plane physical C-infinity input:
actual values and every target-chart spatial derivative, without gauges,
native configurations, subsequences or a building-convergence premise. -/
def OriginalPhysicalJets (maps : ℕ → ℂ → M) (limit : ℂ → M) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℂ) I ∞ limit boundaryHalfPlane ∧
  (∀ K : Set ℂ, IsCompact K → K ⊆ boundaryHalfPlane →
    ∀ᶠ n in atTop, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (maps n) K) ∧
  (∀ K : Set ℂ, IsCompact K → K ⊆ boundaryHalfPlane →
    TendstoUniformlyOn maps limit atTop K) ∧
  ∀ (y : M) (k : ℕ), TendstoLocallyUniformlyOn
    (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I y ∘ maps n) boundaryHalfPlane)
    (iteratedFDerivWithin ℝ k (extChartAt I y ∘ limit) boundaryHalfPlane) atTop
    (boundaryHalfPlane ∩ limit ⁻¹' (extChartAt I y).source)

omit [IsManifold I ∞ M] in
/-- Every field of the implementation record is exactly an original
physical-jet field; there is no extra convergence premise in the record. -/
theorem originalPhysicalJets_iff (maps : ℕ → ℂ → M) (limit : ℂ → M) :
    OriginalPhysicalJets (I := I) maps limit ↔ PhysicalDiscJets (I := I) maps limit := by
  constructor
  · rintro ⟨hs, he, hv, hj⟩
    exact ⟨hs, he, hv, hj⟩
  · intro h
    exact ⟨h.limit_smooth, h.eventual_smooth, h.values, h.chart_jets⟩

/-- Independent literal equation clause. The root translation is zero;
the disc window has width pi times the original physical scale. Both
components use the same gauge family as the convergence conclusion. -/
def OriginalEquationsAtPhysicalWindows
    (hI : DiscFaceInputs D J μ)
    (f : Floer.V2.StationaryBubbleAt D J μ a b z z)
    (d : PolygonDomain 1) {q : ℂ} (hq : q ∈ d.side (faceSideIndex f)) (v : FaceRep f)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b z) z) (ε : ℕ → ℝ) : Prop :=
  ∀ w, EquationConverges
    (fun n ↦ NativeInterface.oneForm (D.polygonData 1 ![a, b] (u n).val.1))
    (fun n p ↦ ((D.polygonData 1 ![a, b] (u n).val.1).complexStructure p).toEndomorphism)
    (((faceParametrized hI f d hq v).val.component w).oneForm D J)
    (fun p ↦ ((faceParametrized hI f d hq v).val.component w).structure D J (p : OnePoint ℂ))
    (discBuildingGauges u d (fun _ ↦ 0) (fun _ ↦ 0 + (stripCoordC d q).re)
      (DiscFaceBuildings.sideTime (faceUpper f)) (fun n ↦ Real.pi * ε n) w)
    (smoothBuildingLocus D J (faceParametrized hI f d hq v) w)

/-- Kernel equality checks the full equation alias and the literal
pi-epsilon window, independently of pretty-printed expression size. -/
theorem originalEquationsAtPhysicalWindows_iff
    (hI : DiscFaceInputs D J μ)
    (f : Floer.V2.StationaryBubbleAt D J μ a b z z)
    (d : PolygonDomain 1) {q : ℂ} (hq : q ∈ d.side (faceSideIndex f)) (v : FaceRep f)
    (u : ℕ → D.Configurations ![a, b] (unaryInputs D a b z) z) (ε : ℕ → ℝ) :
    OriginalEquationsAtPhysicalWindows hI f d hq v u ε ↔
      OriginalFaceEquationClauses hI f d hq v u ε :=
  Iff.rfl

end PhysicalInputs

section OrdinaryOriginalContract

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ) (hw : StageWeight G φ P δ)
  (s : Finset E) (scale : ℝ) (node : RetainedOrdinaryDiscCarrier P s → ℝ)
  (C : OrdinaryStateFamily W s scale node)
  (face : RetainedOrdinaryDiscCarrier P s)
  (ε : ℕ → ℝ) (positive : ∀ n, 0 < ε n) (inRange : ∀ n, ε n ≤ scale)
  (regional : ∀ n, C face (ε n) (positive n) (inRange n) ∈
    (W.ordinaryMeasured s face (node face) (ε n) (positive n)).region)
  (smooth : ∀ n, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Dart E)) ∞
    (stripMap ((W.ordinaryMeasured s face (node face) (ε n) (positive n)).map
      (C face (ε n) (positive n) (inRange n)))) Floer.closedStrip)
  (equation : ∀ n, ∀ p ∈ Floer.openStrip,
    stripResidual (P.data s) ((W.ordinaryMeasured s face (node face) (ε n) (positive n)).map
      (C face (ε n) (positive n) (inRange n))) p = 0)


variable (classAddition : ∀ n, ((ordinaryRawStripSequence W hw s scale node C face ε positive inRange regional smooth equation) n).polygonClass =
  (chordStationaryStrip (P.data s) face.1).polygonClass +
    PolygonClass.disc (X := TopCat.of (Dart E → UnitSphere))
      (stripLabels G.vertexConstraint (edgeStage s)) face.2.1
        (ordinaryFaceDiscClass G φ P face.2.2))
  (d : PolygonDomain 1)


/-- Independent full original-family contract: every stage (with no
nonempty-stage restriction), both physical sides, every supplied face,
the same correction family and node, and every original positive scale
sequence in the existing common range. -/
theorem ordinaryOriginalContract
    (tendsToZero : Tendsto ε atTop (𝓝 0))
    (rootJets : StripJetConvergesOff (I := sphereProductModel (Dart E))
      {originalNode face.2.1 (node face)}
      (fun n ζ ↦ stripMap ((W.ordinaryMeasured s face (node face) (ε n) (positive n)).map
        (C face (ε n) (positive n) (inRange n))) (Complex.equivRealProdCLM ζ))
      (chordStationaryStrip (P.data s) face.1).complexMap)
    (discJets : OriginalPhysicalJets (I := sphereProductModel (Dart E))
      (fun n ζ ↦ stripMap ((W.ordinaryMeasured s face (node face) (ε n) (positive n)).map
        (C face (ε n) (positive n) (inRange n)))
          (NativeDiscFacePreglue.rescaledPoint face.2.1 (node face) (ε n) ζ))
      (fun ζ ↦ (fibreRepresentative face.2.2).map.val
        (((fibreRepresentative face.2.2).mark 0 : ℂ) * ((ζ - Complex.I) / (ζ + Complex.I)))))
    (equationLimits : OriginalEquationsAtPhysicalWindows (stage_inputs G φ P s)
      (ordinaryStationaryFace G φ P face.2.2) d (ordinaryStationaryFace_node_mem G φ P face.2.2 d (node face)) (faceRepOut (ordinaryStationaryFace G φ P face.2.2)) (ordinaryRawConfigurations W hw s scale node C face ε positive inRange regional smooth equation classAddition d) ε) :
    FullConverges (NativeRetainedUnaryGeometry.Stage.geometry G φ P s)
      (NativeRetainedUnaryGeometry.Stage.boundaryStructure (E := E))
      ![none, some s]
      (unaryInputs (NativeRetainedUnaryGeometry.Stage.geometry G φ P s) none (some s) face.1)
      face.1 (ordinaryRawConfigurations W hw s scale node C face ε positive inRange regional smooth equation classAddition d) (faceBuildingAt (stage_inputs G φ P s) (ordinaryStationaryFace G φ P face.2.2)) :=
  ordinaryRawSequence_fullConverges W hw s scale node C face ε positive inRange
    regional smooth equation classAddition d tendsToZero rootJets
    ((originalPhysicalJets_iff _ _).1 discJets)
    ((originalEquationsAtPhysicalWindows_iff _ _ _ _ _ _ _).1 equationLimits)

end OrdinaryOriginalContract

section TrineOriginalContract

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (W : RetainedJointOriginalDiscW P δ)
  (scale : ℝ) (node : RetainedOriginalTrineDiscCarrier F aL → ℝ)
  (C : TrineStateFamily W scale node)
  (face : RetainedOriginalTrineDiscCarrier F aL)
  (ε : ℕ → ℝ) (positive : ∀ n, 0 < ε n) (inRange : ∀ n, ε n ≤ scale)
  (regional : ∀ n, C face (ε n) (positive n) (inRange n) ∈
    (W.trineMeasured face.1 face.2.1 face.2.2 (node face) (ε n) (positive n)).region)
  (zero : ∀ n, (W.trineMeasured face.1 face.2.1 face.2.2 (node face) (ε n) (positive n)).equation
    (C face (ε n) (positive n) (inRange n)) = 0)


variable (classAddition : ∀ n, ((trineRawStripSequence W scale node C face ε positive inRange regional zero) n).polygonClass =
  (chordStationaryStrip (F.data aL) face.1).polygonClass +
    (trineNativeBoundaryClosedClass face.2.1 face.2.2.1.val).val)
  (d : PolygonDomain 1)


/-- Independent local-S original-family contract, including both original
sides, the same marked disc, full integral class, fixed node and physical
scale. The retained P supplies its local scale conditions internally. -/
theorem trineOriginalContract
    (tendsToZero : Tendsto ε atTop (𝓝 0))
    (rootJets : StripJetConvergesOff (I := triangleModel) {originalNode face.2.1 (node face)}
      (fun n ζ ↦ stripMap ((W.trineMeasured face.1 face.2.1 face.2.2
        (node face) (ε n) (positive n)).map
        (C face (ε n) (positive n) (inRange n))) (Complex.equivRealProdCLM ζ))
      (chordStationaryStrip (F.data aL) face.1).complexMap)
    (discJets : OriginalPhysicalJets (I := triangleModel)
      (fun n ζ ↦ stripMap ((W.trineMeasured face.1 face.2.1 face.2.2
        (node face) (ε n) (positive n)).map
        (C face (ε n) (positive n) (inRange n)))
          (NativeDiscFacePreglue.rescaledPoint face.2.1 (node face) (ε n) ζ))
      (fun ζ ↦ (fibreRepresentative face.2.2).map.val
        (((fibreRepresentative face.2.2).mark 0 : ℂ) * ((ζ - Complex.I) / (ζ + Complex.I)))))
    (equationLimits : OriginalEquationsAtPhysicalWindows (trine_inputs F aL)
      (trineStationaryFace face.2.2) d (trineStationaryFace_node_mem face.2.2 d (node face)) (faceRepOut (trineStationaryFace face.2.2)) (trineRawConfigurations W scale node C face ε positive inRange regional zero classAddition d) ε) :
    FullConverges (NativeRetainedUnaryGeometry.Trine.geometry F aL)
      NativeRetainedUnaryGeometry.Trine.boundaryStructure ![false, true]
      (unaryInputs (NativeRetainedUnaryGeometry.Trine.geometry F aL) false true face.1)
      face.1 (trineRawConfigurations W scale node C face ε positive inRange regional zero classAddition d) (faceBuildingAt (trine_inputs F aL) (trineStationaryFace face.2.2)) :=
  trineRawSequence_fullConverges W scale node C face ε positive inRange
    regional zero classAddition d tendsToZero rootJets
    ((originalPhysicalJets_iff _ _).1 discJets)
    ((originalEquationsAtPhysicalWindows_iff _ _ _ _ _ _ _).1 equationLimits)

end TrineOriginalContract

end JainFirst.Unconditional.DiscRawFullConvergence.ContractAudit
