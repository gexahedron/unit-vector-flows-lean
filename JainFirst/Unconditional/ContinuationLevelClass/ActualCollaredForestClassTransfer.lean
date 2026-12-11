module

public import JainFirst.Unconditional.ContinuationLevelClass.CoefficientCollarClassTransport
public import JainFirst.Unconditional.ContinuationLevelClass.FrozenGraphClassTransport

/-!
# Exact conservation in the original outgoing collared labels

The original coefficient identity is the algebraic input. The actual
collar homotopy supplies its two signed full-end corrections, the retained
matching paths and clocks cancel those corrections, and the exact same
frozen nodes supply their outgoing-graph representatives. Injectivity of
the literal coefficient inclusion recovers the complete collared identity.

No source map, original extraction, endpoint path, or node is selected here.
The eventual theorem keeps the caller's original selector unchanged.
-/

@[expose] public noncomputable section

open CategoryTheory Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer _root_.JainFirst.Pairwise
open Pairwise.GraphTrace Pairwise.NativeCylindricalReindex Pairwise.NativeCylindricalGraph
open Pairwise.NativeCylindricalBroken.Characters Pairwise.CylindricalGraphBraneAttachment
open Pairwise.NativeContinuationBoundaryCollar Pairwise.NativeCylindricalSelectedComparison
open ContinuationMovingCoefficientLabels ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2600000

variable {V E : Type} [Fintype E] [DecidableEq E]
  (G : Graph V E) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  (a : Dart E → Vec3)
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  (W : NativeCylindricalTestWindow hR) (s : Finset E)

local notation "CI" => ChordInterval
local notation "Target" => CylindricalTarget edge
local notation "Form" => NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)
local notation "Support" => compactSupport edge (originalMovedLower G hRef upper hUpper a)
local notation "Low" => movingCoefficientLower G edge hRef upper hUpper a
local notation "High" => JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)
local notation "Track" prof:max => cobordismFixedBoundaryLower prof Support
local notation "Labels" => stripLabels Low High
local notation "OriginalLabels" => stripLabels (Track W.outgoingProfile) High

omit [Fact (R < 1 / 8)] in
private theorem forestTransferLowerSubset
    (clock : CI → ℝ) {lo : CI → Set Target}
    (hLower : ∀ c, lo c = Track
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c))) :
    ∀ c, lo c ⊆ Low := by
  intro c
  rw [hLower c]
  exact physicalProfile_subset_movingCoefficientLower G edge hRef upper hUpper a _

variable {D : ContinuationData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))} {lo : CI → Set (CylindricalTarget edge)}
  {input output : C(CI, CylindricalTarget edge)}
  (clock : CI → ℝ) (hClock : Continuous clock)
  (hLower : ∀ c, lo c = cobordismFixedBoundaryLower
    (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c))
    (compactSupport edge (originalMovedLower G hRef upper hUpper a)))
  (u : ℕ → ContinuationStrip D lo (fun _ ↦ JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)) input output)
  {δ : ℝ} {N : ℕ} {P : PhysicalAffinePacking u δ N}
  {Root : Type}
  (nodeData : Root → ContinuationData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))) (nodePoint : Root → ℝ × ℝ)
  (profiles : Root → ℝ → ℝ) (hProfiles : ∀ r, Continuous (profiles r))
  (nodeFilled : Root → CylindricalTarget edge)
  (T : OriginalRescaledMatchedBubbleTrees P
    (fun r ↦ ⟨nodeData r, nodePoint r, cobordismFixedBoundaryLower (profiles r)
      (compactSupport edge (originalMovedLower G hRef upper hUpper a)),
      JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s), nodeFilled r⟩))
  (n : ℕ) (levelData : Fin (n + 1) → ContinuationData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)))
  (levelLower : Fin (n + 1) → CI → Set (CylindricalTarget edge))
  (inputs outputs : Fin (n + 1) → C(CI, CylindricalTarget edge))
  (clocks : Fin (n + 1) → CI → ℝ)
  (hClocks : ∀ j, Continuous (clocks j))
  (levels : ∀ j, ContinuationStrip (levelData j) (levelLower j)
    (fun _ ↦ JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)) (inputs j) (outputs j))
  (hLevelLower : ∀ j c, levelLower j c = cobordismFixedBoundaryLower
    (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clocks j c))
    (compactSupport edge (originalMovedLower G hRef upper hUpper a)))
  (hMatch : ∀ j : Fin n, inputs j.castSucc = outputs j.succ)
  (hClockMatch : ∀ j : Fin n, clocks j.castSucc chordFinish = clocks j.succ chordStart)
  (hOutput : output = outputs 0)
  (hInput : input = inputs (Fin.last n))
  (hStart : clock chordStart = clocks 0 chordStart)
  (hFinish : clock chordFinish = clocks (Fin.last n) chordFinish)

include hMatch hClockMatch hOutput hInput hStart hFinish

/-- For the same original map, complete matched levels, and exact same
indexed frozen forest, coefficient conservation is equivalent to outgoing
collared conservation. Both full exterior families are cancelled using
their literal path and clock identities. -/
theorem actual_collared_forest_conservation_iff_coefficient (k : ℕ) :
    ((coefficientView
        (show ∀ c, lo c ⊆ Low from by
          intro c
          rw [hLower c]
          exact physicalProfile_subset_movingCoefficientLower G edge hRef upper hUpper a _)
        (u k)).polygonClass =
      (∑ j, (coefficientView
        (show ∀ c, levelLower j c ⊆ Low from by
          intro c
          rw [hLevelLower j c]
          exact physicalProfile_subset_movingCoefficientLower G edge hRef upper hUpper a _)
        (levels j)).polygonClass) +
      ∑ i, T.coefficientNodeClass
        (fun r ↦ physicalProfile_subset_movingCoefficientLower
          G edge hRef upper hUpper a (profiles r))
        (fun _ ↦ Set.Subset.refl High) i) ↔
    actualCollaredClass W hClock (u k) Support High hLower (fun _ ↦ rfl) =
      (∑ j, actualCollaredClass W (hClocks j) (levels j) Support High
        (hLevelLower j) (fun _ ↦ rfl)) +
      ∑ i, originalOutgoingGraphNodeClass G edge hRef upper hUpper a hR s
        W.outgoingProfile (contDiff_cylindricalTestProfile W.H (W.C + 1)).continuous
        nodeData nodePoint profiles hProfiles nodeFilled T i := by
  let inc := PolygonClass.map (X := TopCat.of Target) (Y := TopCat.of Target)
    OriginalLabels Labels (𝟙 (TopCat.of Target)) id
    (by
      intro label z hz
      change z ∈ Labels label
      exact physicalProfile_coefficientLabels_subset
        G edge hRef upper hUpper a hR s W.outgoingProfile label hz)
  let raw := (coefficientView
    (forestTransferLowerSubset G edge hRef upper hUpper a W clock hLower) (u k)).polygonClass
  let rawLevels := ∑ j, (coefficientView
    (forestTransferLowerSubset G edge hRef upper hUpper a W (clocks j) (hLevelLower j))
    (levels j)).polygonClass
  let rawNodes := ∑ i, T.coefficientNodeClass
    (fun r ↦ physicalProfile_subset_movingCoefficientLower
      G edge hRef upper hUpper a (profiles r)) (fun _ ↦ Set.Subset.refl High) i
  let collared := actualCollaredClass W hClock (u k) Support High hLower (fun _ ↦ rfl)
  let collaredLevels := ∑ j, actualCollaredClass W (hClocks j) (levels j) Support High
    (hLevelLower j) (fun _ ↦ rfl)
  let outgoingNodes := ∑ i, originalOutgoingGraphNodeClass G edge hRef upper hUpper a hR s
    W.outgoingProfile (contDiff_cylindricalTestProfile W.H (W.C + 1)).continuous
    nodeData nodePoint profiles hProfiles nodeFilled T i
  let endCorrection (e : CI) :=
    actualCoefficientCollarEndCorrection G edge hRef upper hUpper a W s hClock (u k) hLower e
  let levelEndCorrection (j : Fin (n + 1)) (e : CI) :=
    actualCoefficientCollarEndCorrection G edge hRef upper hUpper a W s
      (hClocks j) (levels j) (hLevelLower j) e
  have hRaw : raw = inc collared + endCorrection 1 - endCorrection 0 :=
    actual_coefficientClass_eq_collared_add_endCorrections
      G edge hRef upper hUpper a W s hClock (u k) hLower
  have hLevels : rawLevels = inc collaredLevels +
      levelEndCorrection (Fin.last n) 1 - levelEndCorrection 0 0 :=
    actual_coefficientClass_sum_eq_collared_of_matching_endClocks
      G edge hRef upper hUpper a W s n levelData levelLower inputs outputs clocks
        hClocks levels hLevelLower hMatch hClockMatch
  have hOutputCorrection : endCorrection 0 = levelEndCorrection 0 0 := by
    exact actualCoefficientCollarEndCorrection_eq_of_slice_readback
      G edge hRef upper hUpper a W s hClock (u k) hLower
      (hClocks 0) (levels 0) (hLevelLower 0) 0 0
      (fun t ↦ ((u k).atOutput t).trans
        ((DFunLike.congr_fun hOutput t).trans ((levels 0).atOutput t).symm)) hStart
  have hInputCorrection : endCorrection 1 = levelEndCorrection (Fin.last n) 1 := by
    exact actualCoefficientCollarEndCorrection_eq_of_slice_readback
      G edge hRef upper hUpper a W s hClock (u k) hLower
      (hClocks (Fin.last n)) (levels (Fin.last n)) (hLevelLower (Fin.last n)) 1 1
      (fun t ↦ ((u k).atInput t).trans
        ((DFunLike.congr_fun hInput t).trans ((levels (Fin.last n)).atInput t).symm)) hFinish
  have hNodes : inc outgoingNodes = rawNodes := by
    change inc (∑ i, originalOutgoingGraphNodeClass
      G edge hRef upper hUpper a hR s W.outgoingProfile
        (contDiff_cylindricalTestProfile W.H (W.C + 1)).continuous
        nodeData nodePoint profiles hProfiles nodeFilled T i) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      originalOutgoingGraphNodeClass_coefficient_readback G edge hRef upper hUpper a hR s
        W.outgoingProfile (contDiff_cylindricalTestProfile W.H (W.C + 1)).continuous
        nodeData nodePoint profiles hProfiles nodeFilled T i
  have hDefect : raw - (rawLevels + rawNodes) =
      inc (collared - (collaredLevels + outgoingNodes)) := by
    rw [hRaw, hLevels, ← hOutputCorrection, ← hInputCorrection, ← hNodes,
      map_sub, map_add]
    abel
  have hInjective : Function.Injective inc :=
    physicalProfile_coefficientClass_injective
      G edge hRef upper hUpper a hR s W.outgoingProfile
        (contDiff_cylindricalTestProfile W.H (W.C + 1)).continuous
  change raw = rawLevels + rawNodes ↔ collared = collaredLevels + outgoingNodes
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply hInjective
    rw [map_zero, ← hDefect, h, sub_self]
  · intro h
    apply sub_eq_zero.mp
    rw [hDefect, h, sub_self, map_zero]

/-- The original eventual coefficient identity yields the exact
outgoing collared conservation identity on the very same selector.
All complete matching families and original frozen nodes are retained;
the desired collared equality is not an input. -/
theorem eventually_actual_collared_forest_conservation_of_coefficient
    (selector : ℕ → ℕ)
    (hCoefficient : ∀ᶠ k in atTop,
      (coefficientView
        (show ∀ c, lo c ⊆ Low from by
          intro c
          rw [hLower c]
          exact physicalProfile_subset_movingCoefficientLower G edge hRef upper hUpper a _)
        (u (selector k))).polygonClass =
      (∑ j, (coefficientView
        (show ∀ c, levelLower j c ⊆ Low from by
          intro c
          rw [hLevelLower j c]
          exact physicalProfile_subset_movingCoefficientLower G edge hRef upper hUpper a _)
        (levels j)).polygonClass) +
      ∑ i, T.coefficientNodeClass
        (fun r ↦ physicalProfile_subset_movingCoefficientLower
          G edge hRef upper hUpper a (profiles r))
        (fun _ ↦ Set.Subset.refl High) i) :
    ∀ᶠ k in atTop,
      actualCollaredClass W hClock (u (selector k)) Support High hLower (fun _ ↦ rfl) =
        (∑ j, actualCollaredClass W (hClocks j) (levels j) Support High
          (hLevelLower j) (fun _ ↦ rfl)) +
        ∑ i, originalOutgoingGraphNodeClass G edge hRef upper hUpper a hR s
          W.outgoingProfile (contDiff_cylindricalTestProfile W.H (W.C + 1)).continuous
          nodeData nodePoint profiles hProfiles nodeFilled T i := by
  filter_upwards [hCoefficient] with k hk
  exact (actual_collared_forest_conservation_iff_coefficient
    G edge hRef upper hUpper a W s clock hClock hLower u
    nodeData nodePoint profiles hProfiles nodeFilled T
    n levelData levelLower inputs outputs clocks hClocks levels hLevelLower
    hMatch hClockMatch hOutput hInput hStart hFinish (selector k)).mp hk

end JainFirst.Unconditional.ContinuationLevelClass

#print axioms JainFirst.Unconditional.ContinuationLevelClass.actual_collared_forest_conservation_iff_coefficient
#print axioms JainFirst.Unconditional.ContinuationLevelClass.eventually_actual_collared_forest_conservation_of_coefficient
