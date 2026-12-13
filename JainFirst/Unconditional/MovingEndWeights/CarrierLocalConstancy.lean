module

public import JainFirst.Unconditional.CylindricalAutonomousContinuationWeights.Evaluation
public import JainFirst.Unconditional.ContinuationMovingCoefficientLabels.NativeView
public import JainFirst.Unconditional.RelativeHomotopyChartCover.NativeCarrier
public import JainFirst.Pairwise.NativeRelativeContinuationMovingTracks
public import JainFirst.Unconditional.CylindricalAlignedMembers.Construction
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonInterfaces
public import JainFirst.Pairwise.NativeRelativeContinuationMovingRelative
import JainFirst.Unconditional.ContinuationLevelClass.MovingCoefficientRetracts
import JainFirst.Unconditional.ContinuationLevelClass.CompactReferenceSquareHomotopy
import JainFirst.Unconditional.ContinuationLevelClass.FinitePhysicalSewing
import JainFirst.Floer.SignedSquareHomotopy
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Local constancy in the exact fixed-parameter moving native carrier

Only one actual reference square must have compact image. The local
comparison is a homotopy in the same two fixed coefficient labels,
relative to both complete chord paths. It does not assert a path in the
solution space. No ray, analytic chart, phase or index is needed here.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology unitInterval

namespace JainFirst.Unconditional.MovingEndWeights

open Floer Floer.V4 NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
open JainFirst.Pairwise.NativeCylindricalOriginalEnds
open JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeCylindricalGraph
open JainFirst.Pairwise.NativeCylindricalBroken.Characters
open JainFirst.Pairwise.CylindricalGraphBraneAttachment
open JainFirst.Pairwise.NativeRelativeContinuationMoving
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationMovingCoefficientLabels
open JainFirst.Unconditional.CylindricalAutonomousContinuationWeights
open JainFirst.Unconditional.CylindricalEndData
open JainFirst.Unconditional.CylindricalAlignedMembers
open JainFirst.Unconditional.ContinuationLevelClass
open JainFirst.Unconditional.RelativeHomotopyChartCover

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option maxHeartbeats 4500000

local notation "CI" => ChordInterval

local instance fixedCWeightDimension : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance fixedCWeightSphereAnalytic : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance fixedCWeightSphereSmooth : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le («I» := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {V E K : Type} [Fintype V] [Fintype E] [DecidableEq E] [Field K]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} (s : Finset E) (f : E → Kˣ)

local notation "Target" => CylindricalTarget edge
local notation "Low" => movingCoefficientLower G edge hRef upper hUpper a
local notation "High" => NativeInterface.V2.BraneData.support (upperBrane edge hR s)

local notation "iw" => installedContinuationWeight G φ edge hRef upper hUpper hR s a f

variable {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
  (W : NativeCylindricalTestWindow hR) (p b : HilbertParameters)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W

variable (forward : Bool)
  (Kplus : Family G φ edge hRef upper hUpper hR (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) forward)
  (Kminus : Family G φ edge hRef upper hUpper hR (NativeCylindricalAdmissible.bufferedWindow W) s a (retainedData hQ W p s b) (!forward))
  (bp bm : HilbertParameters) (c : HilbertParameters × HilbertParameters)

local notation "Param" => (ℝ × (HilbertParameters × HilbertParameters))
local notation "Fam" => (fun q : Param ↦
  translatedData Kplus.family Kminus.family bp bm (Prod.fst q) (Prod.snd q))
local notation "Lo" => (fun q : Param ↦ lowerTrack G edge hRef upper hUpper WB a forward (Prod.fst q))
local notation "Hi" => (fun (_ : Param) (_ : CI) ↦ High)
local notation "HView" t:max w:max =>
  relativeStripCoefficientView G edge hRef upper hUpper hR WB s a forward t w

variable {input output : C(ChordInterval,CylindricalTarget edge)}

local notation "N" => NativeCarrier Fam Lo Hi input output
local notation "nm" => nativeMap Fam Lo Hi input output
local notation "FixedC" => {q : N // nativeParameter Fam Lo Hi input output q = c}
local notation "PointAt" t:max u:max =>
  (Subtype.mk (nativePoint Fam Lo Hi input output (Prod.mk t c) u) (Eq.refl c) : FixedC)
local notation "Labels" => stripLabels Low High
local notation "Common" =>
  commonLabels G edge (movingCoefficientHeightImage hRef upper hUpper a) hR s
local notation "Weight" => installedClassWeight G φ edge hRef upper hUpper hR s a f

set_option Elab.async false in
/-- Read only the complete paths and labelled sides from the carrier's
stored existence proof. The square itself is the native map projection. -/
private theorem carrier_full_paths_and_coefficient_sides (q : N) :
    (∀ t, nm q (0,t) = output t) ∧ (∀ t, nm q (1,t) = input t) ∧
    (∀ t, nm q (t,0) ∈ Low) ∧ (∀ t, nm q (t,1) ∈ High) := by
  obtain ⟨u,hu⟩ := q.property
  let v := HView (q.val.1.1) u
  have hv : v.map = nm q :=
    (relativeStripCoefficientView_map G edge hRef upper hUpper hR WB s a forward q.val.1.1 u).trans hu
  refine ⟨?_,?_,?_,?_⟩
  · intro t
    rw [← hv]
    exact v.atOutput t
  · intro t
    rw [← hv]
    exact v.atInput t
  · intro t
    rw [← hv]
    exact v.atLower t
  · intro t
    rw [← hv]
    exact v.atUpper t

set_option Elab.async false in
/-- On the full original native fixed-c subtype the literal installed
class and its field-valued character are locally constant, with exact
readback on every actual native point. The same result restricts to any
marked positive-neck subtype by continuous subtype inclusion. -/
theorem fixedC_nativeCarrier_installedClass_and_weight_locallyConstant :
    ∃ cl : FixedC → PolygonClass (TopCat.of Target) Common,
      IsLocallyConstant cl ∧ IsLocallyConstant (fun q ↦ (Weight (cl q) : K)) ∧
      ∀ (T : ℝ) (u : ContinuationStrip (Fam (T,c)) (Lo (T,c)) (Hi (T,c)) input output),
        cl (PointAt T u) =
          installedMovingCoefficientClass G edge hRef upper hUpper hR s a (HView T u) ∧
        (Weight (cl (PointAt T u)) : K) = (iw (HView T u) : K) := by
  let sides (q : N) := carrier_full_paths_and_coefficient_sides (s := s)
    (hQ := hQ) (W := W) (p := p) (b := b) (forward := forward)
    (Kplus := Kplus) (Kminus := Kminus) (bp := bp) (bm := bm) q
  let retag := cast (congrArg (fun B : Bool → Set Target ↦ ↥(PolygonClass (TopCat.of Target) B))
    (commonLabels_eq_nativeSupports G edge hRef upper hUpper a hR s).symm)
  let cl (q : FixedC) := retag
    (signedSquareClass Labels false true (nm q.val) (sides q.val).2.2.1 (sides q.val).2.2.2)
  have hloc : IsLocallyConstant cl := by
    apply (IsLocallyConstant.iff_eventually_eq cl).2
    intro q
    have hMap : Continuous (fun z : FixedC ↦ nm z.val) :=
      (continuous_nativeMap Fam Lo Hi input output).comp continuous_subtype_val
    obtain ⟨ret⟩ := nonempty_movingCoefficientSquareNeighborhoodRetracts
      G φ edge hRef upper hUpper a hR s
      ⟨_,(sides q.val).2.2.1 chordStart⟩ ⟨_,(sides q.val).2.2.2 chordStart⟩
    have hc₀ : IsClosed Low := isClosed_movingCoefficientLower G edge hRef upper hUpper a
    have hc₁ : IsClosed High :=
      (upperBrane_isProperMap edge hR s).isClosedMap.isClosed_range
    obtain ⟨ε,hε,hclose⟩ := ret.exists_pos_fixed_end_homotopy_near_compact
      (K := range (nm q.val)) (isCompact_range (nm q.val).continuous) hc₀ hc₁
    have hNearby : ∀ᶠ z in 𝓝 q, dist (nm z.val) (nm q.val) < ε :=
      (hMap.tendsto q).eventually (Metric.ball_mem_nhds _ hε)
    filter_upwards [hNearby] with z hz
    have hp (x : CI × CI) : dist (nm q.val x) (nm z.val x) < ε := by
      rw [dist_comm]
      exact (ContinuousMap.dist_lt_iff hε).mp hz x
    obtain ⟨H,hLo,hHi,hFix⟩ := hclose (nm q.val) (nm z.val) Subset.rfl
      (sides q.val).2.2.1 (sides q.val).2.2.2 (sides z.val).2.2.1 (sides z.val).2.2.2 hp
    have he := signedSquareClass_eq_of_fixed_end_homotopy Labels false true
      (nm q.val) (nm z.val) (sides q.val).2.2.1 (sides q.val).2.2.2
      (sides z.val).2.2.1 (sides z.val).2.2.2 H output input hLo hHi
      (fun τ t ↦ (hFix 0 (fun j ↦ ((sides q.val).1 j).trans
        ((sides z.val).1 j).symm) τ t).trans ((sides q.val).1 t))
      (fun τ t ↦ (hFix 1 (fun j ↦ ((sides q.val).2.1 j).trans
        ((sides z.val).2.1 j).symm) τ t).trans ((sides q.val).2.1 t))
    exact congrArg retag he.symm
  refine ⟨cl,hloc,hloc.comp (fun a ↦ (Weight a : K)),?_⟩
  intro T u
  have hClass : cl (PointAt T u) =
      installedMovingCoefficientClass G edge hRef upper hUpper hR s a (HView T u) := by
    simp only [cl, retag, installedMovingCoefficientClass,
      continuation_polygonClass_eq_signedSquareClass, nativePoint_map, relativeStripCoefficientView_map]
  exact ⟨hClass,congrArg (fun a ↦ (Weight a : K)) hClass⟩

end JainFirst.Unconditional.MovingEndWeights

/-- info: 'JainFirst.Unconditional.MovingEndWeights.fixedC_nativeCarrier_installedClass_and_weight_locallyConstant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.MovingEndWeights.fixedC_nativeCarrier_installedClass_and_weight_locallyConstant
