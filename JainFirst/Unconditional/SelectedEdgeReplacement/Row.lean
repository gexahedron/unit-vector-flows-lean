module
public import JainFirst.Unconditional.CompactEndInverse.Marked
public import JainFirst.Unconditional.SelectedEdgeReplacement.Basis
public import JainFirst.Unconditional.CompactBasedHomotopies.Matrix

/-! The three compact comparisons act on their original finite chord spaces. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.SelectedEdgeReplacement

open JainFirst.Unconditional.CompactEndInverse
open JainFirst.Unconditional.CompactCompositionInverse
  JainFirst.Unconditional.CompactEndResidual

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  (exists_continuationBoundedLength_firstJetBound)
open JainFirst.Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative)

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance basedRowsFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters


open JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.CompactCompositionError
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients

variable {E : Type} [Fintype E]
local notation "D" => Dart E
local notation "Param" => ℝ × HilbertParameters
local notation "Times" => Set.prod (Icc (-6 : ℝ) 6) (Icc (0 : ℝ) 1)

local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Base" => CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)
local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3))
local notation "Jet" => ((ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3)) × (Point →L[ℝ] (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
    (D → Vec3))))

open JainFirst.Unconditional.ContinuationBreakingPreglue
local notation "J" => cobordismFixedBoundary_sphereProductInclusion (Dart E)
local notation "S₀" => Floer.closedStrip
local notation "Target" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)


open JainFirst.Unconditional.CompactCompositionFrames
open JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft.BreakingNeck
open JainFirst.Unconditional.ContinuationEndJets

variable {R : RoundTrip E} {δ : ℝ}

local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "hND" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Triple" => (Fibre × Fibre × Fibre)
local notation "Symbol" => Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞ ν



open JainFirst.Unconditional.FixedContinuationChain.Compact
open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
  JainFirst.Unconditional.ContinuationActualIndex
  JainFirst.Unconditional.RelativeParameterRegularity
  JainFirst.Unconditional.RelativeHomotopyChartCover
  JainFirst.NativeInterface
  JainFirst.Pairwise.NativeRelativeContinuationSection

local notation "Low" => R.transverse.low
local notation "High" => R.transverse.high
local notation "labels" => stripLabels R.transverse.low.support R.transverse.high.support



open CompactBasedHomotopies MovingTotalHomotopy CategoryTheory

local notation "SqClass" => ↥(PolygonClass (TopCat.of Target) (stripLabels R.lower R.upper))
local notation "orbits" => (fun i o : R.Outer ↦ SplitProduct.IsolatedStrip i o)
local notation "siblings" => (fun i o : R.Middle ↦ SplitProduct.IsolatedStrip i o)
local notation "minus" => Minus R
local notation "back" => R.RigidLeft Jet δ
local notation "forth" => R.RigidRight Jet δ
local notation "atOrbit" f:max => (fun j ↦ f (CompactChainMaps.rep j).val.polygonClass)
local notation "atRigid" f:max => (fun u ↦ f u.val.polygonClass)
local notation "atMinus" f:max => (fun z ↦ f z.2.val.polygonClass)

variable {k : Type} [Field k] [CharP k 2]

local notation "start" f:max => ExactCount orbits (atOrbit f)
local notation "stop" f:max => ExactCount siblings (atOrbit f)

variable (R) in
def Drop (f : SqClass → k) : Prop :=
  (stop f) → (start f)

theorem row_drop (f : SqClass → k)
    (hB : CompactChainMaps.ChainCount Low High R.lower R.upper R.forward R.bf δ f)
    (hF : CompactChainMaps.ChainCount Low High R.lower R.upper R.reverse R.br δ f)
    (h : BasedIdentity R δ f) : Drop R f := by
  rintro ⟨fm,fo,ha⟩
  let fx := @Fintype.ofFinite R.Outer h.1
  let fd : ∀ i o, Fintype (orbits i o) := fun i o ↦ @Fintype.ofFinite _ (h.2.2.1 i o)
  let ff : ∀ i o, Fintype (forth i o) := fun i o ↦ @Fintype.ofFinite _ (h.2.2.2.1 i o)
  let fb : ∀ i o, Fintype (back i o) := fun i o ↦ @Fintype.ofFinite _ (h.2.2.2.2.1 i o)
  let fh : ∀ i o, Fintype (minus i o) := fun i o ↦ @Fintype.ofFinite _ (h.2.2.2.2.2.1 i o)
  let r : ChainRetract (count orbits (atOrbit f)).mulVecLin
      (count siblings (atOrbit f)).mulVecLin :=
    ⟨(count forth (atRigid f)).mulVecLin,(count back (atRigid f)).mulVecLin,
      (count minus (atMinus f)).mulVecLin,
      fun x ↦ (@hF.2.2.2.2.2 fx fm fd fo ff x).symm,
      fun y ↦ (@hB.2.2.2.2.2 fm fx fo fd fb y).symm,
      fun x ↦ @h.2.2.2.2.2.2 fx fm fd ff fb fh x⟩
  exact ⟨fx,fd,r.acyclic ha⟩

end JainFirst.Unconditional.SelectedEdgeReplacement
