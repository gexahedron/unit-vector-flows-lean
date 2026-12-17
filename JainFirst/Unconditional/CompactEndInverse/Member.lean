module
public import JainFirst.Unconditional.RelativeParameterRegularity.CompactResidual
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Native.BlockF2TraceBound
public import JainFirst.Unconditional.CompactEndInverse.Neck
public import JainFirst.Unconditional.CompactEndInverse.Adopt
public import JainFirst.Unconditional.CompactEndInverse.Current
public import JainFirst.Unconditional.CompactEndInverse.Columns
public import JainFirst.Unconditional.MovingEndInverse.Length
public import JainFirst.Unconditional.MovingEndInverse.JointGauge
public import JainFirst.Unconditional.CompactEndFrames.Selected
public import JainFirst.Unconditional.CompactEndPhase.Component
public import JainFirst.Unconditional.MovingEndInverse.NeckControl
public import JainFirst.Unconditional.MovingEndInverse.Stable
public import JainFirst.Unconditional.CompactEndInverse.Centre

public import JainFirst.Unconditional.CompactCompositionInverse.Reader
public import JainFirst.Unconditional.CompactCompositionInverse.Control
public import JainFirst.Unconditional.CompactCompositionInverse.Chosen

import all JainFirst.Native.BlockF2ClosedCore

/-! Pass from the index and regularity at a marked zero to the central inverse in the weight gauge. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactEndInverse
open JainFirst.Unconditional.CompactCompositionInverse
  JainFirst.Unconditional.CompactEndResidual

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  (exists_continuationBoundedLength_firstJetBound)
open JainFirst.Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance compactEndMemberFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance compactEndMemberDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactEndMemberDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactEndMemberJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet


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

variable {R : RoundTrip E} {m : NondegenerateEnd R.base R.lower R.upper} {e : Breaking R}
  {δ : ℝ} (W : JainFirst.Unconditional.CompactEndFrames.Family m e δ)

local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "hND" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))
local notation "Ω" T:max => domain (sideOf e) T
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Triple" => (Fibre × Fibre × Fibre)
local notation "Symbol" => Lp ((Fibre × Fibre × Fibre) →L[ℝ] Fibre) ∞ ν

open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField stripWeightLogDerivative)


open JainFirst.Pairwise.NativeRelativeContinuationSection
  JainFirst.Unconditional.MovingEndInverse
  JainFirst.Native.Slice.Block

local notation "L₀" => StripLp (E := Fibre) 4

open JainFirst.Unconditional.CompactEndFrames

variable {i o : R.Outer} {r : ℝ × HilbertParameters}
  {j₀ : SmoothEmbedding R.transverse.low.model (sphereProductModel (Dart E)) ∞
    R.transverse.low.carrier (Dart E → UnitSphere)}
  {j₁ : SmoothEmbedding R.transverse.high.model (sphereProductModel (Dart E)) ∞
    R.transverse.high.carrier (Dart E → UnitSphere)}
  {u : ContinuationStrip (selectedCompactRelativeData R.forward R.reverse R.bf R.br r.1 r.2)
    (fun _ ↦ range j₀) (fun _ ↦ range j₁) i.val o.val}
  (P : RetainedCompactSectionConstruction R.forward R.reverse R.bf R.br r j₀ j₁ u δ)

local notation "Tube" => P.reference.tube
local notation "State" => StripW1p δ P.reference.planes 4
local notation "Img" => FrameImage Fibre Amb (Feature × Fibre)

def MemberModel {t : ℝ} (v : Relative R t i o) (δ : ℝ) : Prop :=
  ∃ (M : StripLocation J (Feature × Fibre) δ v
        (fun _ ↦ R.transverse.low) (fun _ ↦ R.transverse.high)) (f : ℝ → L₀),
    Observation M.tube R t M.state f ∧
    ((stripJetOperator 0 M.planes 4 (stripSmoothWeightSpliceSymbol M.coefficient δ)).coprod
      ((stripWeightTargetGauge (V := Fibre) δ 4).toContinuousLinearMap.comp (fderiv ℝ f 0))).IsInvertible

theorem member_model (G : FixedSphereProductReadoutGeometry P.reference) (hδ : 0 ≤ δ)
    (hj₀ : cobordismFixedBoundary_embeddingBrane j₀ = R.transverse.low)
    (hj₁ : cobordismFixedBoundary_embeddingBrane j₁ = R.transverse.high)
    {t : ℝ} (ht : t ∈ Ioo (r.1-1) (r.1+1)) (v : Relative R t i o)
    (x : State) (hx : x ∈ (Tube).region) (he : (Tube).map x = v.map)
    (hEnd : ContinuationStripFullEndJets v δ)
    (hFred : (fderiv ℝ (fun y ↦ P.sectionMap (y,(t,R.c))) x).IsFredholm)
    (hi : (fderiv ℝ (fun y ↦ P.sectionMap (y,(t,R.c))) x).index = -1)
    (hon : Surjective (fderiv ℝ (fun y : State × ℝ ↦ P.sectionMap (y.1,(y.2,R.c))) (x,t))) :
    MemberModel v δ := by
  obtain ⟨hc,hb,g,hg⟩ := adopt P G hδ x hx v he hEnd
  obtain ⟨N,hN,hD,hds⟩ := current (R := R) (i := i) (o := o) P hδ ht x hc hb
  obtain ⟨_,hs,_,_,_,_,_,hr,_⟩ := P.nativeSection
  have hd : DifferentiableAt ℝ P.sectionMap (x,(t,R.c)) :=
    (hs.contDiffAt (((Tube).region_isOpen.prod isOpen_univ).mem_nhds
      ⟨hx,mem_univ _⟩)).differentiableAt (by simp)
  obtain ⟨hf,hj⟩ := slice_length_derivative P.sectionMap x t R.c hd
  let f (σ : ℝ) := P.sectionMap (x,(t+σ,R.c))
  have hl := P.reference.lower_tangent x hc
  have hu := P.reference.upper_tangent x hc
  rw [hj₀] at hl
  rw [hj₁] at hu
  let M : StripLocation J (Feature × Fibre) δ v
      (fun _ ↦ R.transverse.low) (fun _ ↦ R.transverse.high) :=
    ⟨_,Tube,x,hc,he,hl,hu,g,_,hg,N,hN,hds⟩
  rw [hj,hD] at hon
  rw [hD] at hi hFred
  refine ⟨M,f,⟨hf,?_⟩,member_joint_model N (fderiv ℝ f 0) hds hFred hi hon⟩
  have hn : ∀ᶠ σ in 𝓝 (0:ℝ), t+σ ∈ Ioo (r.1-1) (r.1+1) :=
    (continuous_const.add continuous_id).continuousAt.eventually
      (isOpen_Ioo.mem_nhds (show t + (0:ℝ) ∈ Ioo (r.1-1) (r.1+1) by rw [add_zero]; exact ht))
  filter_upwards [hn] with σ hs'
  exact (hr x hc (t+σ,R.c) hs').2

end JainFirst.Unconditional.CompactEndInverse
