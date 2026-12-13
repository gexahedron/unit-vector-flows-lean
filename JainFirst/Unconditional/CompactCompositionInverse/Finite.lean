module

public import JainFirst.Unconditional.CompactCompositionInverse.Components

/-! Take one bound and one neck threshold on the full finite dependent products. -/


@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactCompositionInverse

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

local instance compactFiniteFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local notation "Feature" => ((ℝ × ℝ) × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3))
local notation "Jet" => (((ℝ × ℝ) × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3)) × (Point →L[ℝ] ((ℝ × ℝ) × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
    (D → Vec3))))

local instance compactFiniteDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactFiniteDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactFiniteJetProper : ProperSpace Jet := by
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

variable {R : RoundTrip E} {p : R.Matched} {δ : ℝ} (W : Family p δ)

local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "hND" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic (Dart E))
local notation "Ω" T:max => spatialSpliceFramePatch T 1

open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
  JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.ContinuationPreglueResidual

variable {A B : StripData (sphereProductForm (Dart E))}
  {L₀ L₁ : Set (Dart E → UnitSphere)}

local notation "OneFeature" => (ℝ × CobordismFixedBoundaryFeatures Fibre Amb)
local notation "OneJet" => (OneFeature × (Point →L[ℝ] OneFeature))

local instance compactFiniteOneJetProper : ProperSpace OneJet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ OneFeature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] OneFeature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ OneJet

def RegularAt (R : RoundTrip E) (δ : ℝ) (b d : HilbertParameters) : Prop :=
  Regular R.transverse.low R.transverse.high R.lower R.upper R.forward δ b ∧
  Regular R.transverse.low R.transverse.high R.lower R.upper R.reverse δ d

def MiddleWeight (R : RoundTrip E) (δ : ℝ) : Prop :=
  Weights R.middle R.transverse.low R.transverse.high R.lower R.upper δ

def BaseWeight (R : RoundTrip E) (δ : ℝ) : Prop :=
  Weights R.base R.transverse.low R.transverse.high R.lower R.upper δ

/-- Both one-way selections can be intersected with any other required
residual sets in these same two parameter spaces. -/
theorem residual_both [Nonempty (Dart E)] (R : RoundTrip E)
    [Finite R.Outer] [Finite R.Middle]
    (h₀ : IsCompact R.lower) (h₁ : IsCompact R.upper)
    (hb : BaseWeight R δ) (hm : MiddleWeight R δ) :
    ∀ᶠ b in residual HilbertParameters, ∀ᶠ d in residual HilbertParameters,
      RegularAt R δ b d := by
  filter_upwards [residual_regular R.transverse h₀ h₁ R.forward hm hb] with b h
  filter_upwards [residual_regular R.transverse h₀ h₁ R.reverse hb hm] with d hd
  exact ⟨h,hd⟩

abbrev Carrier (R : RoundTrip E) (δ : ℝ) := R.RigidPairs OneJet δ

def actual (R : RoundTrip E) (δ : ℝ) (b : Carrier R δ) : R.Matched :=
  R.matchedPair OneJet δ b

theorem rigid_inverse (R : RoundTrip E) (hδ : 0 < δ)
    (h : RegularAt R δ R.bf R.br) (hm : MiddleWeight R δ)
    (b : Carrier R δ) (W : Family (actual R δ b) δ) :
    ∃ B > (0 : ℝ), ∀ᶠ T in atTop, ∃ hT : W.start ≤ T, InverseAt W B T hT := by
  obtain ⟨gap,hg,hSpec⟩ := hm.1 b.2.1
  obtain ⟨L⟩ := h.1 b.2.1 b.2.2.1 b.2.2.2.1.val b.2.2.2.1.property
  obtain ⟨U⟩ := h.2 b.1 b.2.1 b.2.2.2.2.val b.2.2.2.2.property
  exact pair_inverse W hδ.le hg.2 hSpec L U

def Uniform (Q : Fin 3 → RoundTrip E) (δ : ℝ) (W : Selected Q δ) : Prop :=
  ∃ B > (0 : ℝ), ∃ N ≥ (4 : ℝ), ∀ T ≥ N, ∀ j (b : Carrier (Q j) δ),
    ∃ hT : (W j (actual (Q j) δ b)).start ≤ T,
      InverseAt (W j (actual (Q j) δ b)) B T hT

theorem common_inverse (Q : Fin 3 → RoundTrip E) (hδ : 0 < δ)
    [∀ j, Finite (Carrier (Q j) δ)]
    (h : ∀ j, RegularAt (Q j) δ (Q j).bf (Q j).br)
    (hm : ∀ j, MiddleWeight (Q j) δ) (W : Selected Q δ) :
    Uniform Q δ W := by
  have hi := fun j (b : Carrier (Q j) δ) ↦
    rigid_inverse (Q j) hδ (h j) (hm j) b (W j (actual (Q j) δ b))
  choose C _ hc using hi
  have hb : ∀ᶠ B in atTop, ∀ j b, C j b ≤ B :=
    eventually_all.mpr fun _ ↦ eventually_all.mpr fun _ ↦ eventually_ge_atTop _
  obtain ⟨B,hB,hb⟩ := ((eventually_gt_atTop (0 : ℝ)).and hb).exists
  have ht : ∀ᶠ T in atTop, ∀ j (b : Carrier (Q j) δ),
      ∃ hT : (W j (actual (Q j) δ b)).start ≤ T,
        InverseAt (W j (actual (Q j) δ b)) B T hT := by
    refine eventually_all.mpr fun j ↦ eventually_all.mpr fun b ↦ ?_
    filter_upwards [hc j b] with T ht
    obtain ⟨hT,hin⟩ := ht
    exact ⟨hT,inverse_mono _ hT (hb j b) hin⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((eventually_ge_atTop (4 : ℝ)).and ht)
  exact ⟨B,hB,N,(hN N le_rfl).1,fun T hT ↦ (hN T hT).2⟩


end JainFirst.Unconditional.CompactCompositionInverse
