module
public import JainFirst.Unconditional.CompactEndInverse.Defect
public import JainFirst.Unconditional.MovingEndInverse.NeckCompare
public import JainFirst.Unconditional.CompactEndFrames.Selected
public import JainFirst.Unconditional.CompactEndPhase.Component
public import JainFirst.Unconditional.MovingEndInverse.NeckControl
public import JainFirst.Unconditional.MovingEndInverse.Stable
public import JainFirst.Unconditional.CompactEndInverse.Centre

public import JainFirst.Unconditional.CompactCompositionInverse.Reader
public import JainFirst.Unconditional.CompactCompositionInverse.Control
public import JainFirst.Unconditional.CompactCompositionInverse.Chosen

import all JainFirst.Native.BlockF2ClosedCore

/-! The true directional weight has the sign of the breaking on the translated middle patch. -/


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

local instance compactEndCompareFact : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

local instance compactEndCompareDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance compactEndCompareDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance compactEndCompareJetProper : ProperSpace Jet := by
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


open JainFirst.Native.Slice.Block

theorem compare_neck (hδ : 0 ≤ δ)
    (M₀ : Symbol) (hn : ∀ᵐ z ∂ν, ∀ j : Triple,
      M₀ z j = j.2.1 + (chartAt m e).field hND (z.2,0) j.2.2) :
    WeightComparison δ 1 (breakingCenter (sideOf e)) (fun T ↦ (memberAt W T).stateSymbol)
      (stripDirectionalSymbol M₀ (breakingSlope (sideOf e) δ))
      (fun T ↦ (chartAt m e).fromModel hND (memberAt W T).tube) := by
  obtain ⟨L,hL,hb⟩ := control_on_neck W
  intro ε hε
  let η := (ε/2)/(L+1)
  have hη : 0 < η := by unfold η; positivity
  have hLη : η * L ≤ ε / 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.le) ?_
    exact (div_mul_cancel₀ _ (by positivity : L+1 ≠ 0)).le
  filter_upwards [hb,neck_defect W M₀ hn (ε/2) (half_pos hε),
    eventually_ge_atTop (16 * (δ / η + 1)),eventually_gt_atTop 0] with T hB hR hr hpos
  let c := breakingCenter (sideOf e) T
  let B := (chartAt m e).fromModel hND (memberAt W T).tube
  have ht := (measurePreserving_nativeStripShift c).quasiMeasurePreserving.tendsto_ae
  filter_upwards [nativeStripTranslateLp_ae ∞ c (stripSmoothWeightSpliceSymbol (memberAt W T).stateSymbol δ),
    ht.eventually hR, ht.eventually (stripSmoothWeightSpliceSymbol_ae M₀ δ),ht.eventually hn,
    stripDirectionalSymbol_ae M₀ (breakingSlope (sideOf e) δ),hn,Floer.openStrip_ae]
    with z hshift hraw hs' hn' hd hnz hz hp
  have hm : z+(c,0) ∈ domain (sideOf e) T := shift_mem hp
  have ho : z+(c,0) ∈ Floer.openStrip := by
    change (z+(c,0)).2 ∈ Ioo (0:ℝ) 1
    rwa [Prod.snd_add,add_zero]
  have h₁ := hraw hm
  obtain ⟨hfar,hside⟩ := shifted_patch_far δ hpos (sideOf e) (Or.inr hp)
  have h₀ : ‖B (z+(c,0))‖ ≤ L := (hB.2.2 _ ⟨hm,ho⟩).2.2.1
  have h₂ := neck_weight hδ hη hL hr hfar _ h₀
    (stripSmoothWeightSpliceSymbol M₀ δ (z+(c,0)))
    (stripDirectionalSymbol M₀ (breakingSlope (sideOf e) δ) z) (by
      intro j
      rw [hs',hd,hn',hnz,← hside,Prod.snd_add,add_zero,sub_smul]
      abel)
  rw [smoothSplice_zero,centeredSymbol,hshift,shift_fibre_jet]
  change ‖_ - (B (z+(c,0))).comp (stripDirectionalSymbol M₀ (breakingSlope (sideOf e) δ)
    (z+((0 : ℝ),0)))‖ ≤ ε
  rw [show ((0:ℝ),(0:ℝ)) = (0 : Point) from rfl,add_zero]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add h₁ (h₂.trans hLη)).trans (add_halves ε).le)

end JainFirst.Unconditional.CompactEndInverse
