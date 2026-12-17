module

public import JainFirst.Native.BlockF2NativeL4Estimate
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2L4ValueEstimate
import all JainFirst.Native.BlockF2NativeL4Estimate
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.V5.Native.Fredholm2Shift
import all TauCeti.Analysis.Sobolev.Strip.Jet
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Admissible tests for the native constant strip adjoint

A globally smooth compact test with the two plane conditions gives an element of
the literal completed carrier. The native operator reads exactly its classical
Cauchy–Riemann derivative almost everywhere.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti TauCeti.StripSobolev
open scoped ContDiff ENNReal

namespace JainFirst.Native.Slice.Block

open NativeInterface.V2 JainFirst.Floer.V5.Native

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev Point := ℝ × ℝ
private abbrev nativeStripMeasure : Measure Point := volume.restrict Floer.openStrip
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {F₀ F₁ : Submodule ℝ V} {J : AlmostComplexStructure V}

local notation "planes" => (fun (side : Bool) (_ : ℝ) ↦ ite (side = true) F₁ F₀)

/-- Classical compactly supported admissible tests have their usual jets and defect
in the literal unweighted native completion. -/
theorem exists_nativeConstantStripFour_of_compactSmooth
    {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ) (hξc : HasCompactSupport ξ)
    (hb₀ : ∀ s, ξ (s, 0) ∈ F₀) (hb₁ : ∀ s, ξ (s, 1) ∈ F₁) :
    ∃ x : StripW1p 0 planes 4,
      (x.val : ℝ × ℝ → V × V × V) =ᵐ[volume.restrict Floer.openStrip] jet ξ ∧
      nativeConstantStripDbarFour F₀ F₁ J x =ᵐ[volume.restrict Floer.openStrip]
        constantStripCRDefect J ξ := by
  have hderiv := hξ.continuous_fderiv (by simp)
  have hs : Continuous (fun z : Point ↦ fderiv ℝ ξ z (1, 0)) :=
    (ContinuousLinearMap.apply ℝ V (1, 0)).continuous.comp hderiv
  have ht : Continuous (fun z : Point ↦ fderiv ℝ ξ z (0, 1)) :=
    (ContinuousLinearMap.apply ℝ V (0, 1)).continuous.comp hderiv
  have hj : Continuous (jet ξ) := hξ.continuous.prodMk (hs.prodMk ht)
  have hjc : HasCompactSupport (jet ξ) := by
    refine hξc.mono' fun z hz ↦ ?_
    by_contra h
    have h0 : ξ z = 0 := image_eq_zero_of_notMem_tsupport h
    have hd0 : fderiv ℝ ξ z = 0 := fderiv_of_notMem_tsupport ℝ h
    exact hz (by simp [jet_apply, h0, hd0])
  have hmem : MemLp (jet ξ) 4 nativeStripMeasure := hj.memLp_of_hasCompactSupport hjc
  let xL := hmem.toLp (jet ξ)
  have hcore : xL ∈ stripCore 0 planes 4 := by
    refine ⟨ξ, hξ.contDiffOn, hξc, fun s ↦ ?_, ?_⟩
    · simpa using And.intro (hb₀ s) (hb₁ s)
    · filter_upwards [hmem.coeFn_toLp, stripOpen_ae] with z hz hΩ
      change xL z = _ at hz
      rw [hz, stripJet, fderivWithin_of_mem_nhds (stripClosed_mem_nhds hΩ),
        zero_mul, Real.exp_zero, one_smul, jet_apply]
  let x : StripW1p 0 planes 4 :=
    ⟨xL, (Submodule.le_topologicalClosure _ : _ ≤ StripW1p 0 planes 4)
      (Submodule.subset_span hcore)⟩
  refine ⟨x, hmem.coeFn_toLp, ?_⟩
  let L := shiftedJetRead 0 J.toLinearMap.toContinuousLinearMap
  filter_upwards [L.coeFn_compLpL xL, hmem.coeFn_toLp] with z hz hjz
  change ((L.compLpL 4 nativeStripMeasure xL) : Point → V) z = _
  rw [hz]
  change xL z = _ at hjz
  rw [hjz]
  simp [L, shiftedJetRead, constantStripCRDefect, stdComplexLineReal_eq, stdComplexLineImag_eq, jet_apply]

end JainFirst.Native.Slice.Block
