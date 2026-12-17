module

public import JainFirst.Analysis.RegularZeroCoordinates
public import JainFirst.Native.StripQuotientChartAssembly
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.StripSpaces

/-!
# Smooth coordinates for the original realized sliced strip equation

The actual sliced derivative and its Fredholm/surjectivity certificate
come from the realized native chart at its original zero. The regular
level-set theorem then constructs finite-dimensional smooth coordinates
for that same sliced equation on its original regional source.
-/

public noncomputable section

open Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2.StripChart

open JainFirst.Floer JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 2

local instance stripSlicedZeroCoordinatesExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : PairData (form := form)} {L₀ L₁ : Set M}
  {input output : Chord A L₀ L₁} {δ : ℝ} {lower upper : BraneData I M}

/-- A realized native slice has actual finite-dimensional smooth zero
coordinates for its literal equation and actual restricted derivative.
No replacement operator or desired smooth chart is supplied. -/
theorem exists_sliced_regularZeroCoordinates
    (c : StripChart A input output 4 δ) (hReal : c.Realized A input output lower upper)
    (h0 : (0 : StripW1p δ c.planes 4) ∈ c.region) (hz : c.sectionMap 0 = 0) :
    let fs : c.slice.ker → StripLp (E := E) 4 := fun b ↦ c.sectionMap (b : StripW1p δ c.planes 4)
    let Ds := (fderiv ℝ c.sectionMap 0).comp c.slice.ker.subtypeL
    FiniteDimensional ℝ Ds.ker ∧
      Nonempty (RegularZeroCoordinates fs Ds (Subtype.val ⁻¹' c.region)
        (show fs 0 = 0 from hz)) := by
  intro fs Ds
  let : CompleteSpace (StripW1p δ c.planes 4) := Submodule.topologicalClosure.completeSpace _
  let Us : Set c.slice.ker := Subtype.val ⁻¹' c.region
  obtain ⟨hSection, _, _, _, hZeros⟩ := hReal
  obtain ⟨_, _, _, _, hOpen, _, _, hSmooth, _⟩ := hSection
  obtain ⟨_, _, hDerivative, hSurj, hIndex⟩ := hZeros 0 h0 hz
  obtain ⟨_, _, _, _, hFred, _, _⟩ := hIndex
  have hDsFred : Ds.IsFredholm := hFred
  have hUs : IsOpen Us := hOpen.preimage continuous_subtype_val
  have hUs₀ : (0 : c.slice.ker) ∈ Us := h0
  have hSliceSmooth : ContDiffOn ℝ ∞ fs Us :=
    hSmooth.comp c.slice.ker.subtypeL.contDiff.contDiffOn (fun _ hb ↦ hb)
  have hFullStrict : HasStrictFDerivAt c.sectionMap (fderiv ℝ c.sectionMap 0) 0 :=
    (hSmooth.contDiffAt (hOpen.mem_nhds h0)).hasStrictFDerivAt hDerivative (by simp)
  have hInclusion : HasStrictFDerivAt
      (fun b : c.slice.ker ↦ (b : StripW1p δ c.planes 4)) c.slice.ker.subtypeL 0 :=
    c.slice.ker.subtypeL.hasStrictFDerivAt
  have hStrict : HasStrictFDerivAt fs Ds 0 := hFullStrict.comp 0 hInclusion
  have hfs₀ : fs 0 = 0 := hz
  exact ⟨hDsFred.finite_ker, exists_regularZeroCoordinates hUs hUs₀ hSliceSmooth hStrict
    (LinearMap.range_eq_top.2 hSurj) hDsFred.closedComplemented_ker hfs₀⟩

end JainFirst.NativeInterface.V2.StripChart
