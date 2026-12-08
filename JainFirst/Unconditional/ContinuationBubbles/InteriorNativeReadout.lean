module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNativeMass
public import JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryEnergy
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import all JainFirst.Floer.ContinuationEnergy
import all JainFirst.StripCompactnessRescaling
import all JainFirst.Floer.Strip

/-! Exact original-source and density readout from genuine continuation
strips. The complex source coordinates preserve the original real mass. -/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationCentralSmallEnergy ContinuationRemovable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ, R2) I
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM
local notation "TG" => TangentBundle IG (R2 × M)

/-- The graph of the original continuation map in complex source
coordinates, not a separately chosen plane or unperturbed sequence. -/
def continuationPhysicalComplexGraph (u : ContinuationStrip D lower upper input output) : ℂ → R2 × M :=
  fixedPhysicalGraph (stripMap u.map) ∘ L

/-- Extension by zero off the open strip of the literal native density. -/
def continuationBubbleComplexDensity (u : ContinuationStrip D lower upper input output) : ℂ → ℝ :=
  (L ⁻¹' openStrip).indicator (continuationDensity D u.map ∘ L)

omit [FiniteDimensional ℝ E] in
theorem continuationBubbleComplexDensity_nonneg (u : ContinuationStrip D lower upper input output) (z : ℂ) :
    0 ≤ continuationBubbleComplexDensity u z :=
  indicator_nonneg (s := L ⁻¹' openStrip) (f := continuationDensity D u.map ∘ L)
    (fun _ hz ↦ u.density_nonneg hz) z

omit [FiniteDimensional ℝ E] in
theorem continuationBubbleComplexDensity_integrable (u : ContinuationStrip D lower upper input output) :
    Integrable (continuationBubbleComplexDensity u) := by
  have hO : IsOpen (L ⁻¹' (openStrip : Set R2)) :=
    (isOpen_Ioo.preimage continuous_snd).preimage Complex.equivRealProdCLM.continuous
  have h := (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
    Complex.equivRealProdCLM.toHomeomorph.measurableEmbedding).2 u.finiteEnergy
  exact h.integrable_indicator hO.measurableSet

omit [FiniteDimensional ℝ E] in
theorem continuationBubbleComplexDensity_integral (u : ContinuationStrip D lower upper input output)
    (Q : Set R2) :
    (∫ z in L ⁻¹' Q, continuationBubbleComplexDensity u z) =
      ∫ q in Q ∩ openStrip, continuationDensity D u.map q := by
  have hO : IsOpen (L ⁻¹' (openStrip : Set R2)) :=
    (isOpen_Ioo.preimage continuous_snd).preimage Complex.equivRealProdCLM.continuous
  rw [continuationBubbleComplexDensity,setIntegral_indicator hO.measurableSet, ← preimage_inter]
  exact Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.equivRealProdCLM.toHomeomorph.measurableEmbedding _ _

omit [FiniteDimensional ℝ E] in
theorem continuationPhysicalComplexGraph_smooth (u : ContinuationStrip D lower upper input output) :
    ContMDiffOn IC IG ∞ (continuationPhysicalComplexGraph u) complexStrip := by
  have hL : ContMDiff IC IR ∞ L := Complex.equivRealProdCLM.contDiff.contMDiff
  exact (contMDiff_id.contMDiffOn.prodMk u.smooth).comp hL.contMDiffOn (fun _ hz ↦ hz)

omit [FiniteDimensional ℝ E] in
private theorem continuation_original_differentiable
    (u : ContinuationStrip D lower upper input output) {z : R2} (hz : z ∈ openStrip) :
    MDifferentiableAt IR I (stripMap u.map) z :=
  ((u.smooth.mono (fun _ h ↦ Ioo_subset_Icc_self h)).contMDiffAt
    ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)).mdifferentiableAt (by simp)

omit [FiniteDimensional ℝ E] in
private theorem continuation_original_equation
    (u : ContinuationStrip D lower upper input output) {z : R2} (hz : z ∈ openStrip) :
    LocalContinuationEquation D (stripMap u.map) z := u.timeDerivative_eq_complexStructure hz

theorem continuationPhysicalComplexGraph_equation (hf : form.IsNondegenerate)
    (u : ContinuationStrip D lower upper input output) {z : ℂ} (hz : z.im ∈ Ioo (0 : ℝ) 1) :
    mfderiv IC IG (continuationPhysicalComplexGraph u) z Complex.I =
      continuationPhysicalGraphACS hf D (continuationPhysicalComplexGraph u z)
        (mfderiv IC IG (continuationPhysicalComplexGraph u) z (1 : ℂ)) :=
  local_physical_graph_complex_equation hf (continuation_original_differentiable u (z := L z) hz)
    (continuation_original_equation u hz)

/-- The normalized tangent's vertical density is the original continuation
energy at the original rescaling point, multiplied by the geometric
Jacobian of that actual source rescaling. -/
theorem physicalGraphVerticalDensity_native_strip_rescale
    (u : ContinuationStrip D lower upper input output) {z c : ℂ} {ε : ℝ}
    (hz : (StableExtraction.planeRescale c ε z).im ∈ Ioo (0 : ℝ) 1) :
    let g := continuationPhysicalComplexGraph u ∘ StableExtraction.planeRescale c ε
    physicalGraphVerticalDensity D (⟨g z,mfderiv IC IG g z (1 : ℂ)⟩ : TG) =
      ε ^ 2 * continuationBubbleComplexDensity u (StableExtraction.planeRescale c ε z) := by
  change _ = ε ^ 2 * (L ⁻¹' openStrip).indicator (continuationDensity D u.map ∘ L)
    (StableExtraction.planeRescale c ε z)
  rw [indicator_of_mem (show StableExtraction.planeRescale c ε z ∈ L ⁻¹' openStrip from hz)]
  exact physicalGraphVerticalDensity_planeRescale
    (continuation_original_differentiable u (z := L (StableExtraction.planeRescale c ε z)) hz)
    (continuation_original_equation u hz)

/-- Native energy converges from the actual rescaled physical graph
one-jet. No area convergence or regularity at a puncture is presupposed. -/
theorem native_interior_rescaled_density_tendsto
    (u : ℕ → ContinuationStrip D lower upper input output)
    {c : ℕ → ℂ} {ε : ℕ → ℝ} {z : ℂ} {w : ℂ → R2 × M}
    (hOpen : ∀ᶠ n in atTop, (StableExtraction.planeRescale (c n) (ε n) z).im ∈ Ioo (0 : ℝ) 1)
    (hT : Tendsto (fun n ↦
      let g := continuationPhysicalComplexGraph (u n) ∘ StableExtraction.planeRescale (c n) (ε n)
      (⟨g z,mfderiv IC IG g z (1 : ℂ)⟩ : TG)) atTop
      (𝓝 (⟨w z,mfderiv IC IG w z (1 : ℂ)⟩ : TG))) :
    Tendsto (fun n ↦ ε n ^ 2 * continuationBubbleComplexDensity (u n)
      (StableExtraction.planeRescale (c n) (ε n) z)) atTop
      (𝓝 (physicalGraphVerticalDensity D (⟨w z,mfderiv IC IG w z (1 : ℂ)⟩ : TG))) := by
  refine ((continuous_physicalGraphVerticalDensity D).continuousAt.tendsto.comp hT).congr' ?_
  filter_upwards [hOpen] with n hn
  exact physicalGraphVerticalDensity_native_strip_rescale (u n) hn

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.continuationBubbleComplexDensity_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.continuationBubbleComplexDensity_integral

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.continuationPhysicalComplexGraph_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.continuationPhysicalComplexGraph_equation

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_interior_rescaled_density_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_interior_rescaled_density_tendsto
