module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassPaidCore
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalPackingResidual
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNativeReadout
import all JainFirst.Unconditional.ContinuationBubbles.InteriorNativeReadout

/-! Use the exact total-area readback of the finite old packing to
pay possible tail overlaps in original complex neck footprints. -/

@[expose] public noncomputable section

open BigOperators Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationCentralEquationPassage Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {δ : ℝ} {N : ℕ}

/-- In the actual original complex coordinates, every test avoiding a
suitably large fixed packed core has small native mass. The whole
growing paid union is used only in the accounted-energy difference;
the test may cross its tails. No change of original subsequence occurs. -/
theorem PhysicalAffinePacking.exists_fixed_complex_core_absorbs_native_tail
    (P : PhysicalAffinePacking u δ N) {τ m : ℕ → ℕ} (hτ : StrictMono τ)
    (hm : Tendsto m atTop atTop)
    (hPaidClosed : ∀ᶠ n in atTop, P.covered (m n) (τ n) ⊆ closedStrip)
    (hPaid : Tendsto (fun n ↦ P.coveredMass (m n) (τ n)) atTop (𝓝 P.physicalArea))
    {U : ℕ → Set R2} (hU : ∀ n, U n ⊆ closedStrip)
    (hResidual : Tendsto (fun n ↦ ∫ z in U n \ P.covered (m n) (τ n),
      continuationDensity D (u (P.subsequence (τ n))).map z) atTop (𝓝 0))
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ k : ℕ, ∀ {T : ℕ → Set ℂ},
      (∀ᶠ n in atTop, T n ⊆ L ⁻¹' U n) →
      (∀ᶠ n in atTop, Disjoint (T n) (L ⁻¹' P.covered k (τ n))) →
      ∀ᶠ n in atTop, (∫ z in T n,continuationBubbleComplexDensity (u (P.subsequence (τ n))) z) < θ := by
  classical
  let C (k : ℕ) (i : Fin N) := trimmedBubbleDomain (P.domain i) (P.attachment i) k
  let energy (k : ℕ) : ℝ := ∑ i, ∫ z in C k i, boundaryAreaDensity form (P.map i) (P.domain i) z
  have hEnergy : Tendsto energy atTop (𝓝 P.physicalArea) := tendsto_finsetSum _ fun i _ ↦
    tendsto_integral_trimmedBubbleDomain (P.domain_closed i) (P.attachment i) (P.area_integrable i)
  have hMeas (k n : ℕ) : MeasurableSet (P.covered k n) :=
    MeasurableSet.iUnion fun i ↦ (physicalBubbleFootprint_isCompact
      (trimmedBubbleDomain_isCompact (P.domain_closed i) (P.attachment i) k) _ _).measurableSet
  have hClosed (k : ℕ) : ∀ᶠ n in atTop, P.covered k n ⊆ closedStrip :=
    (eventually_all.2 (P.native_test k)).mono fun _ hn ↦ iUnion_subset hn
  have hFixed (k : ℕ) : Tendsto (fun n ↦ P.coveredMass k n) atTop (𝓝 (energy k)) := by
    have h := tendsto_finsetSum Finset.univ fun i _ ↦ P.native_test_area k i
    apply h.congr'
    filter_upwards [P.eventually_covered_pairwise k,eventually_all.2 (P.native_test k)] with n hd hs
    symm
    exact integral_iUnion_fintype
      (fun i ↦ (physicalBubbleFootprint_isCompact
        (trimmedBubbleDomain_isCompact (P.domain_closed i) (P.attachment i) k)
          (P.center i n) (P.scale i n)).measurableSet)
      hd (fun i ↦ (continuationDensity_integrable_closed (u (P.subsequence n))).mono_set (hs i))
  have hMono (k : ℕ) : ∀ᶠ n in atTop, L ⁻¹' P.covered k (τ n) ⊆ L ⁻¹' P.covered (m n) (τ n) :=
    (hm.eventually_ge_atTop k).mono fun _ hk ↦
      preimage_mono (iUnion_mono fun i ↦ image_mono (image_mono (trimmedBubbleDomain_mono _ _ hk)))
  let g (n : ℕ) := continuationBubbleComplexDensity (u (P.subsequence (τ n)))
  have hRead (n : ℕ) {Q : Set R2} (hQ : Q ⊆ closedStrip) :
      (∫ z in L ⁻¹' Q,g n z) = ∫ z in Q, continuationDensity D (u (P.subsequence (τ n))).map z := by
    rw [show (∫ z in L ⁻¹' Q,g n z) = ∫ z in Q ∩ openStrip,
      continuationDensity D (u (P.subsequence (τ n))).map z from continuationBubbleComplexDensity_integral _ _]
    exact setIntegral_congr_set ((closedStrip_ae_le_openStrip hQ).mono fun z hz ↦ and_iff_left_of_imp hz)
  have hPaid' : Tendsto (fun n ↦ ∫ z in L ⁻¹' P.covered (m n) (τ n),g n z) atTop (𝓝 P.physicalArea) :=
    hPaid.congr' (hPaidClosed.mono fun n hn ↦ (hRead n hn).symm)
  have hFixed' (k : ℕ) :
      Tendsto (fun n ↦ ∫ z in L ⁻¹' P.covered k (τ n),g n z) atTop (𝓝 (energy k)) :=
    ((hFixed k).comp hτ.tendsto_atTop).congr'
      ((hτ.tendsto_atTop.eventually (hClosed k)).mono fun n hn ↦ (hRead n hn).symm)
  have hR' : Tendsto (fun n ↦ ∫ z in (L ⁻¹' U n) \ (L ⁻¹' P.covered (m n) (τ n)),g n z)
      atTop (𝓝 0) := hResidual.congr fun n ↦ (hRead n (sdiff_subset.trans (hU n))).symm
  exact exists_fixed_paid_core_absorbs_native_tail_overlap
    (fun _ ↦ continuationBubbleComplexDensity_integrable _) (fun _ ↦ continuationBubbleComplexDensity_nonneg _)
    (fun n ↦ Complex.equivRealProdCLM.continuous.measurable (hMeas (m n) (τ n)))
    (fun k n ↦ Complex.equivRealProdCLM.continuous.measurable (hMeas k (τ n)))
    hMono hPaid' hFixed' hEnergy hR' hθ

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_fixed_complex_core_absorbs_native_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.exists_fixed_complex_core_absorbs_native_tail
