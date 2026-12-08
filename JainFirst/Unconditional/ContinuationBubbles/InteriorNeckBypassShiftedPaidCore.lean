module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassActualPaidCore
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassPaidTests
public import JainFirst.Unconditional.ContinuationBubbles.SelectedWindowsNativeData

/-! Literal horizontal source translation of the paid-core control
for the original retained escaping continuation profile. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7800000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {δ : ℝ} {N : ℕ}

/-- The control reads the original paid finite packing on the same
selected subsequence, even in an escaping chart with arbitrary actual
horizontal shifts. No assumption of convergence of the unshifted source
centres or boundedness of the translations is made. -/
theorem PhysicalAffinePacking.nativeShiftedInteriorNeckPaidCoreControl
    (P : PhysicalAffinePacking u δ N) {τ m : ℕ → ℕ} (hτ : StrictMono τ)
    (hm : Tendsto m atTop atTop)
    (hPaidClosed : ∀ᶠ n in atTop, P.covered (m n) (τ n) ⊆ closedStrip)
    (hPaid : Tendsto (fun n ↦ P.coveredMass (m n) (τ n)) atTop (𝓝 P.physicalArea))
    {U : ℕ → Set R2} (hU : ∀ n, U n ⊆ closedStrip)
    (hResidual : Tendsto (fun n ↦ ∫ z in U n \ P.covered (m n) (τ n),
      continuationDensity D (u (P.subsequence (τ n))).map z) atTop (𝓝 0))
    (a : ℕ → ℝ) :
    NativeInteriorNeckPaidCoreControl (selectedShiftedBubbleDensity u (P.subsequence ∘ τ) a)
      (fun n ↦ (fun z : ℂ ↦ z + (a n : ℂ)) ⁻¹' (L ⁻¹' U n))
      (fun k n ↦ (fun z : ℂ ↦ z + (a n : ℂ)) ⁻¹' (L ⁻¹' P.covered k (τ n))) := by
  intro θ hθ
  obtain ⟨k,hk⟩ := P.exists_fixed_complex_core_absorbs_native_tail
    hτ hm hPaidClosed hPaid hU hResidual hθ
  let e (n : ℕ) : ℂ ≃ₜ ℂ := Homeomorph.addRight (a n : ℂ)
  refine ⟨k,?_⟩
  intro T hT hK
  let W (n : ℕ) : Set ℂ := e n '' T n
  have hW : ∀ᶠ n in atTop, W n ⊆ L ⁻¹' U n := hT.mono fun _ h ↦
    image_subset_iff.2 h
  have hWK : ∀ᶠ n in atTop, Disjoint (W n) (L ⁻¹' P.covered k (τ n)) := by
    filter_upwards [hK] with n hn
    apply Set.disjoint_left.2
    rintro _ ⟨x,hx,rfl⟩ hOld
    exact Set.disjoint_left.1 hn hx hOld
  have hRead (n : ℕ) :
      (∫ z in T n, selectedShiftedBubbleDensity u (P.subsequence ∘ τ) a n z) =
        ∫ z in W n, continuationBubbleComplexDensity (u (P.subsequence (τ n))) z := by
    have hMP : MeasurePreserving (e n) volume volume := measurePreserving_add_right volume _
    have h := hMP.setIntegral_preimage_emb (e n).measurableEmbedding
      (continuationBubbleComplexDensity (u (P.subsequence (τ n)))) (W n)
    rw [show e n ⁻¹' W n = T n from Set.preimage_image_eq _ (e n).injective] at h
    exact h
  exact (hk hW hWK).mono fun n hn ↦ (hRead n).trans_lt hn

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.nativeShiftedInteriorNeckPaidCoreControl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.nativeShiftedInteriorNeckPaidCoreControl
