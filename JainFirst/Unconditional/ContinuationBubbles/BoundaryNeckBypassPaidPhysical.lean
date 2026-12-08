module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassShiftedPaidCore
public import JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingAffine

/-! The already packed original physical cores transport to either
literal signed edge coordinate by a measure-preserving half-turn.
This reads exactly the same original strip, horizontal shift, and
selected finite packing, without any new measured mass. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StripCompactness
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000

theorem NativeInteriorNeckPaidCoreControl.pullback_measurePreserving
    {g : ℕ → ℂ → ℝ} {allowed : ℕ → Set ℂ} {core : ℕ → ℕ → Set ℂ}
    (hPaid : NativeInteriorNeckPaidCoreControl g allowed core)
    {f : ℂ → ℂ} (hf : MeasurePreserving f volume volume) (hfE : MeasurableEmbedding f) :
    NativeInteriorNeckPaidCoreControl (fun n ↦ g n ∘ f)
      (fun n ↦ f ⁻¹' allowed n) (fun k n ↦ f ⁻¹' core k n) := by
  intro θ hθ
  obtain ⟨k,hk⟩ := hPaid θ hθ
  refine ⟨k,?_⟩
  intro T hT hOld
  have hAllowed : ∀ᶠ n in atTop, f '' T n ⊆ allowed n := hT.mono fun _ h ↦ image_subset_iff.2 h
  have hAvoid : ∀ᶠ n in atTop, Disjoint (f '' T n) (core k n) := by
    filter_upwards [hOld] with n hn
    apply Set.disjoint_left.2
    rintro _ ⟨x,hx,rfl⟩ hOld
    exact Set.disjoint_left.1 hn hx hOld
  filter_upwards [hk hAllowed hAvoid] with n hn
  have h := hf.setIntegral_preimage_emb hfE (g n) (f '' T n)
  rw [Set.preimage_image_eq _ hfE.injective] at h
  exact h.trans_lt hn

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {δ : ℝ} {N : ℕ}

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm

theorem PhysicalAffinePacking.nativeSignedBoundaryNeckPaidCoreControl
    (P : PhysicalAffinePacking u δ N) {τ m : ℕ → ℕ} (hτ : StrictMono τ)
    (hm : Tendsto m atTop atTop)
    (hPaidClosed : ∀ᶠ n in atTop, P.covered (m n) (τ n) ⊆ closedStrip)
    (hPaid : Tendsto (fun n ↦ P.coveredMass (m n) (τ n)) atTop (𝓝 P.physicalArea))
    {U : ℕ → Set R2} (hU : ∀ n, U n ⊆ closedStrip)
    (hResidual : Tendsto (fun n ↦ ∫ z in U n \ P.covered (m n) (τ n),
      continuationDensity D (u (P.subsequence (τ n))).map z) atTop (𝓝 0))
    (a : ℕ → ℝ) (top : Bool) (s : R2) :
    let B := LInv ∘ boundarySourceAffine top s
    NativeInteriorNeckPaidCoreControl
      (fun n ↦ selectedShiftedBubbleDensity u (P.subsequence ∘ τ) a n ∘ B)
      (fun n ↦ B ⁻¹' ((fun z : ℂ ↦ z + (a n : ℂ)) ⁻¹' (L ⁻¹' U n)))
      (fun k n ↦ B ⁻¹' ((fun z : ℂ ↦ z + (a n : ℂ)) ⁻¹' (L ⁻¹' P.covered k (τ n)))) := by
  exact (P.nativeShiftedInteriorNeckPaidCoreControl hτ hm hPaidClosed hPaid hU hResidual a)
    |>.pullback_measurePreserving
      (Complex.volume_preserving_equiv_real_prod.symm.comp (measurePreserving_boundarySourceAffine top s))
      (Complex.measurableEquivRealProd.symm.measurableEmbedding.comp (measurableEmbedding_boundarySourceAffine top s))

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.nativeSignedBoundaryNeckPaidCoreControl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.PhysicalAffinePacking.nativeSignedBoundaryNeckPaidCoreControl
