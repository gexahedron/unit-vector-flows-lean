module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassPaid
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassCommon
import all JainFirst.Unconditional.ContinuationBubbles.DescendantNeckFiniteRefinement

/-! A finite family of clean signed half-plane lenses is read on one
strict original subsequence. Old occupied points keep their paid mass,
and the ghost values retain the literal common real-edge boundary. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable ContinuationCentralSmallEnergy StripCompactness StableExtraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9500000

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ,R2) I
local notation "HP" => boundaryHalfPlane

theorem exists_common_native_signed_boundary_paid_lens_values
    {ι : Type} [Fintype ι] {origin : ℕ → ℕ} (hOrigin : StrictMono origin)
    (hf : form.IsNondegenerate) (D : ContinuationData form)
    (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))
    {Ω : SmoothTwoForm IG (R2 × M)} (hω : Ω.IsSymplectic) (U : Opens (R2 × M))
    (hT : (U : Set (R2 × M)) ⊆ graphTameLocus Ω
      (SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D)))
    {j : N → R2 × M} (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j)
    (hLC : IsClosed (range j)) {e : R2 × M → W} (he : IsSmoothEmbedding IG 𝓘(ℝ,W) ∞ e)
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    (hUK : G.symm '' (A ×ˢ K) ⊆ U)
    (upper : Bool) {s : R2} (hs : s.2 = if upper then 1 else 0) (hsA : s ∈ A) {p : M} (hp : p ∈ K)
    {v : ℕ → R2 → M} {V : ℕ → Set R2} (hV : ∀ n, IsOpen (V n))
    (hVA : ∀ n, V n ⊆ A) (hv : ∀ n, ContMDiffOn IR I ∞ (v n) (closedStrip ∩ V n))
    (hvK : ∀ n, MapsTo (v n) (closedStrip ∩ V n) K)
    (hEq : ∀ n z, z ∈ openStrip ∩ V n → LocalContinuationEquation D (v n) z)
    (hTrace : ∀ n z, z ∈ V n → z.2 = s.2 → G.symm (z,v n z) ∈ range j)
    {c : ι → ℕ → ℂ} (hc : ∀ i, Tendsto (c i) atTop (𝓝 0)) (hcR : ∀ i n, (c i n).im = 0)
    {d : ι → ℕ → ℝ} (hd : ∀ i n, 0 < d i n) (hd₀ : ∀ i, Tendsto (d i) atTop (𝓝 0))
    (F₀ : ι → Finset ℂ) {g : ℕ → ℂ → ℝ} (hg : ∀ n, Integrable (g n)) (hg₀ : ∀ n z, 0 ≤ g n z)
    (hRead : ∀ n z, boundarySourceAffine upper s z ∈ openStrip ∩ V n →
      g n z = localContinuationDensity D (v n) (boundarySourceAffine upper s z))
    {allowed : ℕ → Set ℂ} {core : ℕ → ℕ → Set ℂ}
    (hPaid : NativeInteriorNeckPaidCoreControl g allowed core) :
    let B := boundarySourceAffine upper s
    (∀ i T, IsCompact T → T ⊆ HP \ (↑(F₀ i) : Set ℂ) →
      ∀ᶠ n in atTop, MapsTo (planeRescale (c i n) (d i n)) T (ball 0 1 ∩ B ⁻¹' V n)) →
    (∀ i T, IsCompact T → T ⊆ HP \ (↑(F₀ i) : Set ℂ) →
      (∀ᶠ n in atTop, StripCompactness.affineFootprint (c i n) (d i n) T ⊆ allowed n) ∧
      (∀ k, ∀ᶠ n in atTop, Disjoint (StripCompactness.affineFootprint (c i n) (d i n) T) (core k n))) →
    ∃ (τ : ℕ → ℕ) (q : ι → M), StrictMono τ ∧ StrictMono (origin ∘ τ) ∧
      (∀ i, q i ∈ K ∧ G.symm (s,q i) ∈ range j) ∧
      ∀ i z, z ∈ HP \ (↑(F₀ i) : Set ℂ) →
        Tendsto (fun n ↦ v (τ n) (B (planeRescale (c i (τ n)) (d i (τ n)) z))) atTop (𝓝 (q i)) := by
  classical
  dsimp only
  intro hEx hClean
  let B := boundarySourceAffine upper s
  let P (i : ι) (ψ : ℕ → ℕ) : Prop := ∃ q : M, (q ∈ K ∧ G.symm (s,q) ∈ range j) ∧
    ∀ z ∈ HP \ (↑(F₀ i) : Set ℂ),
      Tendsto (fun n ↦ v (ψ n) (B (planeRescale (c i (ψ n)) (d i (ψ n)) z))) atTop (𝓝 q)
  have hStep (i : ι) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
      ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ P i (ψ ∘ ψ') := by
    obtain ⟨_,_,R,_,_,hXR⟩ := finite_old_lens_clean_positive_real_rays (F₀ i)
    have hVoid (T : Set ℂ) (hT : IsCompact T) (hF : T ⊆ HP \ (↑(F₀ i) : Set ℂ)) :=
      hPaid.tendsto_test_zero hg₀ (hClean i T hT hF).1 (hClean i T hT hF).2
    obtain ⟨ψ',q,hψ',hq,hqL,hVal⟩ :=
      exists_common_native_signed_boundary_neck_bypass_value hf D G hω U hT hL hLC he
        hA hK hUK upper hs hsA hp (v := v ∘ ψ) (V := V ∘ ψ) (fun n ↦ hV (ψ n))
        (fun n ↦ hVA (ψ n)) (fun n ↦ hv (ψ n)) (fun n ↦ hvK (ψ n))
        (fun n ↦ hEq (ψ n)) (fun n ↦ hTrace (ψ n))
        (c := c i ∘ ψ) ((hc i).comp hψ.tendsto_atTop) (fun n ↦ hcR i (ψ n))
        (d := d i ∘ ψ) (fun n ↦ hd i (ψ n)) ((hd₀ i).comp hψ.tendsto_atTop)
        (F₀ i) (x := (R:ℂ)) ⟨(Complex.ofReal_im R).ge,hXR R le_rfl⟩ (Complex.ofReal_im R)
        (g := g ∘ ψ) (fun n ↦ hg (ψ n)) (fun n ↦ hRead (ψ n))
        (fun T hT hTF ↦ hψ.tendsto_atTop.eventually (hEx i T hT hTF))
        (fun T hT hTF ↦ (hVoid T hT hTF).comp hψ.tendsto_atTop)
    exact ⟨ψ',hψ',q,⟨hq,hqL⟩,hVal⟩
  obtain ⟨τ,hτ,hAll⟩ := simultaneous_strict_refinement (s := (Finset.univ : Finset ι)) (P := P)
    (fun i _ ψ hψ ↦ hStep i ψ hψ) (fun i _ ψ ψ' hψ' h ↦ by
      obtain ⟨q,hq,hVal⟩ := h
      exact ⟨q,hq,fun z hz ↦ (hVal z hz).comp hψ'.tendsto_atTop⟩)
  choose q hq hVal using fun i ↦ hAll i (Finset.mem_univ i)
  exact ⟨τ,q,hτ,hOrigin.comp hτ,hq,fun i z hz ↦ hVal i z hz⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_common_native_signed_boundary_paid_lens_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_common_native_signed_boundary_paid_lens_values
