module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckAttachmentNative
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckResidualNative
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentResidualSubsequence

/-! The actual signed physical boundary neck either attaches exactly
or has a single cut-independent lower bound on an original charged
probe. The horizontal source term is removed before charging the probe. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable ContinuationCentralSmallEnergy
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8700000

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ,R2) I

theorem exists_native_boundary_attachment_or_uniform_charged_probe
    (hf : form.IsNondegenerate) (D : ContinuationData form)
    (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))
    {Ω : SmoothTwoForm IG (R2 × M)} (hω : Ω.IsSymplectic)
    (U : Opens (R2 × M))
    (hT : (U : Set (R2 × M)) ⊆ graphTameLocus Ω
      (SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D)))
    {j : N → R2 × M} (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j)
    (hLC : IsClosed (range j)) {e : R2 × M → W} (he : IsSmoothEmbedding IG 𝓘(ℝ,W) ∞ e)
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    (hUK : G.symm '' (A ×ˢ K) ⊆ U)
    (upper : Bool) {s : R2} (hs : s.2 = if upper then 1 else 0) (hsA : s ∈ A)
    {p : M} (hp : p ∈ K) (hpL : G.symm (s,p) ∈ range j) :
    let L := boundarySourceAffine upper s
    ∃ η > 0, ∃ δ > 0, ∀ {v : ℕ → R2 → M} {c : ℕ → ℂ} {ε ρ : ℕ → ℝ},
      Tendsto c atTop (𝓝 0) → (∀ i, 0 < ε i) → (∀ i, 0 < ρ i) →
      Tendsto ε atTop (𝓝 0) → Tendsto ρ atTop (𝓝 0) →
      Tendsto (fun i ↦ ε i / ρ i) atTop (𝓝 0) → (∀ i, (c i).im = 0) →
      ∀ {a b : ℝ}, 0 < a → 0 < b →
      (∀ᶠ i in atTop,
        let T := boundaryNeckHalfAnnulus (c i) (ε i*a/4) (4*(ρ i*b))
        ∃ V : Set R2, IsOpen V ∧ V ⊆ A ∧ ContMDiffOn IR I ∞ (v i) (closedStrip ∩ V) ∧
        MapsTo (v i) (closedStrip ∩ V) K ∧ T ⊆ ball (0 : ℂ) 1 ∧ MapsTo L T V ∧
        (∀ q ∈ openStrip ∩ V, LocalContinuationEquation D (v i) q) ∧
        (∀ q ∈ V, q.2 = s.2 → G.symm (q,v i q) ∈ range j) ∧
        IntegrableOn (localContinuationDensity D (v i) ∘ L) T) →
      (∀ᶠ i in atTop, ∀ r ∈ ({b,2*b} : Set ℝ), let z := L (c i + ((ρ i*r : ℝ) : ℂ));
        dist (e (G.symm (z,v i z))) (e (G.symm (s,p))) < η) →
      ∀ {parent child : ℝ → M} {q : M},
      MapsTo parent univ K → MapsTo child univ K → q ∈ K →
      Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 p) → Tendsto child atTop (𝓝 q) →
      (∀ t ∈ Ioo 0 (2*b/3), Tendsto (fun i ↦ v i (L (c i + ((ρ i*t : ℝ) : ℂ)))) atTop (𝓝 (parent t))) →
      (∀ R ≥ 2*a, Tendsto (fun i ↦ v i (L (c i + ((ε i*R : ℝ) : ℂ)))) atTop (𝓝 (child R))) →
      p = q ∨ ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ z : ℕ → ℂ,
        ∀ i, z i ∈ boundaryNeckHalfAnnulus (c (σ i)) (ε (σ i)*a/2) (2*(ρ (σ i)*b)) ∧
          δ ≤ ∫ w in boundaryNeckProbe (c (σ i)) (z i),localContinuationDensity D (v (σ i)) (L w) := by
  let L := boundarySourceAffine upper s
  obtain ⟨η₁,hη₁,θ,hθ,hAttach⟩ := exists_native_signed_boundary_neck_attachment hf D G hω U
    (fun x hx a ha ↦ hT hx a ha) hL hLC he.isEmbedding he.contMDiff hA hK hUK upper hs hsA hp hpL
  obtain ⟨η₂,hη₂,hRes'⟩ := exists_native_boundary_neck_small_area_or_charged_ball hf D G hω U hT
    hL hLC he hA hK hUK upper hs hsA hp hpL
  obtain ⟨δ,hδ,hRes⟩ := hRes' hθ
  refine ⟨min η₁ η₂,lt_min hη₁ hη₂,δ/2,half_pos hδ,?_⟩
  intro v c ε ρ hc hε hρ hε₀ hρ₀ hRatio hcR a b ha hb hWide hAnchor parent child q
    hPK hCK hq hParent hChild hOut hIn
  let S (i : ℕ) := boundaryNeckHalfAnnulus (c i) (ε i*a/2) (2*(ρ i*b))
  let T (i : ℕ) := boundaryNeckHalfAnnulus (c i) (ε i*a/4) (4*(ρ i*b))
  let f (i : ℕ) := localContinuationDensity D (v i) ∘ L
  let P (i : ℕ) := volume.real (S i) + (∫ z in S i,f i z) < θ
  have hST (i : ℕ) : S i ⊆ T i := fun z hz ↦
    ⟨hz.1,by linarith [hz.2.1,mul_pos (hε i) ha],by linarith [hz.2.2,mul_pos (hρ i) hb]⟩
  have hGeom : ∀ᶠ i in atTop, ε i*a/2 ≤ 2*(ρ i*b) := by
    have h : Tendsto (fun i ↦ (ε i/ρ i)*(a/2)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hRatio.mul_const (a/2)
    filter_upwards [h.eventually (gt_mem_nhds (show 0 < 2*b by positivity))] with i hi
    rw [show (ε i/ρ i)*(a/2) = (ε i*a/2)/ρ i by ring] at hi
    linarith [((div_lt_iff₀ (hρ i)).1 hi)]
  have hAlt : ∀ᶠ i in atTop,P i ∨
      ∃ z ∈ S i, δ ≤ volume.real (boundaryNeckProbe (c i) z) +
        (∫ w in boundaryNeckProbe (c i) z,f i w) := by
    filter_upwards [hWide,hGeom,hAnchor] with i hi hgi hai
    obtain ⟨V,hV,hVA,hv,hvK,hT1,hTV,hEq,hTr,hInt⟩ := hi
    have hT' : boundaryNeckHalfAnnulus (c i) ((ε i*a/2)/2) (2*(2*(ρ i*b))) = T i := by
      change _ = boundaryNeckHalfAnnulus (c i) (ε i*a/4) (4*(ρ i*b))
      rw [show (ε i*a/2)/2 = ε i*a/4 by ring,show 2*(2*(ρ i*b)) = 4*(ρ i*b) by ring]
    change T i ⊆ ball (0 : ℂ) 1 at hT1
    change MapsTo L (T i) V at hTV
    change IntegrableOn (f i) (T i) at hInt
    rw [← hT'] at hT1 hTV hInt
    have hAnc := (hai (2*b) (by simp)).trans_le (min_le_right _ _)
    rw [show ρ i*(2*b)=2*(ρ i*b) by ring] at hAnc
    exact hRes hV hVA hv hvK hEq hTr (hcR i) (div_pos (mul_pos (hε i) ha) (by norm_num))
      hgi hT1 hTV hInt hAnc
  by_cases hSmall : ∀ᶠ i in atTop, P i
  · left
    refine hAttach hc hε hρ hε₀ hρ₀ hRatio hcR ha hb ?_ ?_ hPK hCK hq hParent hChild hOut hIn
    · filter_upwards [hWide,hSmall] with i hi hi'
      obtain ⟨V,hV,hVA,hv,hvK,hT1,hTV,hEq,hTr,hInt⟩ := hi
      exact ⟨V,hV,hVA,hv,hvK,(hST i).trans hT1,hTV.mono_left (hST i),hEq,hTr,
        hInt.mono_set (hST i),hi'⟩
    · exact hAnchor.mono fun i hi ↦ (hi b (by simp)).trans_le (min_le_left _ _)
  · right
    have h0 : Tendsto (fun i ↦ 2*(ρ i*b)) atTop (𝓝 0) := by
      simpa only [zero_mul,mul_zero] using (hρ₀.mul_const b).const_mul 2
    obtain ⟨σ,hσ,z,hz⟩ := exists_native_boundary_neck_charge_subsequence h0 hδ
      (W := fun _ ↦ True) (Eventually.of_forall fun _ ↦ trivial) hAlt hSmall
    exact ⟨σ,hσ,z,fun i ↦ (hz i).2⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_native_boundary_attachment_or_uniform_charged_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_native_boundary_attachment_or_uniform_charged_probe
