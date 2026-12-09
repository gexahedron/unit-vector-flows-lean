module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckAttachmentSignedData
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckAttachmentOpen

/-! The paper's physical attachment values agree at a neck on either
original strip edge. No replacement by a zero Hamiltonian or different
trace is made: use the actual selected gauge, its graph structure and
its true label, then undo that same gauge at the retained base point. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable ContinuationCentralSmallEnergy
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7800000

variable {E H M F H' N W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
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

/-- The local comparison is stated in the original physical coordinates
and measured in their original area density, plus the literal source
area. The graph is only the proof device; both returned attaching values
belong to the original target. -/
theorem exists_native_signed_boundary_neck_attachment
    (hf : form.IsNondegenerate) (D : ContinuationData form)
    (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))
    {Ω : SmoothTwoForm IG (R2 × M)} (hω : Ω.IsSymplectic)
    (U : Opens (R2 × M))
    (hT : ∀ x ∈ U, ∀ a ≠ 0, 0 < Ω.eval₂ x a
      (SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D) x a))
    {j : N → R2 × M} (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j)
    (hLC : IsClosed (range j)) {e : R2 × M → W} (he : IsEmbedding e)
    (heS : ContMDiff IG 𝓘(ℝ,W) ∞ e)
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    (hUK : G.symm '' (A ×ˢ K) ⊆ U)
    (upper : Bool) {s : R2} (hs : s.2 = if upper then 1 else 0) (hsA : s ∈ A)
    {p : M} (hp : p ∈ K) (hpL : G.symm (s,p) ∈ range j) :
    let L := boundarySourceAffine upper s
    ∃ η > 0, ∃ θ > 0, ∀ {v : ℕ → R2 → M} {c : ℕ → ℂ} {ε ρ : ℕ → ℝ},
      Tendsto c atTop (𝓝 0) → (∀ i, 0 < ε i) → (∀ i, 0 < ρ i) →
      Tendsto ε atTop (𝓝 0) → Tendsto ρ atTop (𝓝 0) →
      Tendsto (fun i ↦ ε i / ρ i) atTop (𝓝 0) → (∀ i, (c i).im = 0) →
      ∀ {a b : ℝ}, 0 < a → 0 < b →
      (∀ᶠ i in atTop,
        let T := boundaryNeckHalfAnnulus (c i) (ε i*a/2) (2*(ρ i*b))
        ∃ V : Set R2, IsOpen V ∧ V ⊆ A ∧ ContMDiffOn IR I ∞ (v i) (closedStrip ∩ V) ∧
        MapsTo (v i) (closedStrip ∩ V) K ∧ T ⊆ ball (0 : ℂ) 1 ∧ MapsTo L T V ∧
        (∀ q ∈ openStrip ∩ V, LocalContinuationEquation D (v i) q) ∧
        (∀ q ∈ V, q.2 = s.2 → G.symm (q,v i q) ∈ range j) ∧
        IntegrableOn (localContinuationDensity D (v i) ∘ L) T ∧
        volume.real T + (∫ z in T,localContinuationDensity D (v i) (L z)) < θ) →
      (∀ᶠ i in atTop, let z := L (c i + ((ρ i*b : ℝ) : ℂ));
        dist (e (G.symm (z,v i z))) (e (G.symm (s,p))) < η) →
      ∀ {parent child : ℝ → M} {q : M},
      MapsTo parent univ K → MapsTo child univ K → q ∈ K →
      Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 p) → Tendsto child atTop (𝓝 q) →
      (∀ t ∈ Ioo 0 (2*b/3), Tendsto (fun i ↦ v i (L (c i + ((ρ i*t : ℝ) : ℂ)))) atTop (𝓝 (parent t))) →
      (∀ R ≥ 2*a, Tendsto (fun i ↦ v i (L (c i + ((ε i*R : ℝ) : ℂ)))) atTop (𝓝 (child R))) →
      p = q := by
  let L := boundarySourceAffine upper s
  let J := SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hf D)
  let Kg := G.symm '' (A ×ˢ K)
  have hKg : IsCompact Kg := (hA.prod hK).image G.symm.contMDiff.continuous
  let P : M → R2 × M := fun x ↦ G.symm (s,x)
  have hP : MapsTo P K Kg := fun x hx ↦ ⟨(s,x),⟨hsA,hx⟩,rfl⟩
  have hPc : Continuous P := G.symm.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨η,hη,θ,hθ,hMatch⟩ := exists_open_graph_boundary_neck_attachment
    (J := J) hω U hT hL hLC he heS hKg hUK (hP hp) hpL
  obtain ⟨C,hC,hSigned⟩ := exists_signed_gauged_boundary_neck_data hf D G Ω hA hK upper hs
  refine ⟨η,hη,θ/C,div_pos hθ hC,?_⟩
  intro v c ε ρ hc hε hρ hε₀ hρ₀ hRatio hcReal a b ha hb hPadded hAnchor parent child q
    hPK hCK hq hParent hChild hOut hIn
  let u (i : ℕ) : ℂ → R2 × M := (fun z ↦ G.symm (z,v i z)) ∘ L
  have hPadded' : ∀ᶠ i in atTop, ∃ O : Set ℂ, IsOpen O ∧ O ⊆ {z | z.im < 1} ∧
      ContMDiffOn 𝓘(ℝ,ℂ) IG ∞ (u i) (boundaryHalfPlane ∩ O) ∧
      boundaryNeckHalfAnnulus (c i) (ε i*a/2) (2*(ρ i*b)) ⊆ O ∧
      MapsTo (u i) (boundaryHalfPlane ∩ O) Kg ∧
      (∀ z ∈ O, z.im = 0 → u i z ∈ range j) ∧
      (∀ z ∈ O, 0 < z.im → mfderiv 𝓘(ℝ,ℂ) IG (u i) z Complex.I =
        J (u i z) (mfderiv 𝓘(ℝ,ℂ) IG (u i) z (1 : ℂ))) ∧
      (∫ z in boundaryNeckHalfAnnulus (c i) (ε i*a/2) (2*(ρ i*b)),
        boundaryAreaDensity Ω (u i) boundaryHalfPlane z) < θ := by
    filter_upwards [hPadded] with i hi
    obtain ⟨V,hV,hVA,hv,hvK,hTV,hTL,hEq,hTrace,hInt,hMass⟩ := hi
    let O := ball (0 : ℂ) 1 ∩ L ⁻¹' V
    have hTO : boundaryNeckHalfAnnulus (c i) (ε i*a/2) (2*(ρ i*b)) ⊆ O :=
      fun z hz ↦ ⟨hTV hz,hTL hz⟩
    obtain ⟨hO,hO1,hMap,hSmooth,hCR,hArea⟩ := hSigned hV hv hEq hvK hVA hTO hInt
    refine ⟨O,hO,hO1,hSmooth,hTO,?_,?_,hCR,?_⟩
    · intro z hz
      exact ⟨(L z,v i (L z)),⟨hVA (hMap hz).2,hvK (hMap hz)⟩,rfl⟩
    · intro z hz him
      exact hTrace _ hz.2 (boundarySourceAffine_trace upper s him)
    · exact hArea.trans_lt (by
        have h := (lt_div_iff₀ hC).1 hMass
        simpa only [mul_comm C] using h)
  have hCuts {lScale : ℕ → ℝ} (hlScale : Tendsto lScale atTop (𝓝 0)) (r : ℝ) :
      Tendsto (fun i ↦ L (c i + ((lScale i*r : ℝ) : ℂ))) atTop (𝓝 s) := by
    have h0 : Tendsto (fun i ↦ lScale i*r) atTop (𝓝 0) := by simpa only [zero_mul] using hlScale.mul_const r
    have h' : Tendsto (fun i ↦ ((lScale i*r : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa only [Complex.ofReal_zero,Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp h0
    have h'' : Tendsto (fun i ↦ c i + ((lScale i*r : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa only [add_zero] using hc.add h'
    simpa only [boundarySourceAffine_zero,Function.comp_def,L] using
      (boundarySourceAffine_smooth upper s).continuous.continuousAt.tendsto.comp h''
  have hOut' (t : ℝ) (ht : t ∈ Ioo 0 (2*b/3)) :
      Tendsto (fun i ↦ u i (c i + ((ρ i*t : ℝ) : ℂ))) atTop (𝓝 (P (parent t))) :=
    G.symm.contMDiff.continuous.continuousAt.tendsto.comp ((hCuts hρ₀ t).prodMk_nhds (hOut t ht))
  have hIn' (R : ℝ) (hR : 2*a ≤ R) :
      Tendsto (fun i ↦ u i (c i + ((ε i*R : ℝ) : ℂ))) atTop (𝓝 (P (child R))) :=
    G.symm.contMDiff.continuous.continuousAt.tendsto.comp ((hCuts hε₀ R).prodMk_nhds (hIn R hR))
  have hPQ : P p = P q := hMatch hε hρ hRatio hcReal ha hb hPadded' hAnchor
    (hP.comp hPK) (hP.comp hCK) (hP hq)
    (hPc.continuousAt.tendsto.comp hParent) (hPc.continuousAt.tendsto.comp hChild) hOut' hIn'
  exact congrArg Prod.snd (G.symm.injective hPQ)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_native_signed_boundary_neck_attachment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_native_signed_boundary_neck_attachment
