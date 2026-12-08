module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckAttachmentNative
public import JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingCylindrical

/-! Native cylindrical boundary attachment with the graph form, Lagrangian
label and tame neighborhood proved from the genuine cylindrical gauge. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable ContinuationCentralSmallEnergy JainFirst.Pairwise.GraphTrace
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

/-- The original source-preserving cylindrical gauge supplies the
homogeneous graph and its actual product Lagrangian label. The client
does not supply a graph form, compact graph carrier or tame open set. -/
theorem exists_cylindrical_signed_boundary_neck_attachment
    (hω : form.IsSymplectic) (D : ContinuationData form)
    (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))
    (hFirst : ∀ x : R2 × M, (G x).1 = x.1)
    (hHoriz : ∀ (q : R2 × M) (a : TangentSpace IG q),
      (SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hω.isNondegenerate D) q a).1 =
        (-a.1.2,a.1.1))
    (hVert : ∀ (q : R2 × M) (a : TangentSpace I q.2), a ≠ 0 →
      (0 : ℝ) < form.eval₂ q.2 a
        ((SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hω.isNondegenerate D) q (0,a)).2))
    {j : N → M} (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j)
    (hLC : IsClosed (range j)) {e : R2 × M → W} (he : IsEmbedding e)
    (heS : ContMDiff IG 𝓘(ℝ,W) ∞ e)
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    (upper : Bool) {s : R2} (hs : s.2 = if upper then 1 else 0) (hsA : s ∈ A)
    {p : M} (hp : p ∈ K) (hpL : (G.symm (s,p)).2 ∈ range j) :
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
        (∀ q ∈ V, q.2 = s.2 → (G.symm (q,v i q)).2 ∈ range j) ∧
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
  let J := SmoothAlmostComplexStructure.pullback G (continuationPhysicalGraphACS hω.isNondegenerate D)
  let Kg := G.symm '' (A ×ˢ K)
  have hKg : IsCompact Kg := (hA.prod hK).image G.symm.contMDiff.continuous
  obtain ⟨C,hC,U,hKU,hTU⟩ := exists_tame_open_neighborhood_of_confined_graph form J hHoriz hVert hKg
  let Ω := (graphPlaneForm C hC.ne').prod form
  have hΩ : Ω.IsSymplectic := (SymplecticForm.isSymplectic_constSmooth _).prod hω
  let jG := Prod.map (graphBoundaryLine s.2) j
  have hLG : hΩ.isNondegenerate.IsLagrangianEmbedding (𝓘(ℝ).prod I') jG :=
    graphProductLabel_isLagrangian C hC.ne' s.2 hω.isNondegenerate hL
  have hCG : IsClosed (range jG) := graphProductLabel_closed s.2 hLC
  have hTr (z : R2) (hz : z.2 = s.2) (x : M) (hx : (G.symm (z,x)).2 ∈ range j) :
      G.symm (z,x) ∈ range jG := by
    rw [show range jG = {a : R2 | a.2 = s.2} ×ˢ range j from graphProductLabel_range s.2 j]
    have h := (hFirst (G.symm (z,x))).symm.trans (congrArg Prod.fst (G.apply_symm_apply (z,x)))
    exact ⟨(congrArg Prod.snd h).trans hz,hx⟩
  obtain ⟨η,hη,θ,hθ,hMatch⟩ := exists_native_signed_boundary_neck_attachment
    hω.isNondegenerate D G hΩ U (fun q hq a ha ↦ hTU q hq a ha) hLG hCG he heS hA hK hKU
    upper hs hsA hp (hTr s rfl p hpL)
  refine ⟨η,hη,θ,hθ,?_⟩
  intro v c ε ρ hc hε hρ hε₀ hρ₀ hRatio hcReal a b ha hb hPadded hAnchor
    parent child q hPK hCK hq hParent hChild hOut hIn
  refine hMatch hc hε hρ hε₀ hρ₀ hRatio hcReal ha hb ?_ hAnchor hPK hCK hq hParent hChild hOut hIn
  filter_upwards [hPadded] with i hi
  obtain ⟨V,hV,hVA,hv,hvK,hTV,hTL,hEq,hTrace,hInt,hMass⟩ := hi
  exact ⟨V,hV,hVA,hv,hvK,hTV,hTL,hEq,
    fun z hz hz' ↦ hTr z hz' (v i z) (hTrace z hz hz'),hInt,hMass⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_cylindrical_signed_boundary_neck_attachment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_cylindrical_signed_boundary_neck_attachment
