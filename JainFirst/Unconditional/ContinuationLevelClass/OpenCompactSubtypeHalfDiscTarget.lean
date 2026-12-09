module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalSmallAreaBoundaryHalfDiscWholeMark
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.OpenGraphLabels

/-! Restrict the actual labelled target to its compact confining tame
open chart. This is a target-side theorem only; it does not construct
or alter the original graph map or its native source trace. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open ContinuationBubbles ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

local notation "IC" => 𝓘(ℝ,ℂ)
local notation "HP" => boundaryHalfPlane

theorem exists_compact_open_subtype_half_disc_mark_control
    {E H M F H' N W : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {Ω : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
    (hω : Ω.IsSymplectic) (U : Opens M)
    (hT : ∀ x ∈ U, ∀ v ≠ 0, 0 < Ω.eval₂ x v (J x v))
    {j : N → M} (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j)
    (hLC : IsClosed (range j)) {e : M → W} (he : IsEmbedding e)
    (heS : ContMDiff I 𝓘(ℝ,W) ∞ e)
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U) {p : M} (hp : p ∈ K)
    {V : Set M} (hV : V ∈ 𝓝 p) :
    let ΩU : SmoothTwoForm I U := SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val Ω
    let JU := restrictGraphStructure J U
    ∃ margin > (0:ℝ), ∃ θ > (0:ℝ),
      ∀ {f : ℂ → U} {O : Set ℂ}, IsOpen O → ContMDiffOn IC I 3 f (HP ∩ O) →
        (∀ z ∈ HP ∩ O, mfderivWithin IC I f HP z Complex.I =
          JU (f z) (mfderivWithin IC I f HP z (1:ℂ))) →
        (∀ z ∈ O, z.im = 0 → (f z : M) ∈ range j) →
        MapsTo (Subtype.val ∘ f) (HP ∩ O) K →
        ∀ {c a : ℂ} {r : ℝ}, 0 < r → HP ∩ closedBall c r ⊆ O →
          a ∈ HP ∩ ball c (r/2) → dist (e (f a : M)) (e p) < margin →
          (∫ z in HP ∩ closedBall c r,boundaryAreaDensity ΩU f HP z) < θ →
          MapsTo (Subtype.val ∘ f) (HP ∩ ball c (r/2)) V := by
  dsimp only
  let base : U := ⟨p,hKU hp⟩
  let eU : U → W := e ∘ Subtype.val
  let KU : Set U := Subtype.val ⁻¹' K
  let jU := openGraphLabel U hL.isImmersion.contMDiff.continuous
  have hRange : range jU = (Subtype.val : U → M) ⁻¹' range j := openGraphLabel_range ..
  have heU : IsEmbedding eU := he.comp IsEmbedding.subtypeVal
  have hK' : IsCompact KU := by
    apply IsEmbedding.subtypeVal.isCompact_iff.2
    have hImg : (Subtype.val : U → M) '' KU = K := by
      ext z
      constructor
      · rintro ⟨z',hz',rfl⟩
        exact hz'
      · intro hz
        exact ⟨⟨z,hKU hz⟩,hz,rfl⟩
    rw [hImg]
    exact hK
  have hV' : (Subtype.val : U → M) ⁻¹' V ∈ 𝓝 base :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hV
  obtain ⟨margin,hmargin,θ,hθ,hMark⟩ := exists_original_small_area_half_disc_whole_mark_control
    (J := restrictGraphStructure J U) (hω.mpullback_subtype_val U) (restrictGraphStructure_tame U hT)
    (openGraphLabel_isLagrangian U hω.isNondegenerate hL)
    (openGraphLabel_closed U hL.isImmersion.contMDiff.continuous hLC)
    heU (heS.comp contMDiff_subtype_val) hK' hV'
  refine ⟨margin,hmargin,θ,hθ,?_⟩
  intro f O hO hf hCR hTrace hConf c a r hr hD ha hNear hSmall
  have hTr (z : ℂ) (hz : z ∈ O) (hIm : z.im = 0) : f z ∈ range jU := by
    rw [hRange]
    exact hTrace z hz hIm
  exact hMark hO hf hCR hTr hConf hr hD ha hNear hSmall

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.exists_compact_open_subtype_half_disc_mark_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.exists_compact_open_subtype_half_disc_mark_control
