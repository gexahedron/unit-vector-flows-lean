module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckAttachmentLocalization
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckAttachmentLimit

/-! Chart-free matching of physical attaching values on a bounded-energy
closed half-annulus. The original compatible boundary chart is obtained
from the genuine Lagrangian label; no neck image or limiting value is
assumed to lie in it. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "IC" => 𝓘(ℝ, ℂ)
local notation "HP" => boundaryHalfPlane

/-- Metric compact confinement, small area on a padded half-annulus,
and one retained near outer anchor imply exact agreement of the original
and rescaled boundary values. Works with a parent at an independent
shrinking scale; no area-times-logarithmic-length bound is needed. -/
theorem exists_boundary_neck_attachment_of_compact_padded_area
    (hω : form.IsSymplectic) (hJ : form.Tames J)
    {j : N → M} (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j)
    (hLC : IsClosed (range j)) {e : M → W} (he : IsEmbedding e)
    (heS : ContMDiff I 𝓘(ℝ,W) ∞ e) {K : Set M} (hK : IsCompact K)
    (p : N) :
    ∃ η > 0, ∃ θ > 0, ∀ {u : ℕ → ℂ → M} {c : ℕ → ℂ} {ε ρ : ℕ → ℝ},
      (∀ i, 0 < ε i) → (∀ i, 0 < ρ i) → Tendsto (fun i ↦ ε i / ρ i) atTop (𝓝 0) →
      (∀ i, (c i).im = 0) → ∀ {a b : ℝ}, 0 < a → 0 < b →
      (∀ᶠ i in atTop, ∃ O : Set ℂ, IsOpen O ∧ ContMDiffOn IC I 3 (u i) (HP ∩ O) ∧
        boundaryNeckHalfAnnulus (c i) (ε i*a/2) (2*(ρ i*b)) ⊆ O ∧ MapsTo (u i) (HP ∩ O) K ∧
        (∀ z ∈ O, z.im = 0 → u i z ∈ range j) ∧
        (∀ z ∈ HP ∩ O, mfderivWithin IC I (u i) HP z Complex.I =
          J (u i z) (mfderivWithin IC I (u i) HP z (1 : ℂ))) ∧
        (∫ z in boundaryNeckHalfAnnulus (c i) (ε i*a/2) (2*(ρ i*b)),
          boundaryAreaDensity form (u i) HP z) < θ) →
      (∀ᶠ i in atTop, dist (e (u i (c i + ((ρ i*b : ℝ) : ℂ)))) (e (j p)) < η) →
      ∀ {parent child : ℝ → M} {q : M},
      Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 (j p)) → Tendsto child atTop (𝓝 q) →
      (∀ t ∈ Ioo 0 (2*b/3), Tendsto (fun i ↦ u i (c i + ((ρ i*t : ℝ) : ℂ))) atTop (𝓝 (parent t))) →
      (∀ R ≥ 2*a, Tendsto (fun i ↦ u i (c i + ((ε i*R : ℝ) : ℂ))) atTop (𝓝 (child R))) →
      j p = q := by
  obtain ⟨ψ,r,hp,hp0,hr,hB,hPlane,hStd,hTame,_⟩ :=
    exists_neck_adapted_boundary_chart hω.isNondegenerate hJ hL p
  let Kc := closedBall (0 : BoundaryCoordinates (Module.finrank ℝ F)) r
  have hKc : IsCompact Kc := isCompact_closedBall _ _
  have hpN : Kc ∈ 𝓝 (ψ (j p)) := by rw [hp0]; exact closedBall_mem_nhds _ hr
  obtain ⟨η,hη,θ,hθ,hLocal⟩ := exists_boundary_neck_chart_localization hω hJ hL hLC he heS hK
    ψ hPlane hKc hB hStd hTame hp hpN
  obtain ⟨δ,hδ,hMatch⟩ := exists_boundary_attachment_of_chart_confined_neck hJ ψ hKc hB hStd hTame
  refine ⟨η,hη,min θ δ,lt_min hθ hδ,?_⟩
  intro u c ε ρ hε hρ hRatio hc a b ha hb hPadded hAnchor parent child q hParent hChild hOut hIn
  have hModulus : ∀ᶠ i in atTop, a*ε i ≤ ρ i*b := by
    have ht : Tendsto (fun i ↦ (ε i/ρ i)*a) atTop (𝓝 0) := by
      simpa only [zero_mul] using hRatio.mul_const a
    filter_upwards [ht.eventually (Iio_mem_nhds hb)] with i hi
    rw [show (ε i/ρ i)*a = (a*ε i)/ρ i by ring] at hi
    simpa only [mul_comm b (ρ i)] using ((div_lt_iff₀ (hρ i)).1 hi).le
  refine hMatch ha hb hε hρ hRatio hc ?_ hParent hChild hOut hIn
  filter_upwards [hPadded,hAnchor,hModulus] with i hi hA hab
  obtain ⟨O,hO,hu,hWide,huK,hTrace,hCR,hMass⟩ := hi
  let S := boundaryNeckHalfAnnulus (c i) (a*ε i) (ρ i*b)
  let T := boundaryNeckHalfAnnulus (c i) (ε i*a/2) (2*(ρ i*b))
  have hST : S ⊆ T := fun _ hz ↦ ⟨hz.1,by nlinarith [hz.2.1,mul_pos (hε i) ha],
    by linarith [hz.2.2,mul_pos (hρ i) hb]⟩
  have hTΩ : T ⊆ HP ∩ O := fun _ hz ↦ ⟨hz.1,hWide hz⟩
  have hSΩ := hST.trans hTΩ
  have hTc : IsCompact T := boundaryNeckHalfAnnulus_isCompact _ _ _
  have hInt := boundary_neck_integrable_area (form := form) hO hu hTc hTΩ
  have hNonneg (z : ℂ) (hz : z ∈ T) : 0 ≤ boundaryAreaDensity form (u i) HP z :=
    boundary_neck_area_nonneg hJ (hCR z (hTΩ hz))
  have hWide' : boundaryNeckHalfAnnulus (c i) ((a*ε i)/2) (2*(ρ i*b)) ⊆ O := by
    simpa only [mul_comm a (ε i)] using hWide
  have hMass' : (∫ z in boundaryNeckHalfAnnulus (c i) ((a*ε i)/2) (2*(ρ i*b)),
      boundaryAreaDensity form (u i) HP z) < θ := by
    simpa only [mul_comm a (ε i)] using hMass.trans_le (min_le_left _ _)
  obtain ⟨hMap,hCK⟩ := hLocal hO hu hCR hTrace huK (hc i) (mul_pos ha (hε i)) hab hWide' hA hMass'
  have hRel : IsOpen ((HP ∩ O).domRestrict (u i) ⁻¹' ψ.source) :=
    ψ.open_source.preimage (continuousOn_iff_continuous_domRestrict.1 hu.continuousOn)
  obtain ⟨V,hV,hVeq⟩ := isOpen_induced_iff.1 hRel
  let O' := O ∩ V
  have hO' : IsOpen O' := hO.inter hV
  have hV' (z : ℂ) (hz : z ∈ HP ∩ O) : z ∈ V ↔ u i z ∈ ψ.source := by
    change (⟨z,hz⟩ : ↥(HP ∩ O)) ∈ Subtype.val ⁻¹' V ↔ _
    rw [hVeq]
    rfl
  have hOincl : HP ∩ O' ⊆ HP ∩ O := fun _ hz ↦ ⟨hz.1,hz.2.1⟩
  have hMap' : MapsTo (u i) (HP ∩ O') ψ.source := fun z hz ↦ (hV' z (hOincl hz)).1 hz.2.2
  have hAnn' : S ⊆ O' := fun z hz ↦ ⟨(hSΩ hz).2,(hV' z (hSΩ hz)).2 (hMap hz)⟩
  have hTrace' (z : ℂ) (hz : z ∈ O') (him : z.im = 0) : ψ (u i z) ∈ boundaryPlane _ :=
    (hPlane.apply_mem_iff (hMap' ⟨him.ge,hz⟩)).2 (hTrace z hz.1 him)
  have hMassS := setIntegral_mono_set hInt (ae_restrict_of_forall_mem hTc.measurableSet hNonneg) hST.eventuallySubset
  exact ⟨O',hO',hu.mono hOincl,hMap',hAnn',hCK,hTrace',
    (fun z hz ↦ hCR z (hOincl hz)),hMassS.trans_lt (hMass.trans_le (min_le_right _ _))⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_boundary_neck_attachment_of_compact_padded_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_boundary_neck_attachment_of_compact_padded_area
