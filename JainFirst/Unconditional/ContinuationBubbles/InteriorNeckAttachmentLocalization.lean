module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentShell
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! Compact-confined maps do not have to be assumed to remain in one
Darboux chart. Small padded annular area and one outer anchor force this. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Real Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000

variable {E H M W V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "IC" => 𝓘(ℝ, ℂ)

/-- One actual outer anchor and small area on a padded annulus force
confinement of the entire inner annulus in the same compact Darboux
chart, without assuming common chart image or control of total length. -/
theorem exists_interior_neck_darboux_localization
    (hJ : form.Tames J) {e : M → W} (he : IsEmbedding e)
    (heS : ContMDiff I 𝓘(ℝ,W) ∞ e) {K : Set M} (hK : IsCompact K)
    (ψ : PartialDiffeomorph I 𝓘(ℝ,V) M V ∞)
    (ω₀ : SymplecticForm V) (J₀ : AlmostComplexStructure V)
    (hg : ∀ v w, ω₀ v (J₀ w) = inner ℝ v w)
    (hDarboux : ∀ y ∈ ψ.target, ∀ v w, boundaryChartForm form ψ y ![v,w] = ω₀ v w)
    {Kc : Set V} (hKc : IsCompact Kc) (hKW : Kc ⊆ ψ.target)
    {p : M} (hp : p ∈ ψ.source) (hpN : Kc ∈ 𝓝 (ψ p)) :
    ∃ η > 0, ∃ θ > 0, ∀ {u : ℂ → M} {Ω : Set ℂ}, IsOpen Ω →
      ContMDiffOn IC I 3 u Ω →
      (∀ z ∈ Ω, mfderiv IC I u z Complex.I = J (u z) (mfderiv IC I u z (1 : ℂ))) →
      MapsTo u Ω K → ∀ {z₀ : ℂ} {a b : ℝ}, 0 < a → a ≤ b →
      interiorNeckAnnulus z₀ (a/2) (2*b) ⊆ Ω →
      dist (e (u (z₀ + (b : ℂ)))) (e p) < η →
      (∫ z in interiorNeckAnnulus z₀ (a/2) (2*b), boundaryAreaDensity form u univ z) < θ →
      MapsTo u (interiorNeckAnnulus z₀ a b) ψ.source ∧
      MapsTo (ψ ∘ u) (interiorNeckAnnulus z₀ a b) Kc := by
  have hpCont : ContinuousAt ψ p := ψ.contMDiffOn.continuousOn.continuousAt (ψ.open_source.mem_nhds hp)
  have hN : ψ.source ∩ ψ ⁻¹' Kc ∈ 𝓝 p :=
    inter_mem (ψ.open_source.mem_nhds hp) (hpCont.preimage_mem_nhds hpN)
  rw [he.isInducing.nhds_eq_comap p] at hN
  obtain ⟨B,hB,hNB⟩ := Filter.mem_comap.mp hN
  obtain ⟨R,hR,hBR⟩ := Metric.mem_nhds_iff.1 hB
  have hChart (q : M) (hq : e q ∈ ball (e p) R) : q ∈ ψ.source ∧ ψ q ∈ Kc := hNB (hBR hq)
  let η := R / 20
  have hη : 0 < η := by dsimp [η]; positivity
  have hηR : 10*η < R := by dsimp [η]; linarith
  obtain ⟨δ₁,hδ₁,hShell⟩ := exists_interior_neck_shell_oscillation hJ he heS hK hη
  obtain ⟨δ₂,hδ₂,C,hC,γ,hγ,hOsc⟩ := exists_interior_darboux_neck_estimate hJ ψ ω₀ J₀ hg hDarboux hKc hKW
  have hReadback : UniformContinuousOn (e ∘ ψ.symm) Kc := hKc.uniformContinuousOn_of_continuous
    (he.continuous.comp_continuousOn (ψ.symm.contMDiffOn.continuousOn.mono hKW))
  obtain ⟨κ,hκ,hBack⟩ := Metric.uniformContinuousOn_iff.1 hReadback η hη
  let θ := min δ₁ (min δ₂ ((κ / (2*C)) ^ 2))
  have hθ : 0 < θ := lt_min hδ₁ (lt_min hδ₂ (by positivity))
  refine ⟨η,hη,θ,hθ,?_⟩
  intro u Ω hΩ hu hCR huK z₀ a b ha hab hWide hAnchor hMass
  let S := interiorNeckAnnulus z₀ a b
  let T := interiorNeckAnnulus z₀ (a/2) (2*b)
  have hb : 0 < b := ha.trans_le hab
  have hST : S ⊆ T := fun _ hz ↦ ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hSΩ : S ⊆ Ω := hST.trans hWide
  have hTc : IsCompact T := isCompact_setOf_le_norm_sub_le _ _ _
  have hInt : IntegrableOn (boundaryAreaDensity form u univ) T := by
    refine ContinuousOn.integrableOn_compact hTc ?_
    refine ((StableExtraction.continuousOn_boundaryAreaDensity form hΩ.uniqueDiffOn
      (hu.of_le (by norm_num))).mono hWide).congr ?_
    intro z hz
    rw [boundaryAreaDensity,boundaryAreaDensity,mfderivWithin_univ,
      mfderivWithin_of_mem_nhds (hΩ.mem_nhds (hWide hz))]
  have hNonneg (z : ℂ) (hz : z ∈ T) : 0 ≤ boundaryAreaDensity form u univ z := by
    rw [boundaryAreaDensity,mfderivWithin_univ,hCR _ (hWide hz)]
    by_cases h : mfderiv IC I u z (1 : ℂ) = 0
    · simp [h]
    · exact ((SmoothTwoForm.tames_iff.1 hJ) _ _ h).le
  have hConf : MapsTo (e ∘ u) S (ball (e p) (R/2)) := by
    apply interior_annulus_mapsTo_ball_of_shell_and_confined_middle ha hab hη hηR
      (he.continuous.comp_continuousOn (hu.continuousOn.mono hSΩ)) hAnchor
    · exact hShell hΩ hu hCR huK ha hab hWide (hMass.trans_le (min_le_left _ _))
    · intro r hr hv x hx y hy
      let S' := interiorNeckAnnulus z₀ r b
      let Ω' := Ω ∩ u ⁻¹' ψ.source
      have hΩ' : IsOpen Ω' := hu.continuousOn.isOpen_inter_preimage hΩ ψ.open_source
      have hSub : S' ⊆ S := fun _ hz ↦ ⟨hr.1.trans hz.1,hz.2⟩
      have hS'Ω' : S' ⊆ Ω' := fun z hz ↦ ⟨hSΩ (hSub hz),(hChart (u z) (hv hz)).1⟩
      have hKc' : MapsTo (ψ ∘ u) S' Kc := fun z hz ↦ (hChart (u z) (hv hz)).2
      have hM' := setIntegral_mono_set hInt (ae_restrict_of_forall_mem hTc.measurableSet hNonneg)
        (hSub.trans hST).eventuallySubset
      have hA' : (∫ z in S', boundaryAreaDensity form u univ z) < θ := hM'.trans_lt hMass
      have hSmall : (∫ z in S', boundaryAreaDensity form u univ z) < δ₂ :=
        hA'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hx' : x ∈ interiorNeckAnnulus z₀ (2*r) (2*b/3) := ⟨hx.1,by linarith [hx.2]⟩
      have hy' : y ∈ interiorNeckAnnulus z₀ (2*r) (2*b/3) := ⟨hy.1,by linarith [hy.2]⟩
      have hr0 : 0 < r := ha.trans_le hr.1
      have hIncl : interiorNeckAnnulus z₀ (2*r) (2*b/3) ⊆ S' :=
        fun _ hz ↦ ⟨by linarith [hz.1],by linarith [hz.2]⟩
      have hD := hOsc hΩ' (hu.mono inter_subset_left) (fun _ hz ↦ hz.2) hr0 hS'Ω'
        hKc' (fun z hz ↦ hCR z hz.1) hSmall le_rfl (by linarith) x hx' y hy'
      have hθ' : θ ≤ (κ / (2*C)) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
      have hSqrt : √(∫ z in S', boundaryAreaDensity form u univ z) < κ / (2*C) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ κ/(2*C))]
        exact Real.sqrt_lt_sqrt (integral_nonneg_of_ae
          (ae_restrict_of_forall_mem (isCompact_setOf_le_norm_sub_le z₀ r b).measurableSet
            (fun z hz ↦ hNonneg z (hST (hSub hz))))) (hA'.trans_le hθ')
      rw [div_self (show 2*r ≠ 0 by positivity),
        show 3*(2*b/3)/(2*b) = 1 by field_simp [hb.ne'],Real.one_rpow] at hD
      have hD' : dist (ψ (u x)) (ψ (u y)) < κ := by
        rw [dist_eq_norm]
        refine hD.trans_lt ?_
        have hB := (lt_div_iff₀ (by positivity : 0 < 2*C)).1 hSqrt
        linarith
      have hBack' := hBack (ψ (u x)) (hKc' (hIncl hx')) (ψ (u y)) (hKc' (hIncl hy')) hD'
      change dist (e (ψ.symm (ψ (u x)))) (e (ψ.symm (ψ (u y)))) < η at hBack'
      erw [ψ.left_inv (hS'Ω' (hIncl hx')).2,ψ.left_inv (hS'Ω' (hIncl hy')).2] at hBack'
      exact hBack'.le
  have hFinish (z : ℂ) (hz : z ∈ S) : u z ∈ ψ.source ∧ ψ (u z) ∈ Kc :=
    hChart (u z) (ball_subset_ball (by linarith) (hConf hz))
  exact ⟨fun z hz ↦ (hFinish z hz).1,fun z hz ↦ (hFinish z hz).2⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_interior_neck_darboux_localization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_interior_neck_darboux_localization
