module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckAttachmentShell
public import JainFirst.Pairwise.TrineHeightCriticalNodeConfinement
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! Compact confinement, small native area on a padded neck, and one
near outer anchor force the whole closed half-annulus into a common
adapted boundary chart. No small-image hypothesis is imposed on the
unlocalized neck. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Real Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6700000

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "IC" => 𝓘(ℝ, ℂ)
local notation "HP" => boundaryHalfPlane

theorem exists_boundary_neck_chart_localization
    (hω : form.IsSymplectic) (hJ : form.Tames J)
    {j : N → M} (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j)
    (hLC : IsClosed (range j)) {e : M → W} (he : IsEmbedding e)
    (heS : ContMDiff I 𝓘(ℝ,W) ∞ e) {K : Set M} (hK : IsCompact K)
    {n : ℕ} (ψ : PartialDiffeomorph I 𝓘(ℝ,BoundaryCoordinates n) M (BoundaryCoordinates n) ∞)
    (hPlane : ψ.toOpenPartialHomeomorph.IsImage (range j) (boundaryPlane n))
    {Kc : Set (BoundaryCoordinates n)} (hKc : IsCompact Kc) (hKW : Kc ⊆ ψ.target)
    (hStd : ∀ z ∈ ψ.target ∩ (boundaryPlane n : Set (BoundaryCoordinates n)),
      J.chartPushforward ψ.toOpenPartialHomeomorph z = boundaryStandardComplex n)
    (hStdTame : ∀ z ∈ Kc, ∀ v,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ stripEndSymplecticForm n v
        (J.chartPushforward ψ.toOpenPartialHomeomorph z v))
    {p : M} (hp : p ∈ ψ.source) (hpN : Kc ∈ 𝓝 (ψ p)) :
    ∃ η > 0, ∃ θ > 0, ∀ {u : ℂ → M} {Ω : Set ℂ}, IsOpen Ω →
      ContMDiffOn IC I 3 u (HP ∩ Ω) →
      (∀ z ∈ HP ∩ Ω, mfderivWithin IC I u HP z Complex.I =
        J (u z) (mfderivWithin IC I u HP z (1 : ℂ))) →
      (∀ z ∈ Ω, z.im = 0 → u z ∈ range j) →
      MapsTo u (HP ∩ Ω) K → ∀ {z₀ : ℂ} {a b : ℝ}, z₀.im = 0 → 0 < a → a ≤ b →
      boundaryNeckHalfAnnulus z₀ (a/2) (2*b) ⊆ Ω →
      dist (e (u (z₀ + (b : ℂ)))) (e p) < η →
      (∫ z in boundaryNeckHalfAnnulus z₀ (a/2) (2*b), boundaryAreaDensity form u HP z) < θ →
      MapsTo u (boundaryNeckHalfAnnulus z₀ a b) ψ.source ∧
      MapsTo (ψ ∘ u) (boundaryNeckHalfAnnulus z₀ a b) Kc := by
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
  obtain ⟨δ₁,hδ₁,hShell⟩ := exists_boundary_neck_shell_oscillation hω hJ hL hLC he heS hK hη
  obtain ⟨δ₂,hδ₂,C,hC,γ,hγ,hOsc⟩ := exists_boundary_neck_power_estimate hJ ψ hKc hKW hStd hStdTame
  have hBackCont : UniformContinuousOn (e ∘ ψ.symm) Kc := hKc.uniformContinuousOn_of_continuous
    (he.continuous.comp_continuousOn (ψ.symm.contMDiffOn.continuousOn.mono hKW))
  obtain ⟨κ,hκ,hBack⟩ := Metric.uniformContinuousOn_iff.1 hBackCont η hη
  let θ := min δ₁ (min δ₂ ((κ / (2*C)) ^ 2))
  have hθ : 0 < θ := lt_min hδ₁ (lt_min hδ₂ (by positivity))
  refine ⟨η,hη,θ,hθ,?_⟩
  intro u Ω hΩ hu hCR huL huK z₀ a b hz₀ ha hab hWide hAnchor hMass
  let S := boundaryNeckHalfAnnulus z₀ a b
  let T := boundaryNeckHalfAnnulus z₀ (a/2) (2*b)
  have hb : 0 < b := ha.trans_le hab
  have hST : S ⊆ T := fun _ hz ↦ ⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
  have hTΩ : T ⊆ HP ∩ Ω := fun _ hz ↦ ⟨hz.1,hWide hz⟩
  have hSΩ := hST.trans hTΩ
  have hTc : IsCompact T := boundaryNeckHalfAnnulus_isCompact _ _ _
  have hInt := boundary_neck_integrable_area (form := form) hΩ hu hTc hTΩ
  have hNonneg (z : ℂ) (hz : z ∈ T) : 0 ≤ boundaryAreaDensity form u HP z :=
    boundary_neck_area_nonneg hJ (hCR z (hTΩ hz))
  have hRelOpen : IsOpen ((HP ∩ Ω).domRestrict u ⁻¹' ψ.source) :=
    ψ.open_source.preimage (continuousOn_iff_continuous_domRestrict.1 hu.continuousOn)
  obtain ⟨V,hV,hVeq⟩ := isOpen_induced_iff.1 hRelOpen
  let Ω' := Ω ∩ V
  have hΩ' : IsOpen Ω' := hΩ.inter hV
  have hV' (z : ℂ) (hz : z ∈ HP ∩ Ω) : z ∈ V ↔ u z ∈ ψ.source := by
    change (⟨z,hz⟩ : ↥(HP ∩ Ω)) ∈ Subtype.val ⁻¹' V ↔ _
    rw [hVeq]
    rfl
  have hΩincl : HP ∩ Ω' ⊆ HP ∩ Ω := fun _ hz ↦ ⟨hz.1,hz.2.1⟩
  have hSource : MapsTo u (HP ∩ Ω') ψ.source :=
    fun z hz ↦ (hV' z (hΩincl hz)).1 hz.2.2
  have hTrace (z : ℂ) (hz : z ∈ Ω') (him : z.im = 0) : ψ (u z) ∈ boundaryPlane n :=
    (hPlane.apply_mem_iff (hSource ⟨him.ge,hz⟩)).2 (huL z hz.1 him)
  have hConf : MapsTo (e ∘ u) S (ball (e p) (R/2)) := by
    apply StripCompactness.halfAnnulus_mapsTo_ball_of_shell_and_confined_middle ha hab hz₀ hη hηR
      (he.continuous.comp_continuousOn (hu.continuousOn.mono hSΩ)) hAnchor
    · exact hShell hΩ hu hCR huL huK hz₀ ha hab hWide (hMass.trans_le (min_le_left _ _))
    · intro r hr hv x hx y hy
      let S' := boundaryNeckHalfAnnulus z₀ r b
      have hSub : S' ⊆ S := fun _ hz ↦ ⟨hz.1,hr.1.trans hz.2.1,hz.2.2⟩
      have hS'Ω' : S' ⊆ Ω' := fun z hz ↦ ⟨(hSΩ (hSub hz)).2,
        (hV' z (hSΩ (hSub hz))).2 (hChart (u z) (hv hz)).1⟩
      have hKc' : MapsTo (ψ ∘ u) S' Kc := fun z hz ↦ (hChart (u z) (hv hz)).2
      have hM' := setIntegral_mono_set hInt (ae_restrict_of_forall_mem hTc.measurableSet hNonneg)
        (hSub.trans hST).eventuallySubset
      have hA' : (∫ z in S',boundaryAreaDensity form u HP z) < θ := hM'.trans_lt hMass
      have hSmall := hA'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hx' : x ∈ boundaryNeckHalfAnnulus z₀ (2*r) (2*b/3) := ⟨hx.1,hx.2.1,by linarith [hx.2.2]⟩
      have hy' : y ∈ boundaryNeckHalfAnnulus z₀ (2*r) (2*b/3) := ⟨hy.1,hy.2.1,by linarith [hy.2.2]⟩
      have hr0 : 0 < r := ha.trans_le hr.1
      have hIncl : boundaryNeckHalfAnnulus z₀ (2*r) (2*b/3) ⊆ S' :=
        fun _ hz ↦ ⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
      have hD := hOsc hΩ' (hu.mono hΩincl) hSource hr0 hz₀ hS'Ω' hKc' hTrace
        (fun z hz ↦ hCR z (hΩincl hz)) hSmall le_rfl (by linarith) x hx' y hy'
      have hθ' : θ ≤ (κ / (2*C)) ^ 2 := (min_le_right _ _).trans (min_le_right _ _)
      have hSqrt : √(∫ z in S', boundaryAreaDensity form u HP z) < κ / (2*C) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ κ/(2*C))]
        exact Real.sqrt_lt_sqrt (integral_nonneg_of_ae
          (ae_restrict_of_forall_mem (boundaryNeckHalfAnnulus_isCompact z₀ r b).measurableSet
            (fun z hz ↦ hNonneg z (hST (hSub hz))))) (hA'.trans_le hθ')
      rw [div_self (show 2*r ≠ 0 by positivity),
        show 3*(2*b/3)/(2*b) = 1 by field_simp [hb.ne'],Real.one_rpow] at hD
      have hD' : dist (ψ (u x)) (ψ (u y)) < κ := by
        rw [dist_eq_norm]
        refine hD.trans_lt ?_
        have hB' := (lt_div_iff₀ (by positivity : 0 < 2*C)).1 hSqrt
        linarith
      have hBack' := hBack (ψ (u x)) (hKc' (hIncl hx')) (ψ (u y)) (hKc' (hIncl hy')) hD'
      change dist (e (ψ.symm (ψ (u x)))) (e (ψ.symm (ψ (u y)))) < η at hBack'
      erw [ψ.left_inv (hSource ⟨hx'.1,hS'Ω' (hIncl hx')⟩),
        ψ.left_inv (hSource ⟨hy'.1,hS'Ω' (hIncl hy')⟩)] at hBack'
      exact hBack'.le
  have hFinish (z : ℂ) (hz : z ∈ S) : u z ∈ ψ.source ∧ ψ (u z) ∈ Kc :=
    hChart (u z) (ball_subset_ball (by linarith) (hConf hz))
  exact ⟨fun z hz ↦ (hFinish z hz).1,fun z hz ↦ (hFinish z hz).2⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_boundary_neck_chart_localization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_boundary_neck_chart_localization
