module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckResidualAction
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckResidualShell
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckAttachmentLocalization

/-! Relative Stokes and bounded-modulus shell control rule out escape
from one adapted boundary chart if the radius-scaled derivative is
small. Smallness of total area of the true neck is then a conclusion,
not an input. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Real Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7200000

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "IC" => 𝓘(ℝ, ℂ)
local notation "HP" => boundaryHalfPlane

theorem exists_boundary_neck_area_le_of_scaled_gradient
    (hω : form.IsSymplectic) (hJ : form.Tames J) {j : N → M}
    (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j)
    {e : M → W} (he : IsSmoothEmbedding I 𝓘(ℝ,W) ∞ e) (p : N) :
    ∃ η > 0, ∃ ξ₀ > 0, ∃ A > 0, ∀ {u : ℂ → M} {O : Set ℂ}, IsOpen O →
      ContMDiffOn IC I 3 u (HP ∩ O) →
      (∀ z ∈ O, z.im = 0 → u z ∈ range j) →
      (∀ z ∈ HP ∩ O, mfderivWithin IC I u HP z Complex.I =
        J (u z) (mfderivWithin IC I u HP z (1 : ℂ))) →
      ∀ {z₀ : ℂ} {a b ξ : ℝ}, z₀.im = 0 → 0 < a → a ≤ b → 0 ≤ ξ → ξ ≤ ξ₀ →
      boundaryNeckHalfAnnulus z₀ a b ⊆ O →
      dist (e (u (z₀ + (b : ℂ)))) (e (j p)) < η →
      (∀ z ∈ boundaryNeckHalfAnnulus z₀ a b, ‖z-z₀‖ * ‖fderivWithin ℝ (e ∘ u) HP z‖ ≤ ξ) →
      |∫ z in boundaryNeckHalfAnnulus z₀ a b,boundaryAreaDensity form u HP z| ≤ A*ξ^2 := by
  obtain ⟨P,hP,hpP,A,hA,hArea⟩ :=
    exists_boundary_neck_relative_area_le_scaled_gradient hω hL he ⟨p,rfl⟩
  obtain ⟨ψ,r,hp,hp0,hr,hW,hPlane,hStd,hTame,_⟩ :=
    exists_neck_adapted_boundary_chart hω.isNondegenerate hJ hL p
  let Kc := closedBall (0 : BoundaryCoordinates (Module.finrank ℝ F)) r
  have hKc : IsCompact Kc := isCompact_closedBall _ _
  have hpN : Kc ∈ 𝓝 (ψ (j p)) := by rw [hp0]; exact closedBall_mem_nhds _ hr
  let L := ψ.source ∩ P
  have hLopen : IsOpen L := ψ.open_source.inter hP
  have hpCont : ContinuousAt ψ (j p) := ψ.contMDiffOn.continuousOn.continuousAt (ψ.open_source.mem_nhds hp)
  have hN : L ∩ ψ ⁻¹' Kc ∈ 𝓝 (j p) :=
    inter_mem (hLopen.mem_nhds ⟨hp,hpP⟩) (hpCont.preimage_mem_nhds hpN)
  rw [he.isEmbedding.isInducing.nhds_eq_comap (j p)] at hN
  obtain ⟨B,hB,hNB⟩ := Filter.mem_comap.mp hN
  obtain ⟨R,hR,hBR⟩ := Metric.mem_nhds_iff.1 hB
  have hChart (q : M) (hq : e q ∈ ball (e (j p)) R) : q ∈ L ∧ ψ q ∈ Kc := hNB (hBR hq)
  let η := R/20
  have hη : 0 < η := by dsimp [η]; positivity
  have hηR : 10*η < R := by dsimp [η]; linarith
  obtain ⟨δ,hδ,C,hC,γ,hγ,hOsc⟩ := exists_boundary_neck_power_estimate hJ ψ hKc hW hStd hTame
  have hBackCont : UniformContinuousOn (e ∘ ψ.symm) Kc := hKc.uniformContinuousOn_of_continuous
    (he.isEmbedding.continuous.comp_continuousOn (ψ.symm.contMDiffOn.continuousOn.mono hW))
  obtain ⟨κ,hκ,hBack⟩ := Metric.uniformContinuousOn_iff.1 hBackCont η hη
  let m := min δ ((κ/(2*C))^2)
  have hm : 0 < m := lt_min hδ (by positivity)
  let Sconst := 2*(Real.pi+1)
  have hSconst : 0 < Sconst := by dsimp [Sconst]; positivity
  let ξ₀ := min (η/Sconst) (√(m/(2*A)))
  have hξ₀ : 0 < ξ₀ := lt_min (div_pos hη hSconst) (Real.sqrt_pos.2 (by positivity))
  refine ⟨η,hη,ξ₀,hξ₀,A,hA,?_⟩
  intro u O hO hu huL hCR z₀ a b ξ hz₀ ha hab hξ hξle hSO hAnchor hGrad
  let S := boundaryNeckHalfAnnulus z₀ a b
  have hSΩ : S ⊆ HP ∩ O := fun z hz ↦ ⟨hz.1,hSO hz⟩
  have hb : 0 < b := ha.trans_le hab
  have hSmall : A * ξ^2 < m := by
    have hs := hξle.trans (min_le_right (η/Sconst) (√(m/(2*A))))
    have hs' : ξ^2 ≤ m/(2*A) := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ m/(2*A))]
      gcongr
    refine (mul_le_mul_of_nonneg_left hs' hA.le).trans_lt ?_
    rw [show A*(m/(2*A)) = m/2 by field_simp [hA.ne']]
    linarith
  have hDiff (z : ℂ) (hz : z ∈ S) : DifferentiableWithinAt ℝ (e ∘ u) HP z := by
    have hS' : ContDiffOn ℝ 3 (e ∘ u) (HP ∩ O) :=
      contMDiffOn_iff_contDiffOn.mp ((he.contMDiff.of_le (by simp)).comp_contMDiffOn hu)
    exact (differentiableWithinAt_inter (hO.mem_nhds (hSO hz))).1
      ((hS' z (hSΩ hz)).differentiableWithinAt (by norm_num))
  have hCircle (r : ℝ) (hr : r ∈ Icc a b) (z : ℂ) (hz : z ∈ boundaryNeckHalfAnnulus z₀ r r) :
      r * ‖fderivWithin ℝ (e ∘ u) HP z‖ ≤ ξ := by
    have heq : ‖z-z₀‖ = r := le_antisymm hz.2.2 hz.2.1
    have hz' : z ∈ S := ⟨hz.1,hr.1.trans hz.2.1,hz.2.2.trans hr.2⟩
    simpa only [heq] using hGrad z hz'
  have hRel : IsOpen ((HP ∩ O).domRestrict u ⁻¹' L) :=
    hLopen.preimage (continuousOn_iff_continuous_domRestrict.1 hu.continuousOn)
  obtain ⟨V,hV,hVeq⟩ := isOpen_induced_iff.1 hRel
  let O' := O ∩ V
  have hO' : IsOpen O' := hO.inter hV
  have hV' (z : ℂ) (hz : z ∈ HP ∩ O) : z ∈ V ↔ u z ∈ L := by
    change (⟨z,hz⟩ : ↥(HP ∩ O)) ∈ Subtype.val ⁻¹' V ↔ _
    rw [hVeq]
    rfl
  have hOincl : HP ∩ O' ⊆ HP ∩ O := fun _ hz ↦ ⟨hz.1,hz.2.1⟩
  have hSource : MapsTo u (HP ∩ O') ψ.source := fun z hz ↦ ((hV' z (hOincl hz)).1 hz.2.2).1
  have hPrim : MapsTo u (HP ∩ O') P := fun z hz ↦ ((hV' z (hOincl hz)).1 hz.2.2).2
  have hTrace (z : ℂ) (hz : z ∈ O') (him : z.im = 0) : ψ (u z) ∈ boundaryPlane _ :=
    (hPlane.apply_mem_iff (hSource ⟨him.ge,hz⟩)).2 (huL z hz.1 him)
  have hAnn (s : ℝ) (hs : s ∈ Icc a b)
      (hConf : MapsTo (e ∘ u) (boundaryNeckHalfAnnulus z₀ s b) (ball (e (j p)) R)) :
      boundaryNeckHalfAnnulus z₀ s b ⊆ O' ∧
      MapsTo (ψ ∘ u) (boundaryNeckHalfAnnulus z₀ s b) Kc ∧
      |∫ z in boundaryNeckHalfAnnulus z₀ s b,boundaryAreaDensity form u HP z| ≤ A*ξ^2 := by
    have hSub : boundaryNeckHalfAnnulus z₀ s b ⊆ S :=
      fun _ hz ↦ ⟨hz.1,hs.1.trans hz.2.1,hz.2.2⟩
    have hAnn' : boundaryNeckHalfAnnulus z₀ s b ⊆ O' :=
      fun z hz ↦ ⟨hSO (hSub hz),(hV' z (hSΩ (hSub hz))).2 (hChart (u z) (hConf hz)).1⟩
    refine ⟨hAnn',fun z hz ↦ (hChart (u z) (hConf hz)).2,?_⟩
    apply hArea hO' (hu.mono hOincl) hPrim (fun z hz ↦ huL z hz.1)
      hz₀ (ha.trans_le hs.1) hs.2 hξ hAnn'
    intro t ht
    simp only [mem_insert_iff,mem_singleton_iff] at ht
    rcases ht with rfl|rfl
    · exact hCircle _ hs
    · exact hCircle _ ⟨hab,le_rfl⟩
  have hConf : MapsTo (e ∘ u) S (ball (e (j p)) (R/2)) := by
    apply StripCompactness.halfAnnulus_mapsTo_ball_of_shell_and_confined_middle ha hab hz₀ hη hηR
      (he.isEmbedding.continuous.comp_continuousOn (hu.continuousOn.mono hSΩ)) hAnchor
    · intro s hs x hx hsx hsx' y hy hsy hsy'
      let t := max a (s/2)
      have ht : 0 < t := ha.trans_le (le_max_left _ _)
      have hst : s ≤ 2*t := by dsimp [t]; linarith [le_max_right a (s/2)]
      have hSub : boundaryNeckHalfAnnulus z₀ t s ⊆ S := fun _ hz ↦
        ⟨hz.1,(le_max_left _ _).trans hz.2.1,hz.2.2.trans hs.2⟩
      have h := boundary_neck_shell_dist_le_of_scaled_gradient hz₀ ht hst hξ
        (fun z hz ↦ hDiff z (hSub hz)) (fun z hz ↦ hGrad z (hSub hz))
        (x := x) (y := y) ⟨hx.1,max_le hx.2.1 hsx,hsx'⟩ ⟨hy.1,max_le hy.2.1 hsy,hsy'⟩
      refine h.trans ?_
      change Sconst*ξ ≤ η
      rw [mul_comm]
      exact (le_div_iff₀ hSconst).1 (hξle.trans (min_le_left _ _))
    · intro s hs hv x hx y hy
      let S' := boundaryNeckHalfAnnulus z₀ s b
      obtain ⟨hS',hKc',hA'⟩ := hAnn s hs hv
      have hE : (∫ z in S',boundaryAreaDensity form u HP z) < m :=
        (le_abs_self _).trans_lt (hA'.trans_lt hSmall)
      have hE' := hE.trans_le (min_le_left _ _)
      have hNonneg (z : ℂ) (hz : z ∈ S') : 0 ≤ boundaryAreaDensity form u HP z :=
        boundary_neck_area_nonneg hJ (hCR z (hOincl ⟨hz.1,hS' hz⟩))
      have hx' : x ∈ boundaryNeckHalfAnnulus z₀ (2*s) (2*b/3) := ⟨hx.1,hx.2.1,by linarith [hx.2.2]⟩
      have hy' : y ∈ boundaryNeckHalfAnnulus z₀ (2*s) (2*b/3) := ⟨hy.1,hy.2.1,by linarith [hy.2.2]⟩
      have hs0 : 0 < s := ha.trans_le hs.1
      have hIncl : boundaryNeckHalfAnnulus z₀ (2*s) (2*b/3) ⊆ S' :=
        fun _ hz ↦ ⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩
      have hD := hOsc hO' (hu.mono hOincl) hSource hs0 hz₀ hS' hKc' hTrace
        (fun z hz ↦ hCR z (hOincl hz)) hE' le_rfl (by linarith) x hx' y hy'
      have hSqrt : √(∫ z in S', boundaryAreaDensity form u HP z) < κ / (2*C) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ κ/(2*C))]
        exact Real.sqrt_lt_sqrt (integral_nonneg_of_ae
          (ae_restrict_of_forall_mem (boundaryNeckHalfAnnulus_isCompact z₀ s b).measurableSet hNonneg))
          (hE.trans_le (min_le_right _ _))
      rw [div_self (show 2*s ≠ 0 by positivity),
        show 3*(2*b/3)/(2*b) = 1 by field_simp [hb.ne'],Real.one_rpow] at hD
      have hD' : dist (ψ (u x)) (ψ (u y)) < κ := by
        rw [dist_eq_norm]
        refine hD.trans_lt ?_
        have hB' := (lt_div_iff₀ (by positivity : 0 < 2*C)).1 hSqrt
        linarith
      have hBack' := hBack (ψ (u x)) (hKc' (hIncl hx')) (ψ (u y)) (hKc' (hIncl hy')) hD'
      change dist (e (ψ.symm (ψ (u x)))) (e (ψ.symm (ψ (u y)))) < η at hBack'
      erw [ψ.left_inv (hSource ⟨hx'.1,hS' (hIncl hx')⟩),
        ψ.left_inv (hSource ⟨hy'.1,hS' (hIncl hy')⟩)] at hBack'
      exact hBack'.le
  exact (hAnn a ⟨le_rfl,hab⟩ (hConf.mono_right (ball_subset_ball (by linarith)))).2.2

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_boundary_neck_area_le_of_scaled_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_boundary_neck_area_le_of_scaled_gradient
