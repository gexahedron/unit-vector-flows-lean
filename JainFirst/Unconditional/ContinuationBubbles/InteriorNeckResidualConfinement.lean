module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentShell
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckResidualChart
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! If the radius-scaled derivative is small throughout a neck, then one
outer anchor forces the full neck into a single Darboux chart. Its total
area is controlled by the two actual endpoint circles, even at unbounded
modulus. Thus the small padded area hypothesis in the no-neck criterion
does not have to be assumed. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Real Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000

variable {E H M W V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "IC" => 𝓘(ℝ, ℂ)

/-- Small radius-scaled ambient derivative and one outer anchor give a
uniform quadratic upper bound on the total annular area. Smallness of the
integrated energy and confinement to a Darboux chart are conclusions,
not additional hypotheses. -/
theorem exists_interior_neck_area_le_of_scaled_gradient
    (hJ : form.Tames J) {e : M → W} (he : IsEmbedding e)
    (hei : IsImmersion I 𝓘(ℝ,W) ∞ e)
    (ψ : PartialDiffeomorph I 𝓘(ℝ,V) M V ∞)
    (ω₀ : SymplecticForm V) (J₀ : AlmostComplexStructure V)
    (hg : ∀ v w, ω₀ v (J₀ w) = inner ℝ v w)
    (hDarboux : ∀ y ∈ ψ.target, ∀ v w, boundaryChartForm form ψ y ![v,w] = ω₀ v w)
    {Kc : Set V} (hKc : IsCompact Kc) (hKW : Kc ⊆ ψ.target)
    {p : M} (hp : p ∈ ψ.source) (hpN : Kc ∈ 𝓝 (ψ p)) :
    ∃ η > 0, ∃ ξ₀ > 0, ∃ C > 0, ∀ {u : ℂ → M} {Ω : Set ℂ}, IsOpen Ω →
      ContMDiffOn IC I 3 u Ω →
      (∀ z ∈ Ω, mfderiv IC I u z Complex.I = J (u z) (mfderiv IC I u z (1 : ℂ))) →
      ∀ {z₀ : ℂ} {a b ξ : ℝ}, 0 < a → a ≤ b → 0 ≤ ξ → ξ ≤ ξ₀ →
      interiorNeckAnnulus z₀ a b ⊆ Ω →
      dist (e (u (z₀ + (b : ℂ)))) (e p) < η →
      (∀ z ∈ interiorNeckAnnulus z₀ a b, ‖z-z₀‖ * ‖fderiv ℝ (e ∘ u) z‖ ≤ ξ) →
      MapsTo u (interiorNeckAnnulus z₀ a b) ψ.source ∧
      MapsTo (ψ ∘ u) (interiorNeckAnnulus z₀ a b) Kc ∧
      |∫ z in interiorNeckAnnulus z₀ a b, boundaryAreaDensity form u univ z| ≤ C * ξ^2 := by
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
  let Sconst := 4*(2*Real.pi+1)
  have hSconst : 0 < Sconst := by dsimp [Sconst]; positivity
  obtain ⟨A,hA,hArea⟩ :=
    exists_interior_darboux_neck_area_le_scaled_gradient hei ψ ω₀ J₀ hg hDarboux hKc hKW
  obtain ⟨δ₂,hδ₂,C,hC,γ,hγ,hOsc⟩ := exists_interior_darboux_neck_estimate hJ ψ ω₀ J₀ hg hDarboux hKc hKW
  have hReadback : UniformContinuousOn (e ∘ ψ.symm) Kc := hKc.uniformContinuousOn_of_continuous
    (he.continuous.comp_continuousOn (ψ.symm.contMDiffOn.continuousOn.mono hKW))
  obtain ⟨κ,hκ,hBack⟩ := Metric.uniformContinuousOn_iff.1 hReadback η hη
  let m := min δ₂ ((κ / (2*C)) ^ 2)
  have hm : 0 < m := lt_min hδ₂ (by positivity)
  let ξ₀ := min (η/Sconst) (√(m/(2*A)))
  have hξ₀ : 0 < ξ₀ := lt_min (div_pos hη hSconst) (Real.sqrt_pos.2 (by positivity))
  refine ⟨η,hη,ξ₀,hξ₀,A,hA,?_⟩
  intro u Ω hΩ hu hCR z₀ a b ξ ha hab hξ hξle hSΩ hAnchor hGrad
  let S := interiorNeckAnnulus z₀ a b
  have hb : 0 < b := ha.trans_le hab
  have hDiff (z : ℂ) (hz : z ∈ S) : DifferentiableAt ℝ (e ∘ u) z :=
    (contMDiffAt_iff_contDiffAt.1 ((hei.contMDiff.contMDiffAt.of_le (by simp)).comp z
      (hu.contMDiffAt (hΩ.mem_nhds (hSΩ hz))))).differentiableAt (by norm_num)
  have hsmall : A*ξ^2 < m := by
    have hs := hξle.trans (min_le_right (η/Sconst) (√(m/(2*A))))
    have hs' : ξ^2 ≤ m/(2*A) := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ m/(2*A))]
      gcongr
    refine (mul_le_mul_of_nonneg_left hs' hA.le).trans_lt ?_
    rw [show A*(m/(2*A)) = m/2 by field_simp [hA.ne']]
    linarith
  have hCircle {r : ℝ} (hr : r ∈ Icc a b) {z : ℂ} (hz : z ∈ sphere z₀ r) :
      r * ‖fderiv ℝ (e ∘ u) z‖ ≤ ξ := by
    rw [mem_sphere,dist_eq_norm] at hz
    rw [← hz]
    exact hGrad z ⟨hz.symm ▸ hr.1,hz.symm ▸ hr.2⟩
  have hConf : MapsTo (e ∘ u) S (ball (e p) (R/2)) := by
    apply interior_annulus_mapsTo_ball_of_shell_and_confined_middle ha hab hη hηR
      (he.continuous.comp_continuousOn (hu.continuousOn.mono hSΩ)) hAnchor
    · intro r hr x hx hxr hxr' y hy hyr hyr'
      have hr0 : 0 < r := ha.trans_le hr.1
      let t := max a (r/2)
      have ht : 0 < t := ha.trans_le (le_max_left ..)
      have htr : t ≤ r := max_le hr.1 (by linarith)
      have htr' : r ≤ 2*t := by dsimp [t]; linarith [le_max_right a (r/2)]
      have hIn : interiorNeckAnnulus z₀ t r ⊆ S :=
        fun z hz ↦ ⟨(le_max_left _ _).trans hz.1,hz.2.trans hr.2⟩
      have h := interior_neck_shell_dist_le_of_scaled_gradient ht htr htr' hξ
        (fun z hz ↦ hDiff z (hIn hz)) (fun z hz ↦ hGrad z (hIn hz))
        (x:=x) (y:=y) ⟨max_le hx.1 hxr,hxr'⟩ ⟨max_le hy.1 hyr,hyr'⟩
      refine h.trans ?_
      change Sconst*ξ ≤ η
      rw [mul_comm]
      exact (le_div_iff₀ hSconst).1 (hξle.trans (min_le_left _ _))
    · intro r hr hv x hx y hy
      let S' := interiorNeckAnnulus z₀ r b
      let Ω' := Ω ∩ u ⁻¹' ψ.source
      have hΩ' : IsOpen Ω' := hu.continuousOn.isOpen_inter_preimage hΩ ψ.open_source
      have hSub : S' ⊆ S := fun _ hz ↦ ⟨hr.1.trans hz.1,hz.2⟩
      have hS'Ω' : S' ⊆ Ω' := fun z hz ↦ ⟨hSΩ (hSub hz),(hChart (u z) (hv hz)).1⟩
      have hKc' : MapsTo (ψ ∘ u) S' Kc := fun z hz ↦ (hChart (u z) (hv hz)).2
      have hA' : |∫ z in S', boundaryAreaDensity form u univ z| ≤ A*ξ^2 := by
        apply hArea hΩ' (hu.mono inter_subset_left) (fun _ hz ↦ hz.2) (ha.trans_le hr.1)
          hr.2 hξ hS'Ω' hKc'
        intro s hs z hz
        simp only [mem_insert_iff,mem_singleton_iff] at hs
        rcases hs with rfl|rfl
        · exact hCircle hr hz
        · exact hCircle ⟨hab,le_rfl⟩ hz
      have hAreaM : (∫ z in S', boundaryAreaDensity form u univ z) < m :=
        (le_abs_self _).trans_lt (hA'.trans_lt hsmall)
      have hSmall : (∫ z in S', boundaryAreaDensity form u univ z) < δ₂ :=
        hAreaM.trans_le (min_le_left _ _)
      have hNonneg (z : ℂ) (hz : z ∈ S') : 0 ≤ boundaryAreaDensity form u univ z := by
        rw [boundaryAreaDensity,mfderivWithin_univ,hCR _ (hSΩ (hSub hz))]
        by_cases h : mfderiv IC I u z (1 : ℂ) = 0
        · simp [h]
        · exact ((SmoothTwoForm.tames_iff.1 hJ) _ _ h).le
      have hx' : x ∈ interiorNeckAnnulus z₀ (2*r) (2*b/3) := ⟨hx.1,by linarith [hx.2]⟩
      have hy' : y ∈ interiorNeckAnnulus z₀ (2*r) (2*b/3) := ⟨hy.1,by linarith [hy.2]⟩
      have hr0 : 0 < r := ha.trans_le hr.1
      have hIncl : interiorNeckAnnulus z₀ (2*r) (2*b/3) ⊆ S' :=
        fun _ hz ↦ ⟨by linarith [hz.1],by linarith [hz.2]⟩
      have hD := hOsc hΩ' (hu.mono inter_subset_left) (fun _ hz ↦ hz.2) hr0 hS'Ω'
        hKc' (fun z hz ↦ hCR z hz.1) hSmall le_rfl (by linarith) x hx' y hy'
      have hm' : m ≤ (κ / (2*C)) ^ 2 := min_le_right _ _
      have hSqrt : √(∫ z in S', boundaryAreaDensity form u univ z) < κ / (2*C) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ κ/(2*C))]
        exact Real.sqrt_lt_sqrt (integral_nonneg_of_ae
          (ae_restrict_of_forall_mem (isCompact_setOf_le_norm_sub_le z₀ r b).measurableSet
            hNonneg)) (hAreaM.trans_le hm')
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
  let Ω' := Ω ∩ u ⁻¹' ψ.source
  have hΩ' : IsOpen Ω' := hu.continuousOn.isOpen_inter_preimage hΩ ψ.open_source
  have hSΩ' : S ⊆ Ω' := fun z hz ↦ ⟨hSΩ hz,(hFinish z hz).1⟩
  have hK' : MapsTo (ψ ∘ u) S Kc := fun z hz ↦ (hFinish z hz).2
  refine ⟨fun z hz ↦ (hFinish z hz).1,hK',?_⟩
  apply hArea hΩ' (hu.mono inter_subset_left) (fun _ hz ↦ hz.2) ha hab hξ hSΩ' hK'
  intro r hr z hz
  simp only [mem_insert_iff,mem_singleton_iff] at hr
  rcases hr with rfl|rfl
  · exact hCircle ⟨le_rfl,hab⟩ hz
  · exact hCircle ⟨hab,le_rfl⟩ hz

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_interior_neck_area_le_of_scaled_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_interior_neck_area_le_of_scaled_gradient
