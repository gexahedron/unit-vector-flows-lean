module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckResidualConfinement
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachment
public import TauCeti.Geometry.Symplectic.Manifold.Darboux
public import TauCeti.Geometry.Symplectic.SymplecticTransport
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-! A genuine annulus either has small total area or contains a ball
with a definite positive true energy charge, at scale comparable to
its distance from the child centre. The proof uses annular Stokes and
a local mean-value estimate; it never sums over every annular shell. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Real Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6800000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "IC" => 𝓘(ℝ, ℂ)

/-- An actual Darboux chart at the parent attachment point supplies a
single radius-scaled derivative threshold on all annuli, however long. -/
theorem exists_interior_neck_quadratic_area_bound
    (hω : form.IsSymplectic) (hJ : form.Tames J)
    {e : M → W} (he : IsEmbedding e) (hei : IsImmersion I 𝓘(ℝ,W) ∞ e)
    (p : M) :
    ∃ η > 0, ∃ ξ₀ > 0, ∃ C > 0,
      ∀ {u : ℂ → M} {Ω : Set ℂ}, IsOpen Ω → ContMDiffOn IC I 3 u Ω →
        (∀ z ∈ Ω, mfderiv IC I u z Complex.I = J (u z) (mfderiv IC I u z (1 : ℂ))) →
        ∀ {z₀ : ℂ} {a b ξ : ℝ}, 0 < a → a ≤ b → 0 ≤ ξ → ξ ≤ ξ₀ →
          interiorNeckAnnulus z₀ a b ⊆ Ω →
          dist (e (u (z₀ + (b : ℂ)))) (e p) < η →
          (∀ z ∈ interiorNeckAnnulus z₀ a b, ‖z-z₀‖ * ‖fderiv ℝ (e ∘ u) z‖ ≤ ξ) →
          |∫ z in interiorNeckAnnulus z₀ a b, boundaryAreaDensity form u univ z| ≤ C * ξ^2 := by
  obtain ⟨m,χ,hpχ,hχp,hχform⟩ := hω.exists_standardDarbouxChart p
  let F := EuclideanSpace ℝ (Fin m)
  let V := WithLp 2 (F × F)
  let L : (F × F) ≃L[ℝ] V := (WithLp.prodContinuousLinearEquiv 2 ℝ F F).symm
  let ψ : PartialDiffeomorph I 𝓘(ℝ,V) M V ∞ := χ.trans L.toPartialDiffeomorph
  let ω₀ : SymplecticForm V := (stdSymplecticForm (V := F)).transport L.toLinearEquiv
  let J₀ := (AlmostComplexStructure.product F).transport L.toLinearEquiv
  have hg (v w : V) : ω₀ v (J₀ w) = inner ℝ v w := by
    simp [ω₀,J₀,L,stdSymplecticForm_apply,AlmostComplexStructure.product_apply]
    exact (WithLp.prod_inner_apply v w).symm
  have hψcoe : (ψ : M → V) = (L : (F × F) → V) ∘ χ := by
    rw [show ψ = _ from rfl,PartialDiffeomorph.coe_trans,
      ContinuousLinearEquiv.toPartialDiffeomorph_toPartialEquiv]
    rfl
  have hψsource : ψ.source = χ.source := by
    ext x
    rw [show ψ = _ from rfl,PartialDiffeomorph.trans_source]
    simp [ContinuousLinearEquiv.toPartialDiffeomorph_toPartialEquiv]
  have hp' : p ∈ ψ.source := hψsource ▸ hpχ
  have hψp : ψ p = 0 := by rw [hψcoe,Function.comp_apply,hχp,map_zero]
  have hψform (x : M) (hx : x ∈ ψ.source) (v w : TangentSpace I x) : form.eval₂ x v w =
      ω₀ (mfderiv I 𝓘(ℝ,V) ψ x v) (mfderiv I 𝓘(ℝ,V) ψ x w) := by
    have hx' : x ∈ χ.source := hψsource ▸ hx
    have hD (t : TangentSpace I x) : (mfderiv I 𝓘(ℝ,V) ψ x t : V) = L (mvfderiv I χ x t) := by
      rw [← mvfderiv_apply_eq_mfderiv_apply (ψ : M → V) x t,hψcoe]
      exact L.toContinuousLinearMap.mvfderiv_comp_apply (χ.mdifferentiableAt (by simp) hx') t
    have hωL (a b : F × F) : ω₀ (L a) (L b) = stdSymplecticForm a b := by
      change ((stdSymplecticForm (V := F)).transport L.toLinearEquiv)
        (L.toLinearEquiv a) (L.toLinearEquiv b) = _
      simp only [SymplecticForm.transport_apply,LinearEquiv.symm_apply_apply]
    rw [hD v,hD w,hωL]
    exact hχform x hx' v w
  have hDarboux (y : V) (hy : y ∈ ψ.target) (v w : V) :
      boundaryChartForm form ψ y ![v,w] = ω₀ v w := by
    let x := ψ.symm y
    have hx : x ∈ ψ.source := ψ.map_target hy
    have hxy : ψ x = y := ψ.right_inv hy
    obtain ⟨v',hv'⟩ := (ψ.isInvertible_mfderiv (by simp) hx).surjective v
    obtain ⟨w',hw'⟩ := (ψ.isInvertible_mfderiv (by simp) hx).surjective w
    have hh := (boundaryChartForm_apply_mfderiv form ψ hx v' w').trans (hψform x hx v' w')
    rw [hv',hw'] at hh
    calc
      _ = boundaryChartForm form ψ (ψ x) ![v,w] :=
        congrArg (fun a : V ↦ boundaryChartForm form ψ a ![v,w]) hxy.symm
      _ = _ := hh
  obtain ⟨r,hr,hW⟩ := Metric.isOpen_iff.1 ψ.open_target 0 (hψp ▸ ψ.map_source hp')
  let Kc := closedBall (0 : V) (r / 2)
  have hKc : IsCompact Kc := isCompact_closedBall _ _
  have hKW : Kc ⊆ ψ.target := (closedBall_subset_ball (by linarith)).trans hW
  have hpN : Kc ∈ 𝓝 (ψ p) := by rw [hψp]; exact closedBall_mem_nhds _ (half_pos hr)
  obtain ⟨η,hη,ξ₀,hξ₀,C,hC,hArea⟩ := exists_interior_neck_area_le_of_scaled_gradient
    hJ he hei ψ ω₀ J₀ hg hDarboux hKc hKW hp' hpN
  refine ⟨η,hη,ξ₀,hξ₀,C,hC,?_⟩
  intro u Ω hΩ hu hCR z₀ a b ξ ha hab hξ hξle hAnn hAnchor hGrad
  exact (hArea hΩ hu hCR ha hab hξ hξle hAnn hAnchor hGrad).2.2

/-- A finite annulus with one actual outer anchor either has arbitrarily
small entire area or has a definite positive local area at a genuinely
intermediate neck centre and at one quarter of its distance to the child
centre. Padded geometry places that whole ball inside the original
equation domain. -/
theorem exists_interior_neck_small_area_or_charged_ball
    (hω : form.IsSymplectic) (hJ : form.Tames J)
    {e : M → W} (he : IsEmbedding e) (hei : IsImmersion I 𝓘(ℝ,W) ∞ e)
    {K : Set M} (hK : IsCompact K) (p : M) {θ : ℝ} (hθ : 0 < θ) :
    ∃ η > 0, ∃ δ > 0,
      ∀ {u : ℂ → M} {Ω : Set ℂ}, IsOpen Ω → ContMDiffOn IC I 3 u Ω →
        (∀ z ∈ Ω, mfderiv IC I u z Complex.I = J (u z) (mfderiv IC I u z (1 : ℂ))) →
        MapsTo u Ω K → ∀ {z₀ : ℂ} {a b : ℝ}, 0 < a → a ≤ b →
          interiorNeckAnnulus z₀ (a/2) (2*b) ⊆ Ω →
          dist (e (u (z₀ + (b : ℂ)))) (e p) < η →
          (∫ z in interiorNeckAnnulus z₀ a b, boundaryAreaDensity form u univ z) < θ ∨
          ∃ z ∈ interiorNeckAnnulus z₀ a b,
            δ ≤ ∫ w in ball z (‖z-z₀‖/4), boundaryAreaDensity form u univ w := by
  obtain ⟨η,hη,ξ₀,hξ₀,C,hC,hArea⟩ := exists_interior_neck_quadratic_area_bound hω hJ he hei p
  let ξ := min ξ₀ (√(θ/(2*C)))
  have hξ : 0 < ξ := lt_min hξ₀ (Real.sqrt_pos.2 (by positivity))
  obtain ⟨δ,hδ,hGrad⟩ := exists_interior_small_scaled_gradient hJ he hei.contMDiff hK
    (η := ξ/4) (by positivity)
  refine ⟨η,hη,δ,hδ,?_⟩
  intro u Ω hΩ hu hCR huK z₀ a b ha hab hWide hAnchor
  let S := interiorNeckAnnulus z₀ a b
  let T := interiorNeckAnnulus z₀ (a/2) (2*b)
  have hST : S ⊆ T := fun _ hz ↦ ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hSk : IsCompact T := isCompact_setOf_le_norm_sub_le _ _ _
  have hInt : IntegrableOn (boundaryAreaDensity form u univ) T := by
    refine ContinuousOn.integrableOn_compact hSk ?_
    refine ((StableExtraction.continuousOn_boundaryAreaDensity form hΩ.uniqueDiffOn
      (hu.of_le (by norm_num))).mono hWide).congr ?_
    intro z hz
    rw [boundaryAreaDensity,boundaryAreaDensity,mfderivWithin_univ,
      mfderivWithin_of_mem_nhds (hΩ.mem_nhds (hWide hz))]
  by_cases hCharge : ∃ z ∈ S, δ ≤ ∫ w in ball z (‖z-z₀‖/4), boundaryAreaDensity form u univ w
  · exact Or.inr hCharge
  left
  push Not at hCharge
  have hBound (z : ℂ) (hz : z ∈ S) : ‖z-z₀‖ * ‖fderiv ℝ (e ∘ u) z‖ ≤ ξ := by
    have hBall : closedBall z (‖z-z₀‖/4) ⊆ T := by
      intro w hw
      have hzw : ‖w-z‖ ≤ ‖z-z₀‖/4 := by simpa only [mem_closedBall,dist_eq_norm] using hw
      have hlo := norm_sub_le_norm_sub_add_norm_sub z w z₀
      have hhi := norm_sub_le_norm_sub_add_norm_sub w z z₀
      rw [norm_sub_rev z w] at hlo
      change a / 2 ≤ ‖w-z₀‖ ∧ ‖w-z₀‖ ≤ 2*b
      exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
    have hr : 0 < ‖z-z₀‖/4 := by linarith [hz.1]
    have h := hGrad hΩ hu hCR huK hr (hBall.trans hWide)
      (hInt.mono_set (ball_subset_closedBall.trans hBall)) (hCharge z hz)
    linarith
  have h := hArea hΩ hu hCR ha hab hξ.le (min_le_left _ _) (hST.trans hWide) hAnchor hBound
  have hξ' : ξ^2 ≤ θ/(2*C) := by
    have hl : ξ ≤ √(θ/(2*C)) := min_le_right _ _
    rw [← Real.sq_sqrt (by positivity : 0 ≤ θ/(2*C))]
    gcongr
  refine (le_abs_self _).trans_lt (h.trans_lt ?_)
  have hd : C*(θ/(2*C)) = θ/2 := by field_simp [hC.ne']
  linarith [mul_le_mul_of_nonneg_left hξ' hC.le]

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_interior_neck_quadratic_area_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_interior_neck_quadratic_area_bound

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_interior_neck_small_area_or_charged_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_interior_neck_small_area_or_charged_ball
