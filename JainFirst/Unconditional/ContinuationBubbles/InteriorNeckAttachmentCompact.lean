module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentLocalization
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachment
public import TauCeti.Geometry.Symplectic.Manifold.Darboux
public import TauCeti.Geometry.Symplectic.SymplecticTransport
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-! Actual interior attachment from compact confinement, a small padded
neck, and a retained outer anchor. The Darboux chart is constructed here. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Real Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6800000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "IC" => 𝓘(ℝ, ℂ)

/-- With compact physical confinement, a sufficiently small padded neck
and one near outer anchor force exact matching of the two attaching
values. No chart confinement, neck diameter bound, or condition on the
rate of disappearance of area times the modulus is assumed. -/
theorem exists_interior_neck_attachment_of_compact_padded_area
    (hω : form.IsSymplectic) (hJ : form.Tames J)
    {e : M → W} (he : IsEmbedding e) (heS : ContMDiff I 𝓘(ℝ,W) ∞ e)
    {K : Set M} (hK : IsCompact K) (p : M) :
    ∃ η > 0, ∃ θ > 0,
      ∀ {u : ℕ → ℂ → M} {c : ℕ → ℂ} {ε ρ : ℕ → ℝ}
      (_hε : ∀ n, 0 < ε n) (_hρ : ∀ n, 0 < ρ n)
      (_hRatio : Tendsto (fun n ↦ ε n / ρ n) atTop (𝓝 0)) {a b : ℝ} (_ha : 0 < a) (_hb : 0 < b)
      (_hPadded : ∀ᶠ n in atTop, ∃ Ω : Set ℂ, IsOpen Ω ∧ ContMDiffOn IC I 3 (u n) Ω ∧
        interiorNeckAnnulus (c n) (ε n*a/2) (2*(ρ n*b)) ⊆ Ω ∧ MapsTo (u n) Ω K ∧
        (∀ z ∈ Ω, mfderiv IC I (u n) z Complex.I = J (u n z) (mfderiv IC I (u n) z (1 : ℂ))) ∧
        (∫ z in interiorNeckAnnulus (c n) (ε n*a/2) (2*(ρ n*b)),
          boundaryAreaDensity form (u n) univ z) < θ)
      (_hAnchor : ∀ᶠ n in atTop, dist (e (u n (c n + (ρ n*b : ℝ)))) (e p) < η)
      {parent child : ℝ → M} {q : M}
      (_hParent : Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 p)) (_hChild : Tendsto child atTop (𝓝 q))
      (_hOut : ∀ t ∈ Ioo 0 (2*b/3), Tendsto (fun n ↦ u n (c n + (ρ n*t : ℝ))) atTop (𝓝 (parent t)))
      (_hIn : ∀ R ≥ 2*a, Tendsto (fun n ↦ u n (c n + (ε n*R : ℝ))) atTop (𝓝 (child R))),
      p = q := by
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
  obtain ⟨η,hη,θ,hθ,hLocalize⟩ := exists_interior_neck_darboux_localization hJ he heS hK
    ψ ω₀ J₀ hg hDarboux hKc hKW hp' hpN
  obtain ⟨δ,hδ,hMatch⟩ := interior_neck_attachment_of_darboux_confinement hJ ψ ω₀ J₀ hg hDarboux hKc hKW
  refine ⟨η,hη,min θ δ,lt_min hθ hδ,?_⟩
  intro u c ε ρ hε hρ hRatio a b ha hb hPadded hAnchor parent child q hParent hChild hOut hIn
  have hModulus : ∀ᶠ n in atTop, ε n*a ≤ ρ n*b := by
    have hh : Tendsto (fun n ↦ (ε n / ρ n)*a) atTop (𝓝 (0 : ℝ)) := by
      simpa only [zero_mul] using hRatio.mul_const a
    filter_upwards [hh.eventually (gt_mem_nhds hb)] with n hn
    have heq : (ε n*a)/ρ n = (ε n/ρ n)*a := by ring
    rw [← heq] at hn
    simpa only [mul_comm b (ρ n)] using ((div_lt_iff₀ (hρ n)).1 hn).le
  refine hMatch hε hρ hRatio ha hb ?_ hParent hChild hOut hIn
  filter_upwards [hPadded,hAnchor,hModulus] with n hn hAnc hab
  obtain ⟨Ω,hΩ,hu,hWide,huK,hCR,hMass⟩ := hn
  let S := interiorNeckAnnulus (c n) (ε n*a) (ρ n*b)
  let T := interiorNeckAnnulus (c n) (ε n*a/2) (2*(ρ n*b))
  have hST : S ⊆ T := fun _ hz ↦
    ⟨by linarith [hz.1,mul_pos (hε n) ha],by linarith [hz.2,mul_pos (hρ n) hb]⟩
  obtain ⟨hMap,hKmap⟩ := hLocalize hΩ hu hCR huK (mul_pos (hε n) ha) hab hWide hAnc
    (hMass.trans_le (min_le_left _ _))
  let Ω' := Ω ∩ u n ⁻¹' ψ.source
  have hΩ' : IsOpen Ω' := hu.continuousOn.isOpen_inter_preimage hΩ ψ.open_source
  have hTc : IsCompact T := isCompact_setOf_le_norm_sub_le _ _ _
  have hInt : IntegrableOn (boundaryAreaDensity form (u n) univ) T := by
    refine ContinuousOn.integrableOn_compact hTc ?_
    refine ((StableExtraction.continuousOn_boundaryAreaDensity form hΩ.uniqueDiffOn
      (hu.of_le (by norm_num))).mono hWide).congr ?_
    intro z hz
    rw [boundaryAreaDensity,boundaryAreaDensity,mfderivWithin_univ,
      mfderivWithin_of_mem_nhds (hΩ.mem_nhds (hWide hz))]
  have hNonneg (z : ℂ) (hz : z ∈ T) : 0 ≤ boundaryAreaDensity form (u n) univ z := by
    rw [boundaryAreaDensity,mfderivWithin_univ,hCR _ (hWide hz)]
    by_cases hh : mfderiv IC I (u n) z (1 : ℂ) = 0
    · simp [hh]
    · exact ((SmoothTwoForm.tames_iff.1 hJ) _ _ hh).le
  have hM' := setIntegral_mono_set hInt (ae_restrict_of_forall_mem hTc.measurableSet hNonneg)
    hST.eventuallySubset
  exact ⟨Ω',hΩ',hu.mono inter_subset_left,fun _ hz ↦ hz.2,
    fun z hz ↦ ⟨hWide (hST hz),hMap hz⟩,hKmap,
    fun z hz ↦ hCR z hz.1,hM'.trans_lt (hMass.trans_le (min_le_right _ _))⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_interior_neck_attachment_of_compact_padded_area' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_interior_neck_attachment_of_compact_padded_area
