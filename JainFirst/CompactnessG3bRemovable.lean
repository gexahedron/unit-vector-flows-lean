module

public import JainFirst.CompactnessG3bBootstrap
public import TauCeti.Geometry.Symplectic.JHolomorphic.WeakDerivative
import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.HigherIntegrability

/-!
# Smooth removal of an interior puncture

For a finite-energy pseudoholomorphic curve in a compact coordinate image, use the
continuous filling and weak derivative of the pinned Tau Ceti proof. Higher integrability
makes the filled equation a weak Cauchy–Riemann equation with exponent greater than two.
The interior bootstrap yields the regularity of the almost complex structure on the whole
disc. The classical equation holds at the puncture by continuity.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set Topology TopologicalSpace

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {ω : SymplecticForm V} {J₀ : AlmostComplexStructure V}
  {u : ℂ → V} {J : V → V →L[ℝ] V} {z₀ : ℂ} {R c : ℝ} {W K : Set V} {ℓ : ℕ∞}

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
open Classical in
private theorem update_eventuallyEq_of_ne {q : V} {z : ℂ} (hz : z ≠ z₀) :
    Function.update u z₀ q =ᶠ[𝓝 z] u := by
  filter_upwards [eventually_ne_nhds hz] with w hw
  exact Function.update_of_ne hw _ _

open Classical in
private theorem exists_weak_filling
    (hg : ∀ v w, ω v (J₀ w) = inner ℝ v w) (hc : 0 < c) (hR : 0 < R)
    (hW : IsOpen W) (hJ : ContDiffOn ℝ 2 J W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v)
    (hu : ContDiffOn ℝ 3 u (ball z₀ R \ {z₀}))
    (hCR : ∀ z ∈ ball z₀ R \ {z₀}, fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1))
    (huK : MapsTo u (ball z₀ R \ {z₀}) K)
    (htame : ∀ z ∈ ball z₀ R \ {z₀}, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J (u z) v))
    (henergy : IntegrableOn (fun z ↦ ‖fderiv ℝ u z 1‖ ^ 2) (ball z₀ R)) :
    ∃ q ∈ K, Tendsto u (𝓝[≠] z₀) (𝓝 q) ∧ MapsTo (Function.update u z₀ q) (ball z₀ R) K ∧
      ∃ ε > 0, ε < R ∧ ∃ p : ℝ, 2 < p ∧
        IsWeakCauchyRiemannOn (ENNReal.ofReal p) (ball z₀ ε) (fun _ ↦ J) 0
          (Function.update u z₀ q) := by
  obtain ⟨q, hq, hcont, hmaps, hweak⟩ := ω.exists_hasWeakFDerivOn_update_of_finite_energy
    hg hc hR hW hJ hK hKW hJsq hu hCR huK htame henergy
  obtain ⟨q', -, -, -, ε, hε, hεR, p, hp, hmem⟩ :=
    ω.exists_continuousOn_update_memLp_fderiv_of_finite_energy
      hg hc hR hW hJ hK hKW hJsq hu hCR huK htame henergy
  have hsub : ball z₀ ε ⊆ ball z₀ R := ball_subset_ball hεR.le
  refine ⟨q, hq, continuousAt_update_same.1 (hcont.continuousAt (ball_mem_nhds z₀ hR)), hmaps,
    ε, hε, hεR, p, hp, ?_⟩
  rw [← Opens.coe_mk (U := ball z₀ ε) (hU := isOpen_ball), isWeakCauchyRiemannOn_iff_of_isOpen]
  have hmem' : MemLp (fderiv ℝ u) (ENNReal.ofReal p) (volume.restrict (ball z₀ ε)) := by
    apply hmem.ae_eq
    filter_upwards [ae_restrict_of_ae (volume.ae_ne z₀)] with z hz
    exact (update_eventuallyEq_of_ne (u := u) (q := q') hz).fderiv_eq
  refine ⟨hcont.mono hsub, (hcont.mono hsub).memLpLoc, fderiv ℝ u,
    hweak.mono (SetLike.coe_subset_coe.1 hsub), hmem'.memLpLoc, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (volume.ae_ne z₀)] with z hz hzz
  have hz' : z ∈ ball z₀ R \ {z₀} := ⟨hsub hz, hzz⟩
  rw [Function.update_of_ne hzz, hCR z hz', hJsq _ (huK hz')]
  simp

open Classical in
/-- A finite-energy pseudoholomorphic map into a compact coordinate image extends across an
interior puncture with the regularity of the target structure, including smooth regularity.
The filled map has values in the same compact set and satisfies the classical equation at
every point of the disc. The fixed structure `J₀` identifies the inner product with the
symplectic metric, and the variable structure only needs uniform taming along the curve. -/
theorem exists_contDiffOn_update_of_finite_energy (hℓ : 2 ≤ ℓ)
    (hg : ∀ v w, ω v (J₀ w) = inner ℝ v w) (hc : 0 < c) (hR : 0 < R)
    (hW : IsOpen W) (hJ : ContDiffOn ℝ ℓ J W) (hK : IsCompact K) (hKW : K ⊆ W)
    (hJsq : ∀ x ∈ K, ∀ v, J x (J x v) = -v)
    (hu : ContDiffOn ℝ 3 u (ball z₀ R \ {z₀}))
    (hCR : ∀ z ∈ ball z₀ R \ {z₀}, fderiv ℝ u z I = J (u z) (fderiv ℝ u z 1))
    (huK : MapsTo u (ball z₀ R \ {z₀}) K)
    (htame : ∀ z ∈ ball z₀ R \ {z₀}, ∀ v, c * ‖v‖ ^ 2 ≤ ω v (J (u z) v))
    (henergy : IntegrableOn (fun z ↦ ‖fderiv ℝ u z 1‖ ^ 2) (ball z₀ R)) :
    ∃ q ∈ K, Tendsto u (𝓝[≠] z₀) (𝓝 q) ∧ MapsTo (Function.update u z₀ q) (ball z₀ R) K ∧
      ContDiffOn ℝ ℓ (Function.update u z₀ q) (ball z₀ R) ∧
      ∀ z ∈ ball z₀ R, fderiv ℝ (Function.update u z₀ q) z I =
        J (Function.update u z₀ q z) (fderiv ℝ (Function.update u z₀ q) z 1) := by
  have h2 : (2 : WithTop ℕ∞) ≤ ℓ := WithTop.coe_le_coe.2 hℓ
  obtain ⟨q, hq, hlim, hvK, ε, hε, hεR, p, hp, hweak⟩ :=
    exists_weak_filling hg hc hR hW (hJ.of_le h2) hK hKW hJsq hu hCR huK htame henergy
  let v := Function.update u z₀ q
  let B := ball z₀ R
  let P := B \ {z₀}
  have hP : IsOpen P := isOpen_ball.sdiff isClosed_singleton
  have hvu : EqOn v u P := fun _ hz => Function.update_of_ne hz.2 _ _
  have hp' : (2 : ENNReal) < ENNReal.ofReal p := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < p)).2 hp
  have hsmall : ContDiffOn ℝ ℓ v (ball z₀ ε) :=
    contDiffOn_of_isWeakCauchyRiemannOn_of_sq_eq_neg_one (Ω := ⟨_, isOpen_ball⟩)
      hp' hW hJ (fun _ hz => hKW (hvK (ball_subset_ball hεR.le hz)))
      (fun _ hz => hJsq _ (hvK (ball_subset_ball hεR.le hz))) hweak
  have hCRv (z : ℂ) (hz : z ∈ P) : fderiv ℝ v z I = J (v z) (fderiv ℝ v z 1) := by
    rw [(update_eventuallyEq_of_ne (u := u) (q := q) hz.2).fderiv_eq, hvu hz]
    exact hCR z hz
  have hoff : ContDiffOn ℝ ℓ v P :=
    contDiffOn_of_fderiv_apply_I_eq hP hW hJ ((hu.of_le (by norm_num)).congr hvu)
      (fun _ hz => hKW (hvK hz.1)) (fun _ hz => hJsq _ (hvK hz.1)) hCRv
  have hv : ContDiffOn ℝ ℓ v B := by
    intro z hz
    by_cases hzz : z = z₀
    · subst z
      exact (hsmall.contDiffAt (ball_mem_nhds z₀ hε)).contDiffWithinAt
    · exact (hoff.contDiffAt (hP.mem_nhds ⟨hz, hzz⟩)).contDiffWithinAt
  have hD : ContinuousOn (fderiv ℝ v) B :=
    hv.continuousOn_fderiv_of_isOpen isOpen_ball
      (WithTop.coe_le_coe.2 (one_le_two.trans hℓ))
  have hleft : ContinuousOn (fun z ↦ fderiv ℝ v z I) B := hD.clm_apply continuousOn_const
  have hright : ContinuousOn (fun z ↦ J (v z) (fderiv ℝ v z 1)) B :=
    (hJ.continuousOn.comp hv.continuousOn (hvK.mono_right hKW)).clm_apply
      (hD.clm_apply continuousOn_const)
  have heq : (fun z ↦ fderiv ℝ v z I) =ᵐ[volume.restrict B]
      (fun z ↦ J (v z) (fderiv ℝ v z 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (volume.ae_ne z₀)] with z hz hzz
    exact hCRv z ⟨hz, hzz⟩
  exact ⟨q, hq, hlim, hvK, hv, fun z hz =>
    Measure.eqOn_open_of_ae_eq heq isOpen_ball hleft hright hz⟩

end TauCeti.SymplecticForm
