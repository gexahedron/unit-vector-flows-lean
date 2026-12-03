module

public import JainFirst.Floer.MinimalDiscAutomorphismDirections
public import TauCeti.Analysis.Complex.Conformal.BlaschkeProduct

/-!
# Actual closed-disc automorphisms realizing the source orbit

The three infinitesimal directions are realized by the Möbius and rotation
formulas on the complete closed source. The inverse identities include the
boundary circle, not merely the open disc. No quotient chart on a Sobolev
mapping space is asserted here.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Floer.DiscAutomorphism

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem leftInvOn_blaschkeFactor_closed {a : ℂ} (ha : ‖a‖ < 1) :
    LeftInvOn (blaschkeFactor (-a)) (blaschkeFactor a) closedDisc := by
  have hi : EqOn (blaschkeFactor (-a) ∘ blaschkeFactor a) id openDisc := by
    intro z hz
    change blaschkeFactor (-a) (blaschkeFactor a z) = z
    rw [blaschkeFactor_of_norm_lt_one (by simpa only [norm_neg] using ha),
      blaschkeFactor_of_norm_lt_one ha]
    exact leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha hz
  have hmap : MapsTo (blaschkeFactor a) closedDisc closedDisc := by
    intro z hz
    exact mem_closedBall_zero_iff.2
      (norm_blaschkeFactor_le_one ha.le (mem_closedBall_zero_iff.1 hz))
  apply hi.of_subset_closure
    ((analyticOnNhd_blaschkeFactor (-a)).continuousOn.comp
      (analyticOnNhd_blaschkeFactor a).continuousOn hmap)
    continuous_id.continuousOn ball_subset_closedBall
  rw [closure_ball (0 : ℂ) one_ne_zero]

/-- The Möbius factor as a genuine automorphism of the closed source. -/
@[expose] def moebius (a : ℂ) (ha : ‖a‖ < 1) : DiscAutomorphism where
  toFun := blaschkeFactor a
  invFun := blaschkeFactor (-a)
  inverse := ⟨leftInvOn_blaschkeFactor_closed ha, by
    simpa only [neg_neg] using leftInvOn_blaschkeFactor_closed
      (a := -a) (by simpa only [norm_neg] using ha)⟩
  interior := fun z hz ↦ mem_ball_zero_iff.2
    (norm_blaschkeFactor_lt_one ha (mem_ball_zero_iff.1 hz))
  interior_inv := fun z hz ↦ mem_ball_zero_iff.2
    (norm_blaschkeFactor_lt_one (by simpa only [norm_neg] using ha)
      (mem_ball_zero_iff.1 hz))
  boundary := fun z hz ↦ mem_sphere_zero_iff_norm.2
    (norm_blaschkeFactor_eq_one ha.le (mem_sphere_zero_iff_norm.1 hz))
  boundary_inv := fun z hz ↦ mem_sphere_zero_iff_norm.2
    (norm_blaschkeFactor_eq_one (by simpa only [norm_neg] using ha.le)
      (mem_sphere_zero_iff_norm.1 hz))
  continuous := (analyticOnNhd_blaschkeFactor a).continuousOn
  continuous_inv := (analyticOnNhd_blaschkeFactor (-a)).continuousOn
  holomorphic := ((analyticOnNhd_blaschkeFactor a).differentiableOn).mono
    ball_subset_closedBall
  holomorphic_inv := ((analyticOnNhd_blaschkeFactor (-a)).differentiableOn).mono
    ball_subset_closedBall

/-- A source rotation, with its inverse on the closed source. -/
@[expose] def rotation (θ : ℝ) : DiscAutomorphism where
  toFun z := Complex.exp ((θ : ℂ) * Complex.I) * z
  invFun z := Complex.exp (-((θ : ℂ) * Complex.I)) * z
  inverse := ⟨fun z _ ↦ by simp [Complex.exp_neg], fun z _ ↦ by simp [Complex.exp_neg]⟩
  interior := fun z hz ↦ by
    simpa only [mem_ball_zero_iff, norm_mul, norm_exp_ofReal_mul_I, one_mul] using hz
  interior_inv := fun z hz ↦ by
    simpa only [mem_ball_zero_iff, norm_mul, ← neg_mul, ← ofReal_neg,
      norm_exp_ofReal_mul_I, one_mul] using hz
  boundary := fun z hz ↦ by
    simpa only [mem_sphere_zero_iff_norm, norm_mul, norm_exp_ofReal_mul_I, one_mul] using hz
  boundary_inv := fun z hz ↦ by
    simpa only [mem_sphere_zero_iff_norm, norm_mul, ← neg_mul, ← ofReal_neg,
      norm_exp_ofReal_mul_I, one_mul] using hz
  continuous := (continuous_const.mul continuous_id).continuousOn
  continuous_inv := (continuous_const.mul continuous_id).continuousOn
  holomorphic := differentiableOn_id.const_mul _
  holomorphic_inv := differentiableOn_id.const_mul _

/-- The Möbius source automorphism is smooth up to the entire boundary. -/
theorem contDiffOn_moebius (a : ℂ) (ha : ‖a‖ < 1) :
    ContDiffOn ℝ ∞ (moebius a ha).toFun closedDisc :=
  ((analyticOnNhd_blaschkeFactor a).contDiffOn_of_completeSpace).restrict_scalars ℝ

/-- The rotation source automorphism is smooth up to the entire boundary. -/
theorem contDiffOn_rotation (θ : ℝ) :
    ContDiffOn ℝ ∞ (rotation θ).toFun closedDisc :=
  (contDiff_const.mul contDiff_id).contDiffOn

/-- For every sufficiently small path parameter the rational/rotation formula
is the value of an actual closed-disc automorphism. -/
theorem exists_infinitesimalPath_realization (a : ℂ × ℝ) (t : ℝ)
    (ht : ‖(t : ℂ) * a.1‖ < 1) :
    ∃ f : DiscAutomorphism, f.toFun = infinitesimalPath a t := by
  let f := (moebius (-((t : ℂ) * a.1)) (by simpa only [norm_neg] using ht)).trans
    (rotation (t * a.2))
  refine ⟨f, funext fun z ↦ ?_⟩
  change Complex.exp (((t * a.2 : ℝ) : ℂ) * Complex.I) *
    blaschkeFactor (-((t : ℂ) * a.1)) z = _
  rw [blaschkeFactor_of_norm_lt_one (by simpa only [norm_neg] using ht)]
  simp only [infinitesimalPath, map_neg, map_mul, conj_ofReal, neg_mul,
    sub_neg_eq_add, ofReal_mul]

/-- The realized closed-source path is smooth at the boundary, so it acts
on the native smooth-disc carrier, rather than only continuous source maps. -/
theorem exists_smooth_infinitesimalPath_realization (a : ℂ × ℝ) (t : ℝ)
    (ht : ‖(t : ℂ) * a.1‖ < 1) :
    ∃ f : DiscAutomorphism, f.toFun = infinitesimalPath a t ∧
      ContDiffOn ℝ ∞ f.toFun closedDisc := by
  let f := (moebius (-((t : ℂ) * a.1)) (by simpa only [norm_neg] using ht)).trans
    (rotation (t * a.2))
  refine ⟨f, ?_, ?_⟩
  · funext z
    change Complex.exp (((t * a.2 : ℝ) : ℂ) * Complex.I) *
      blaschkeFactor (-((t : ℂ) * a.1)) z = infinitesimalPath a t z
    rw [blaschkeFactor_of_norm_lt_one (by simpa only [norm_neg] using ht)]
    simp only [infinitesimalPath, map_neg, map_mul, conj_ofReal, neg_mul,
      sub_neg_eq_add, ofReal_mul]
  · exact (contDiffOn_rotation (t * a.2)).comp
      (contDiffOn_moebius _ _) (moebius _ _).mapsTo_closed

/-- The path is realized on a neighbourhood of its identity parameter. -/
theorem eventually_infinitesimalPath_realization (a : ℂ × ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ f : DiscAutomorphism, f.toFun = infinitesimalPath a t := by
  have hn : ∀ᶠ t : ℝ in 𝓝 0, ‖(t : ℂ) * a.1‖ < 1 :=
    ((continuous_ofReal.mul continuous_const).norm.continuousAt).eventually
      (gt_mem_nhds (by simp))
  filter_upwards [hn] with t ht
  exact exists_infinitesimalPath_realization a t ht

end JainFirst.Floer.DiscAutomorphism

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {L : Set M} {u : Disc I L}

/-- The actual source-orbit directions as a real-linear map into the native
pullback tangent fields. -/
@[expose] def Disc.infinitesimalReparametrizationLinear (u : Disc I L) :
    (ℂ × ℝ) →ₗ[ℝ] ((z : openDisc) → TangentSpace I (u z)) where
  toFun := u.infinitesimalReparametrization
  map_add' a b := by
    funext z
    unfold Disc.infinitesimalReparametrization
    rw [show DiscAutomorphism.infinitesimalField (a + b) z =
      DiscAutomorphism.infinitesimalField a z + DiscAutomorphism.infinitesimalField b z by
        simp [DiscAutomorphism.infinitesimalField, add_mul, sub_eq_add_neg]
        ring]
    exact map_add _ _ _
  map_smul' r a := by
    funext z
    unfold Disc.infinitesimalReparametrization
    rw [show DiscAutomorphism.infinitesimalField (r • a) z =
      r • DiscAutomorphism.infinitesimalField a z by
        simp [DiscAutomorphism.infinitesimalField, Complex.real_smul]
        ring]
    exact map_smul _ _ _

/-- The source orbit of every simple native disc has precisely three real
infinitesimal dimensions, realized by actual closed-disc automorphisms above. -/
theorem Disc.Simple.finrank_infinitesimalOrbit (hu : u.Simple) :
    Module.finrank ℝ u.infinitesimalReparametrizationLinear.range = 3 := by
  rw [LinearMap.finrank_range_of_inj hu.injective_infinitesimalReparametrization]
  simp [Module.finrank_prod, Complex.finrank_real_complex]

end JainFirst.Floer
