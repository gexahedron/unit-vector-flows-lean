module

public import JainFirst.TiltedTorusExplicit
public import JainFirst.Floer.V4.Cards.Generators2Branes
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import all JainFirst.Floer.V4.Cards.Generators2Branes
import all JainFirst.TiltedTorusTransverse
import all JainFirst.EquatorRelativeArea
import all JainFirst.TrineDiscArea
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Basic.Complex.Basic
import all Mathlib.Analysis.Complex.Circle

/-!
# Transversality of the actual brane parametrizations

The complementary defining-map kernels imply surjectivity of the coproduct of the
actual embedding differentials. The source manifolds are the existing compact products
of regular-level trines, edge spheres and equator circles. This supplies the map-level
transversality statement used at polygon corners.
-/

@[expose] public noncomputable section

open Function Module Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped BigOperators ContDiff Manifold

namespace JainFirst.TiltedTorus

set_option backward.isDefEq.respectTransparency false

local notation "Iₜ" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

private theorem coprod_surjective_of_disjoint
    {A B C : Type} [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup C] [Module ℝ C] [FiniteDimensional ℝ C]
    (f : A →ₗ[ℝ] C) (g : B →ₗ[ℝ] C) (hf : Injective f) (hg : Injective g)
    (hd : finrank ℝ A + finrank ℝ B = finrank ℝ C)
    (hdis : Disjoint f.range g.range) : Surjective (f.coprod g) := by
  apply LinearMap.range_eq_top.mp
  rw [LinearMap.range_coprod]
  apply Submodule.eq_top_of_disjoint _ _ _ hdis
  rw [LinearMap.finrank_range_of_inj hf, LinearMap.finrank_range_of_inj hg]
  exact hd.ge

private theorem range_le_kernel_of_comp_zero
    {A HA X B HB M C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [TopologicalSpace HA] {IA : ModelWithCorners ℝ A HA}
    [TopologicalSpace X] [ChartedSpace HA X]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace HB]
    {IB : ModelWithCorners ℝ B HB} [TopologicalSpace M] [ChartedSpace HB M]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (f : X → M) (F : M → C) (p : X) (hf : MDifferentiableAt IA IB f p)
    (hF : MDifferentiableAt IB 𝓘(ℝ, C) F (f p)) (hzero : F ∘ f = fun _ ↦ 0) :
    (mfderiv IA IB f p).range ≤ (mvfderiv IB F (f p)).ker := by
  rintro _ ⟨v, rfl⟩
  change mvfderiv IB F (f p) (mfderiv IA IB f p v) = 0
  rw [← mvfderiv_comp_apply p hF hf v, hzero, mvfderiv_const]
  rfl

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

private theorem vertexParam_injective_derivative (p : V → TrineLevel) :
    Injective (mfderiv (ModelWithCorners.pi fun _ : V ↦ Iₜ)
      (sphereProductModel (Dart E)) (vertexBraneParam G φ) p) := by
  intro u w huw
  funext v
  let π : (Dart E → UnitSphere) → TrineProduct :=
    fun q ↦ (q (φ v 0).val, q (φ v 1).val, q (φ v 2).val)
  have hπ : ContMDiff (sphereProductModel (Dart E)) I₃ ∞ π :=
    contMDiff_apply.prodMk (contMDiff_apply.prodMk contMDiff_apply)
  have hi : ContMDiff Iₜ I₃ ∞ (Subtype.val : TrineLevel → TrineProduct) :=
    isLagrangianEmbedding_trineLevel.isImmersion.contMDiff
  have he : π ∘ vertexBraneParam G φ =
      (Subtype.val : TrineLevel → TrineProduct) ∘ (fun q : V → TrineLevel ↦ q v) := by
    funext q
    simp only [comp_apply, π, vertexBraneParam_apply, trineLevelCoordinate]
    rfl
  have hd := mfderiv_comp p (hπ.mdifferentiableAt (by simp))
    ((contMDiff_vertexBraneParam G φ).mdifferentiableAt (by simp))
  rw [he, mfderiv_comp p (hi.mdifferentiableAt (by simp))
    mdifferentiableAt_apply, TauCeti.mfderiv_apply] at hd
  have hh := congrArg (mfderiv (sphereProductModel (Dart E)) I₃ π
    (vertexBraneParam G φ p)) huw
  apply isLagrangianEmbedding_trineLevel.isImmersion.mfderiv_injective (by simp) (p v)
  have hu := DFunLike.congr_fun hd u
  have hw := DFunLike.congr_fun hd w
  exact hu.trans (hh.trans hw.symm)

omit [Fintype V] in
private theorem edgeParam_injective_derivative (p : E → UnitSphere) :
    Injective (mfderiv (sphereProductModel E) (sphereProductModel (Dart E))
      (edgeBraneParam (E := E)) p) := by
  let π : (Dart E → UnitSphere) → E → UnitSphere := fun q e ↦ q (e, false)
  have hπ : ContMDiff (sphereProductModel (Dart E)) (sphereProductModel E) ∞ π :=
    contMDiff_pi_iff.2 fun _ ↦ contMDiff_apply
  exact mfderiv_injective_of_leftInverse (hπ.mdifferentiableAt (by simp))
    (contMDiff_edgeBraneParam.mdifferentiableAt (by simp)) (fun _ ↦ rfl)

private theorem equatorParam_injective_derivative (w : Circle) :
    Injective (mfderiv (𝓡 1) (𝓡 2) equatorBraneParam w) := by
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
  have he : equatorBraneParam = (roundRiemannSphere : OnePoint ℂ → UnitSphere) ∘
      (((↑) : ℂ → OnePoint ℂ) ∘ fun z : Circle ↦ (z : ℂ)) := by
    funext z
    exact (roundRiemannSphere_apply ((z : ℂ) : OnePoint ℂ)).symm
  have hfun : (fun z : ℂ ↦ ((1 * z : ℂ) : OnePoint ℂ)) =
      ((↑) : ℂ → OnePoint ℂ) := by simp
  have hcoe := hasMFDerivAt_affineMul 1 (w : ℂ)
  rw [hfun] at hcoe
  have hcid : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((↑) : ℂ → OnePoint ℂ) (w : ℂ) =
      ContinuousLinearMap.id ℝ ℂ := by
    refine hcoe.mfderiv.trans (ContinuousLinearMap.ext fun v ↦ ?_)
    change v * 1 = v
    exact mul_one v
  have hc : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((↑) : ℂ → OnePoint ℂ) (w : ℂ)) := by
    rw [hcid]
    exact Function.injective_id
  have hw : Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle ↦ (z : ℂ)) w) := by
    intro a b hab
    apply injective_mvfderiv_subtypeVal_sphere w
    exact congrArg (NormedSpace.fromTangentSpace (w : ℂ)) hab
  rw [he, mfderiv_comp w (roundRiemannSphere.mdifferentiable (by simp) _)
    (hcoe.mdifferentiableAt.comp w
      ((contMDiff_coe_sphere (n := 1) (m := ∞)).mdifferentiableAt (by simp))),
    mfderiv_comp w hcoe.mdifferentiableAt
      ((contMDiff_coe_sphere (n := 1) (m := ∞)).mdifferentiableAt (by simp))]
  have hr : Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) roundRiemannSphere
      ((w : ℂ) : OnePoint ℂ)) := by
    intro a b hab
    apply (roundRiemannSphere.mfderivToContinuousLinearEquiv
      (by simp) ((w : ℂ) : OnePoint ℂ)).injective
    have h := roundRiemannSphere.mfderivToContinuousLinearEquiv_coe
      (by simp) (x := ((w : ℂ) : OnePoint ℂ))
    exact (DFunLike.congr_fun h a).trans (hab.trans (DFunLike.congr_fun h b).symm)
  exact hr.comp (hc.comp hw)

omit [Fintype V] in
private theorem torusParam_injective_derivative (p : Dart E → Circle) :
    Injective (mfderiv (ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1)
      (sphereProductModel (Dart E)) (torusBraneParam (D := Dart E)) p) := by
  intro u w huw
  rw [mfderiv_pi (f := torusBraneParam (D := Dart E)) (fun _ ↦
    (contMDiff_equatorBraneParam.comp contMDiff_apply).mdifferentiableAt (by simp))] at huw
  funext d
  have happ : MDifferentiableAt (ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1) (𝓡 1)
      (fun x : Dart E → Circle ↦ x d) p :=
    (TauCeti.hasMFDerivAt_apply (I := fun _ : Dart E ↦ 𝓡 1) d p).mdifferentiableAt
  have hd := mfderiv_comp (f := fun x : Dart E → Circle ↦ x d)
    (g := equatorBraneParam) p (contMDiff_equatorBraneParam.mdifferentiableAt (by simp))
      happ
  have hh := congrFun huw d
  change mfderiv _ _ (equatorBraneParam ∘ fun x : Dart E → Circle ↦ x d) p u =
    mfderiv _ _ (equatorBraneParam ∘ fun x : Dart E → Circle ↦ x d) p w at hh
  rw [hd, TauCeti.mfderiv_apply] at hh
  exact equatorParam_injective_derivative (p d) hh

/-- The existing circle-product embedding followed by the explicit ambient rotation. -/
def tiltedParam (s : Dart E → ℝ) : (Dart E → Circle) → (Dart E → UnitSphere) :=
  productRotation (fun d ↦ slopeRotation (s d)) ∘ torusBraneParam

omit [Fintype V] in
/-- The tilted torus parametrization has exactly the rotated Clifford torus as its range. -/
theorem range_tiltedParam (s : Dart E → ℝ) :
    range (tiltedParam s) =
      productRotation (fun d ↦ slopeRotation (s d)) '' cliffordTorus (Dart E) := by
  rw [tiltedParam, range_comp, range_torusBraneParam]

omit [Fintype V] in
private theorem tiltedParam_smooth (s : Dart E → ℝ) :
    ContMDiff (ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1)
      (sphereProductModel (Dart E)) ∞ (tiltedParam s) :=
  (productRotation _).contMDiff.comp contMDiff_torusBraneParam

omit [Fintype V] in
private theorem tiltedParam_injective_derivative (s : Dart E → ℝ) (p : Dart E → Circle) :
    Injective (mfderiv (ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1)
      (sphereProductModel (Dart E)) (tiltedParam s) p) := by
  rw [tiltedParam, mfderiv_comp p ((productRotation _).mdifferentiable (by simp) _)
    (contMDiff_torusBraneParam.mdifferentiableAt (by simp))]
  exact ((productRotation _).isImmersion.mfderiv_injective (by simp) _).comp
    (torusParam_injective_derivative p)

omit [Fintype V] in
private theorem tiltedParam_range_le_kernel (s : Dart E → ℝ) (p : Dart E → Circle) :
    (mfderiv (ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1)
      (sphereProductModel (Dart E)) (tiltedParam s) p).range ≤
      (mvfderiv (sphereProductModel (Dart E)) (pencilEquations s) (tiltedParam s p)).ker := by
  apply range_le_kernel_of_comp_zero (tiltedParam s) (pencilEquations s) p
    ((tiltedParam_smooth s).mdifferentiableAt (by simp))
  · exact mdifferentiableAt_pi_space.2 fun i ↦ (normalLinear (s i)).mdifferentiableAt.comp _
      (sphereRead_differentiable _ i)
  · funext q
    apply (pencilEquations_eq_zero_iff s _).2
    have him : productRotation (fun d ↦ slopeRotation (s d)) ''
        cliffordTorus (Dart E) = dartTorus s := image_cliffordTorus (Dart E) s
    rw [← him, ← range_tiltedParam]
    exact mem_range_self q

private theorem vertexParam_range_le_kernel (p : V → TrineLevel) :
    (mfderiv (ModelWithCorners.pi fun _ : V ↦ Iₜ)
      (sphereProductModel (Dart E)) (vertexBraneParam G φ) p).range ≤
      (mvfderiv (sphereProductModel (Dart E)) (graphVertexSum G φ)
        (vertexBraneParam G φ p)).ker := by
  apply range_le_kernel_of_comp_zero (vertexBraneParam G φ) (graphVertexSum G φ) p
    ((contMDiff_vertexBraneParam G φ).mdifferentiableAt (by simp))
  · apply mdifferentiableAt_pi_space.2
    intro v
    simp only [graphVertexSum, Fin.sum_univ_three]
    exact ((sphereRead_differentiable _ (φ v 0).val).add
      (sphereRead_differentiable _ (φ v 1).val)).add
      (sphereRead_differentiable _ (φ v 2).val)
  · funext q
    apply (graphVertexSum_eq_zero_iff G φ _).2
    rw [← range_vertexBraneParam G φ]
    exact mem_range_self q

omit [Fintype V] in
private theorem edgeParam_range_le_kernel (p : E → UnitSphere) :
    (mfderiv (sphereProductModel E) (sphereProductModel (Dart E)) edgeBraneParam p).range ≤
      (mvfderiv (sphereProductModel (Dart E)) graphEdgeSum (edgeBraneParam p)).ker := by
  apply range_le_kernel_of_comp_zero edgeBraneParam graphEdgeSum p
    (contMDiff_edgeBraneParam.mdifferentiableAt (by simp))
  · exact mdifferentiableAt_pi_space.2 fun e ↦ (sphereRead_differentiable _ (e, false)).add
      (sphereRead_differentiable _ (e, true))
  · funext q
    apply (graphEdgeSum_eq_zero_iff _).2
    rw [← range_edgeBraneParam]
    exact mem_range_self q

/-- Complementary defining kernels give transversality of the actual vertex and torus maps.
The kernel premise is discharged by `exists_tiltedTorus` for its explicit slopes. -/
theorem vertexParam_tiltedParam_transverse (s : Dart E → ℝ) (p : V → TrineLevel)
    (q : Dart E → Circle) (hpq : vertexBraneParam G φ p = tiltedParam s q)
    (hk : IsCompl
      (mvfderiv (sphereProductModel (Dart E)) (pencilEquations s) (tiltedParam s q)).ker
      (mvfderiv (sphereProductModel (Dart E)) (graphVertexSum G φ) (tiltedParam s q)).ker) :
    Surjective ((mfderiv (ModelWithCorners.pi fun _ : V ↦ Iₜ)
      (sphereProductModel (Dart E)) (vertexBraneParam G φ) p).coprod
      (mfderiv (ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1)
        (sphereProductModel (Dart E)) (tiltedParam s) q)) := by
  apply coprod_surjective_of_disjoint _ _ (vertexParam_injective_derivative G φ p)
    (tiltedParam_injective_derivative s q)
  · have hc := Fintype.card_congr (vertexDartEquiv G φ)
    simp [finrank_pi_fintype, sphereProductModel, Fintype.card_prod] at hc ⊢
    omega
  · have hv := vertexParam_range_le_kernel G φ p
    rw [hpq] at hv
    exact hk.disjoint.symm.mono hv (tiltedParam_range_le_kernel s q)

omit [Fintype V] in
/-- Complementary defining kernels give transversality of the actual edge and torus maps. -/
theorem edgeParam_tiltedParam_transverse (s : Dart E → ℝ) (p : E → UnitSphere)
    (q : Dart E → Circle) (hpq : edgeBraneParam p = tiltedParam s q)
    (hk : IsCompl
      (mvfderiv (sphereProductModel (Dart E)) (pencilEquations s) (tiltedParam s q)).ker
      (mvfderiv (sphereProductModel (Dart E)) graphEdgeSum (tiltedParam s q)).ker) :
    Surjective ((mfderiv (sphereProductModel E) (sphereProductModel (Dart E))
      edgeBraneParam p).coprod
      (mfderiv (ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1)
        (sphereProductModel (Dart E)) (tiltedParam s) q)) := by
  apply coprod_surjective_of_disjoint _ _ (edgeParam_injective_derivative p)
    (tiltedParam_injective_derivative s q)
  · simp [finrank_pi_fintype, sphereProductModel, Dart, Fintype.card_prod]
    omega
  · have he := edgeParam_range_le_kernel p
    rw [hpq] at he
    exact hk.disjoint.symm.mono he (tiltedParam_range_le_kernel s q)

/-- Arbitrarily small explicit rotations have both exact finite intersections and transverse
actual embedding maps. No regularity, rank, or transversality hypothesis is assumed. -/
theorem exists_tiltedTorus_transverse (hc : G.Cubic) (hG : G.Loopless)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (ψ : ∀ v, Fin 3 ≃ G.Incident v) (s : Dart E → ℝ),
      let g := productRotation (fun d ↦ slopeRotation (s d))
      (∀ d, |s d| < ε) ∧
      Finite ↥(g '' cliffordTorus (Dart E) ∩ G.vertexConstraint) ∧
      Finite ↥(g '' cliffordTorus (Dart E) ∩ Graph.edgeConstraint E) ∧
      Nat.card ↥(g '' cliffordTorus (Dart E) ∩ G.vertexConstraint) = 4 ^ Fintype.card V ∧
      Nat.card ↥(g '' cliffordTorus (Dart E) ∩ Graph.edgeConstraint E) = 2 ^ Fintype.card E ∧
      (∀ p q, vertexBraneParam G ψ p = tiltedParam s q →
        Surjective ((mfderiv (ModelWithCorners.pi fun _ : V ↦ Iₜ)
          (sphereProductModel (Dart E)) (vertexBraneParam G ψ) p).coprod
          (mfderiv (ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1)
            (sphereProductModel (Dart E)) (tiltedParam s) q))) ∧
      (∀ p q, edgeBraneParam p = tiltedParam s q →
        Surjective ((mfderiv (sphereProductModel E) (sphereProductModel (Dart E))
          edgeBraneParam p).coprod
          (mfderiv (ModelWithCorners.pi fun _ : Dart E ↦ 𝓡 1)
            (sphereProductModel (Dart E)) (tiltedParam s) q))) ∧
      Isometry g ∧
      SmoothForm.mpullback g g.contMDiff (sphereProductForm (Dart E)) =
        sphereProductForm (Dart E) ∧
      SmoothAlmostComplexStructure.pullback g (potentialProductStructure (Dart E)) =
        potentialProductStructure (Dart E) := by
  obtain ⟨ψ, t, hs, hv, he, htv, hte, hω, hJ⟩ := exists_tiltedTorus G hc hG ε hε
  let s := graphSlope G ψ t
  let g := productRotation (fun d ↦ slopeRotation (s d))
  refine ⟨ψ, s, hs, Nat.finite_of_card_ne_zero (by rw [hv]; positivity),
    Nat.finite_of_card_ne_zero (by rw [he]; positivity), hv, he, ?_, ?_,
    isometry_productRotation _, hω, hJ⟩
  · intro p q hpq
    apply vertexParam_tiltedParam_transverse G ψ s p q hpq
    apply htv
    constructor
    · rw [← range_tiltedParam]; exact mem_range_self q
    · rw [← hpq, ← range_vertexBraneParam G ψ]; exact mem_range_self p
  · intro p q hpq
    apply edgeParam_tiltedParam_transverse s p q hpq
    apply hte
    constructor
    · rw [← range_tiltedParam]; exact mem_range_self q
    · rw [← hpq, ← range_edgeBraneParam]; exact mem_range_self p

end JainFirst.TiltedTorus
