module

public import JainFirst.LagrangianBoundaryEnergy
import TauCeti.Geometry.Symplectic.Darboux.Immersion
import Mathlib.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.Calculus.DifferentialForm.Const
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Symplectic.ContinuousAlternatingMap
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.ModelSpace
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Relative Darboux coordinates along a Lagrangian

The form in an adapted chart and its value at the center agree on the flat boundary plane.
Relative Darboux gives a symplectic correction fixing that plane locally. Its differential
at the center can be removed by a linear symplectomorphism fixing the plane, so the center
normalization of the almost complex structure is preserved. An orthonormal basis for the
induced metric on the real plane then gives the standard symplectic form.
-/

public noncomputable section

open Filter Manifold Metric Module Set TauCeti
open scoped ContDiff InnerProductSpace Manifold Topology

namespace JainFirst

private theorem finrank_boundaryPlane (n : ℕ) : finrank ℝ (boundaryPlane n) = n := by
  let G := EuclideanSpace ℝ (Fin n)
  let A : G ≃ₗ[ℝ] boundaryPlane n :=
    { toFun := fun x ↦ ⟨WithLp.toLp 2 (x, 0), mem_boundaryPlane.mpr rfl⟩
      invFun := fun x ↦ x.1.ofLp.1
      map_add' := fun x y ↦ by
        apply Subtype.ext
        change WithLp.toLp 2 (x + y, (0 : G)) = WithLp.toLp 2 ((x, 0) + (y, 0))
        simp
      map_smul' := fun a x ↦ by
        apply Subtype.ext
        change WithLp.toLp 2 (a • x, (0 : G)) = WithLp.toLp 2 (a • (x, 0))
        simp
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ by
        apply Subtype.ext
        apply WithLp.ofLp_injective (p := 2)
        exact Prod.ext rfl (mem_boundaryPlane.mp x.2).symm }
  rw [← A.finrank_eq]
  simp [G, finrank_euclideanSpace]

private theorem finrank_boundaryCoordinates (n : ℕ) :
    finrank ℝ (BoundaryCoordinates n) = 2 * n := by
  rw [(WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n))).finrank_eq, finrank_prod]
  simp [finrank_euclideanSpace, two_mul]

private theorem mfderiv_model_apply {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f : V → W) (x v : V) :
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) f x v : W) = fderiv ℝ f x v := by
  rw [mfderiv_eq_fderiv]
  rfl

private theorem fderiv_model_eq {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f : V → W) (x : V) :
    fderiv ℝ f x = (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, W) f x : V →L[ℝ] W) :=
  ContinuousLinearMap.ext fun v ↦ (mfderiv_model_apply f x v).symm

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ F]
  [I'.Boundaryless] [IsManifold I' ∞ N] in
private theorem boundaryChartForm_apply_eq_zero {form : SmoothTwoForm I M}
    (hω : form.IsNondegenerate) {i : N → M} (hL : hω.IsLagrangianEmbedding I' i)
    {ψ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates (finrank ℝ F))
        M (BoundaryCoordinates (finrank ℝ F)) ∞}
    (hψ : ψ.toOpenPartialHomeomorph.IsImage (range i) (boundaryPlane (finrank ℝ F)))
    {z : BoundaryCoordinates (finrank ℝ F)} (hz : z ∈ ψ.target)
    (hzL : z ∈ boundaryPlane (finrank ℝ F)) {v w : BoundaryCoordinates (finrank ℝ F)}
    (hv : v ∈ boundaryPlane (finrank ℝ F)) (hw : w ∈ boundaryPlane (finrank ℝ F)) :
    boundaryChartForm form ψ z ![v, w] = 0 := by
  let n := finrank ℝ F
  let V := BoundaryCoordinates n
  let P := boundaryPlane n
  obtain ⟨q, hq⟩ := (hψ.symm hz).mpr hzL
  have hqs : i q ∈ ψ.source := hq ▸ ψ.map_target hz
  have hqz : ψ (i q) = z := by rw [hq]; exact ψ.right_inv hz
  let f : N → V := ψ ∘ i
  have hdi := (hL.isImmersion.contMDiff q).mdifferentiableAt (by simp)
  have hdψ := ψ.mdifferentiableAt (by simp) hqs
  have hdf : MDifferentiableAt I' 𝓘(ℝ, V) f q := hdψ.comp q hdi
  let D : TangentSpace I' q →L[ℝ] V := mfderiv I' 𝓘(ℝ, V) f q
  let S : V →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.snd ℝ _ _).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap
  have hDf : D = (mfderiv I 𝓘(ℝ, V) ψ (i q)).comp (mfderiv I' I i q) :=
    mfderiv_comp q hdψ hdi
  have hDinj : Function.Injective D := hDf ▸ (ψ.isInvertible_mfderiv (by simp) hqs).injective.comp
    (hL.isImmersion.mfderiv_injective (by simp) q)
  have hS : S ∘ f =ᶠ[𝓝 q] fun _ ↦ 0 := by
    filter_upwards [hdi.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hqs)] with y hy
    exact mem_boundaryPlane.mp ((hψ hy).mpr (mem_range_self y))
  have hSdiff := hS.mfderiv_eq (I := I') (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
  have hdS : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) S (f q) :=
    S.differentiableAt.mdifferentiableAt
  rw [mfderiv_comp q hdS hdf, mfderiv_const, ContinuousLinearMap.comp_zero,
    ← fderiv_model_eq, S.fderiv] at hSdiff
  have hDle : LinearMap.range D.toLinearMap ≤ P := by
    rintro _ ⟨a, rfl⟩
    exact mem_boundaryPlane.mpr (DFunLike.congr_fun hSdiff a)
  have hDrange : LinearMap.range D.toLinearMap = P :=
    Submodule.eq_of_le_of_finrank_eq hDle
      ((LinearMap.finrank_range_of_inj hDinj).trans (finrank_boundaryPlane n).symm)
  obtain ⟨a, ha⟩ := (show v ∈ LinearMap.range D.toLinearMap from hDrange.symm ▸ hv)
  obtain ⟨b, hb⟩ := (show w ∈ LinearMap.range D.toLinearMap from hDrange.symm ▸ hw)
  rw [← ha, ← hb, ← hqz]
  change boundaryChartForm form ψ (ψ (i q)) ![D a, D b] = 0
  rw [hDf]
  change boundaryChartForm form ψ (ψ (i q))
    ![mfderiv I 𝓘(ℝ, V) ψ (i q) (mfderiv I' I i q a),
      mfderiv I 𝓘(ℝ, V) ψ (i q) (mfderiv I' I i q b)] = 0
  rw [boundaryChartForm_apply_mfderiv form ψ hqs]
  exact SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff.mp
    hL.isLagrangianMap.isIsotropicMap q a b

/-- Relative Darboux coordinates for a compatible structure. In the resulting centered chart
the symplectic form is constant, the embedded Lagrangian is the real coordinate plane and
the almost complex structure at the center is multiplication by the imaginary unit. -/
theorem exists_lagrangianBoundaryDarbouxChart {form : SmoothTwoForm I M}
    (hω : form.IsSymplectic) {J : SmoothAlmostComplexStructure I M} (hJ : form.Compatible J)
    {i : N → M} (hL : hω.isNondegenerate.IsLagrangianEmbedding I' i) (p : N) :
    ∃ (ψ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates (finrank ℝ F))
        M (BoundaryCoordinates (finrank ℝ F)) ∞)
      (form₀ : SymplecticForm (BoundaryCoordinates (finrank ℝ F))),
      i p ∈ ψ.source ∧ ψ (i p) = 0 ∧
      ψ.toOpenPartialHomeomorph.IsImage (range i) (boundaryPlane (finrank ℝ F)) ∧
      form₀.IsLagrangian (boundaryPlane (finrank ℝ F)) ∧
      (∀ z ∈ ψ.target, ∀ v w, boundaryChartForm form ψ z ![v, w] = form₀ v w) ∧
      J.chartPushforward ψ.toOpenPartialHomeomorph 0 = boundaryStandardComplex (finrank ℝ F) := by
  let n := finrank ℝ F
  let V := BoundaryCoordinates n
  let P := boundaryPlane n
  obtain ⟨χ, hx, hχ₀, hχL, -, hχJ⟩ :=
    exists_lagrangianBoundaryChart hω.isNondegenerate hJ.tames hL p
  let σ := boundaryChartForm form χ
  have h₀ : (0 : V) ∈ χ.target := hχ₀ ▸ χ.map_source hx
  have hσ := contDiffOn_boundaryChartForm form χ
  have hσd (z : V) (hz : z ∈ χ.target) : extDeriv σ z = 0 :=
    hω.isClosed.extDeriv_mpullback_eq_zero
      ((χ.symm.contMDiffOn.contMDiffAt (χ.open_target.mem_nhds hz)).of_le (by simp))
  have hσL (z : V) (hz : z ∈ χ.target) (hzL : z ∈ P) (v w : P) :
      σ z ![↑v, ↑w] = 0 :=
    boundaryChartForm_apply_eq_zero hω.isNondegenerate hL hχL hz hzL v.2 w.2
  obtain ⟨a, b, ha, hb, hab⟩ := exists_boundaryChart_energy_bounds hJ.tames χ
    (K := {(0 : V)}) isCompact_singleton (singleton_subset_iff.2 h₀)
  have hnd (v : V) (hv : ∀ w, σ 0 ![v, w] = 0) : v = 0 := by
    by_contra h
    have hle := (hab 0 (mem_singleton 0) v).1
    rw [hv] at hle
    exact (not_le_of_gt (mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr h)))) hle
  let form₀ := SymplecticForm.ofContinuousAlternatingMap (σ 0) hnd
  have hform₀ : form₀.IsLagrangian P := by
    apply SymplecticForm.IsIsotropic.isLagrangian_of_finrank
    · refine SymplecticForm.isIsotropic_iff.mpr fun v hv w hw ↦ ?_
      exact (SymplecticForm.ofContinuousAlternatingMap_apply (σ 0) hnd v w).trans
        (hσL 0 h₀ P.zero_mem ⟨v, hv⟩ ⟨w, hw⟩)
    · rw [finrank_boundaryPlane, finrank_boundaryCoordinates]
  -- The local relative Darboux theorem is applied to the linear inclusion of the real plane.
  let g := P.subtypeL
  have hg₀ : g 0 = (0 : V) := map_zero _
  have hgt : g 0 ∈ χ.target := hg₀ ▸ h₀
  have hgopen : ∀ᶠ y : P in 𝓝 0, g y ∈ χ.target :=
    g.continuous.continuousAt.preimage_mem_nhds (χ.open_target.mem_nhds hgt)
  have hgIso : ∀ᶠ y : P in 𝓝 0,
      (σ (g y)).compContinuousLinearMap (fderiv ℝ g y) =
        (σ 0).compContinuousLinearMap (fderiv ℝ g y) := by
    filter_upwards [hgopen] with y hy
    rw [g.fderiv]
    ext v
    have hv : (⇑g ∘ v) = ![g (v 0), g (v 1)] := by
      funext j
      fin_cases j <;> rfl
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply, hv]
    exact (hσL _ hy y.2 (v 0) (v 1)).trans (hσL 0 h₀ P.zero_mem (v 0) (v 1)).symm
  obtain ⟨Φ, hΦ₀, hfix, hpull⟩ :=
    exists_partialDiffeomorph_fix_immersion_compContinuousLinearMap_fderiv_eq
      (r := (⊤ : ℕ∞)) (ω₀ := fun _ ↦ σ 0) (ω₁ := σ) le_top χ.open_target hgt
      contDiffOn_const hσ (fun z _ ↦ congrFun
        (ContinuousAlternatingMap.extDeriv_const (σ 0)) z) hσd
      (Eventually.of_forall fun _ ↦ g.contDiff.contDiffAt)
      (by rw [g.fderiv]; exact Subtype.val_injective) hgIso hnd (by rwa [hg₀])
  rw [hg₀] at hΦ₀
  have hΦfix₀ : Φ 0 = 0 := by
    simpa only [hg₀] using hfix.self_of_nhds
  -- The first derivative of the correction is linear symplectic and fixes the real plane.
  let A : V ≃L[ℝ] V :=
    (Φ.isLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, V) (n := ∞) hΦ₀).mfderivToContinuousLinearEquiv
      (by simp)
  have hA : A.toContinuousLinearMap = fderiv ℝ Φ 0 := by
    rw [fderiv_model_eq]
    rfl
  have hAfix (v : V) (hv : v ∈ P) : A v = v := by
    change (Φ ∘ g : P → V) =ᶠ[𝓝 0] g at hfix
    have hd := hfix.fderiv_eq (𝕜 := ℝ)
    have hdiff : DifferentiableAt ℝ Φ (g 0) :=
      hg₀.symm ▸ (Φ.mdifferentiableAt (by simp) hΦ₀).differentiableAt
    rw [fderiv_comp 0 hdiff g.differentiableAt, g.fderiv, hg₀, ← hA] at hd
    exact DFunLike.congr_fun hd (⟨v, hv⟩ : P)
  have hAinvfix (v : V) (hv : v ∈ P) : A.symm v = v :=
    A.symm_apply_eq.mpr (hAfix v hv).symm
  have hApull : (σ 0).compContinuousLinearMap A.toContinuousLinearMap = σ 0 := by
    simpa only [hΦfix₀, hA] using hpull 0 hΦ₀
  have hAinvpull : (σ 0).compContinuousLinearMap A.symm.toContinuousLinearMap = σ 0 := by
    ext v
    have h := congrArg (fun f : V [⋀^Fin 2]→L[ℝ] ℝ ↦ f (fun j ↦ A.symm (v j))) hApull
    simpa only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousLinearEquiv.coe_coe, Function.comp_def,
      ContinuousLinearEquiv.apply_symm_apply] using h.symm
  let t : PartialDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) V V ∞ :=
    { toPartialEquiv := A.symm.toHomeomorph.toPartialEquiv
      open_source := isOpen_univ
      open_target := isOpen_univ
      contMDiffOn_toFun := A.symm.contDiff.contMDiff.contMDiffOn
      contMDiffOn_invFun := A.contDiff.contMDiff.contMDiffOn }
  let Ψ := t.trans Φ
  have hΨs {z : V} : z ∈ Ψ.source ↔ A.symm z ∈ Φ.source := by
    rw [PartialDiffeomorph.trans_source]
    change z ∈ univ ∩ (A.symm ⁻¹' Φ.source) ↔ _
    simp only [univ_inter, mem_preimage]
  have hΨ : (Ψ : V → V) = Φ ∘ A.symm := by
    rw [PartialDiffeomorph.coe_trans]
    rfl
  have hΨ₀ : Ψ 0 = 0 := by simp [hΨ, hΦfix₀]
  have hΨD (z : V) (hz : z ∈ Ψ.source) :
      fderiv ℝ Ψ z = (fderiv ℝ Φ (A.symm z)).comp A.symm.toContinuousLinearMap := by
    have hd : DifferentiableAt ℝ Φ (A.symm z) :=
      (Φ.mdifferentiableAt (by simp) (hΨs.mp hz)).differentiableAt
    rw [hΨ, fderiv_comp z hd A.symm.differentiableAt, ← ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.fderiv]
  have hΨD₀ : fderiv ℝ Ψ 0 = ContinuousLinearMap.id ℝ V := by
    rw [hΨD 0 (hΨs.mpr (by simpa using hΦ₀)), A.symm.map_zero, ← hA]
    ext v
    exact A.apply_symm_apply v
  have hΨpull (z : V) (hz : z ∈ Ψ.source) :
      (σ (Ψ z)).compContinuousLinearMap (fderiv ℝ Ψ z) = σ 0 := by
    rw [hΨD z hz, hΨ, Function.comp_apply,
      ← ContinuousAlternatingMap.compContinuousLinearMap_compContinuousLinearMap,
      hpull _ (hΨs.mp hz), hAinvpull]
  have hΨfix : ∀ᶠ y : P in 𝓝 0, Ψ (y : V) = y := by
    filter_upwards [hfix] with y hy
    rw [hΨ, Function.comp_apply, hAinvfix y y.2]
    exact hy
  obtain ⟨R, hR, hRfix⟩ := Metric.eventually_nhds_iff_ball.mp hΨfix
  have hfix' (z : V) (hz : z ∈ ball 0 R) (hzL : z ∈ P) : Ψ z = z :=
    hRfix (⟨z, hzL⟩ : P) (by
      rw [mem_ball, dist_zero_right]
      change ‖z‖ < R
      simpa only [dist_zero_right] using mem_ball.mp hz)
  let B := Ψ.source ∩ ball (0 : V) R
  have hB : IsOpen B := Ψ.open_source.inter isOpen_ball
  let U := B ∩ Ψ ⁻¹' B
  have hU : IsOpen U :=
    (Ψ.contMDiffOn.continuousOn.mono inter_subset_left).isOpen_inter_preimage hB hB
  let Θ := Ψ.restrOpen U hU
  have hΘ (z : V) : Θ z = Ψ z :=
    congrFun (Ψ.coe_restrOpen hU) z
  have hΘs {z : V} : z ∈ Θ.source ↔ z ∈ B ∧ Ψ z ∈ B := by
    rw [PartialDiffeomorph.restrOpen_source]
    exact ⟨fun hz ↦ hz.2, fun hz ↦ ⟨hz.1.1, hz⟩⟩
  have hΘ₀ : 0 ∈ Θ.source := by
    have hB₀ : 0 ∈ B := ⟨hΨs.mpr (by simpa using hΦ₀), mem_ball_self hR⟩
    exact hΘs.mpr ⟨hB₀, hΨ₀.symm ▸ hB₀⟩
  have hΘL (z : V) (hz : z ∈ Θ.source) : Θ z ∈ P ↔ z ∈ P := by
    obtain ⟨hzB, hΨzB⟩ := hΘs.mp hz
    rw [hΘ]
    constructor
    · intro hw
      have hsame : z = Ψ z := Ψ.toOpenPartialHomeomorph.injOn hzB.1 hΨzB.1
        (hfix' (Ψ z) hΨzB.2 hw).symm
      rwa [hsame]
    · intro hv
      rwa [hfix' z hzB.2 hv]
  let η := Θ.trans χ.symm
  let ψ := η.symm
  have hη₀ : 0 ∈ η.source := by
    rw [PartialDiffeomorph.trans_source]
    refine ⟨hΘ₀, ?_⟩
    change Θ 0 ∈ χ.target
    rw [hΘ, hΨ₀]
    exact h₀
  have hηx : η 0 = i p := by
    rw [PartialDiffeomorph.coe_trans, Function.comp_apply, hΘ, hΨ₀, ← hχ₀]
    exact χ.left_inv hx
  have hpψ : i p ∈ ψ.source := hηx ▸ η.map_source hη₀
  have hψ₀ : ψ (i p) = 0 := hηx ▸ η.left_inv hη₀
  have hψL : ψ.toOpenPartialHomeomorph.IsImage (range i) (P : Set V) := by
    apply OpenPartialHomeomorph.IsImage.symm
    intro z hz
    change z ∈ η.source at hz
    rw [PartialDiffeomorph.trans_source] at hz
    have hzt : Θ z ∈ χ.target := hz.2
    change η z ∈ range i ↔ z ∈ P
    rw [PartialDiffeomorph.coe_trans, Function.comp_apply]
    exact (hχL.symm hzt).trans (hΘL z hz.1)
  refine ⟨ψ, form₀, hpψ, hψ₀, hψL, hform₀, ?_, ?_⟩
  · intro z hz v w
    change z ∈ η.source at hz
    rw [PartialDiffeomorph.trans_source] at hz
    have hzt : Θ z ∈ χ.target := hz.2
    have hdΘ := Θ.mdifferentiableAt (by simp) hz.1
    have hdχ := χ.symm.mdifferentiableAt (by simp) hzt
    have he : boundaryChartForm form ψ z =
        (σ (Θ z)).compContinuousLinearMap (fderiv ℝ Θ z) := by
      change mpullback 𝓘(ℝ, V) I η form.1 z = _
      rw [PartialDiffeomorph.coe_trans, TauCeti.mpullback_comp_at hdΘ hdχ,
        TauCeti.mpullback_apply_eq_compContinuousLinearMapCLM]
      change (σ (Θ z)).compContinuousLinearMap
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) Θ z : V →L[ℝ] V) = _
      rw [fderiv_model_eq]
      rfl
    rw [he, funext hΘ, hΨpull z ((hΘs.mp hz.1).1.1)]
    exact (SymplecticForm.ofContinuousAlternatingMap_apply (σ 0) hnd v w).symm
  · have hηD : mfderiv 𝓘(ℝ, V) I η 0 = mfderiv 𝓘(ℝ, V) I χ.symm 0 := by
      rw [PartialDiffeomorph.coe_trans, mfderiv_comp 0
        (by simpa only [hΘ, hΨ₀] using χ.symm.mdifferentiableAt (by simp) h₀)
        (Θ.mdifferentiableAt (by simp) hΘ₀),
        hΘ, hΨ₀, ← fderiv_model_eq, funext hΘ, hΨD₀]
      ext w
      rfl
    have hψD : mfderiv I 𝓘(ℝ, V) ψ (i p) = mfderiv I 𝓘(ℝ, V) χ (i p) := by
      ext v
      let w : V := mfderiv I 𝓘(ℝ, V) χ (i p) v
      have hw : mfderiv 𝓘(ℝ, V) I η 0 w = v := by
        rw [hηD]
        have hv := χ.mfderiv_symm_apply_mfderiv_apply (by simp) hx v
        rwa [hχ₀] at hv
      have hg := η.mfderiv_symm_apply_mfderiv_apply (by simp) hη₀ w
      change mfderiv I 𝓘(ℝ, V) ψ (η 0) (mfderiv 𝓘(ℝ, V) I η 0 w) = w at hg
      rw [hηx] at hg
      have h := congrArg (fun a : E ↦ (mfderiv I 𝓘(ℝ, V) ψ (i p) a : V)) hw
      exact h.symm.trans hg
    rw [← hχJ 0 ⟨h₀, P.zero_mem⟩]
    ext v
    simp only [← J.toContMDiff_chartPushforward ⊤,
      ContMDiffAlmostComplexStructure.chartPushforward_apply,
      SmoothAlmostComplexStructure.toContMDiff_apply]
    change mfderiv I 𝓘(ℝ, V) ψ (η 0) (J (η 0) (mfderiv 𝓘(ℝ, V) I η 0 v)) =
      mfderiv I 𝓘(ℝ, V) χ (χ.symm 0) (J (χ.symm 0) (mfderiv 𝓘(ℝ, V) I χ.symm 0 v))
    have hxχ : χ.symm 0 = i p := hχ₀ ▸ χ.left_inv hx
    rw [hηD, hηx, hxχ, hψD]
    rfl

private theorem exists_linearEquiv_inner_eq {G : Type*} [AddCommGroup G] [Module ℝ G]
    [FiniteDimensional ℝ G] {n : ℕ} (hn : finrank ℝ G = n)
    (g : LinearMap.BilinForm ℝ G) (hs : g.IsSymm) (hp : ∀ x, x ≠ 0 → 0 < g x x) :
    ∃ e : G ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n), ∀ x y, ⟪e x, e y⟫_ℝ = g x y := by
  let core : InnerProductSpace.Core ℝ G :=
    { inner := fun x y ↦ g x y
      conj_inner_symm := fun x y ↦ by simpa using hs.eq y x
      re_inner_nonneg := fun x ↦ by
        rcases eq_or_ne x 0 with rfl | h
        · simp
        · exact (hp x h).le
      add_left := fun x y z ↦ by simp
      smul_left := fun x y t ↦ by simp
      definite := fun x hx ↦ by
        by_contra h
        exact (hp x h).ne' hx }
  let : NormedAddCommGroup G := core.toNormedAddCommGroup
  let : InnerProductSpace.Core ℝ G := core
  let : InnerProductSpace ℝ G :=
    InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ G)
  let e := ((stdOrthonormalBasis ℝ G).reindex (finCongr hn)).repr
  exact ⟨e.toLinearEquiv, fun x y ↦ e.inner_map_map x y⟩

private theorem exists_boundaryLinear_normalization {n : ℕ}
    (form : SymplecticForm (BoundaryCoordinates n)) (hL : form.IsLagrangian (boundaryPlane n))
    (hInv : ∀ v w, form (boundaryStandardComplex n v) (boundaryStandardComplex n w) = form v w)
    (hPos : ∀ v, v ≠ 0 → 0 < form v (boundaryStandardComplex n v)) :
    ∃ A : BoundaryCoordinates n ≃L[ℝ] BoundaryCoordinates n,
      (∀ v, A v ∈ boundaryPlane n ↔ v ∈ boundaryPlane n) ∧
      (∀ v, A (boundaryStandardComplex n v) = boundaryStandardComplex n (A v)) ∧
      ∀ v w, form v w =
        ⟪(A v).ofLp.1, (A w).ofLp.2⟫_ℝ - ⟪(A v).ofLp.2, (A w).ofLp.1⟫_ℝ := by
  let G := EuclideanSpace ℝ (Fin n)
  let V := BoundaryCoordinates n
  let B : V ≃L[ℝ] G × G := WithLp.prodContinuousLinearEquiv 2 ℝ _ _
  let R := B.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ G G)
  let S := B.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ G G)
  have hRof (x : G) : (R x).ofLp = (x, 0) := rfl
  have hSof (x : G) : (S x).ofLp = (0, x) := rfl
  have hR (x : G) : R x ∈ boundaryPlane n := mem_boundaryPlane.mpr rfl
  have hJR (x : G) : boundaryStandardComplex n (R x) = S x := by
    apply B.injective
    change (boundaryStandardComplex n (R x)).ofLp = (S x).ofLp
    rw [boundaryStandardComplex_ofLp, hRof, hSof]
    simp
  have hJS (x : G) : boundaryStandardComplex n (S x) = -R x := by
    apply B.injective
    rw [map_neg]
    change (boundaryStandardComplex n (S x)).ofLp = -(R x).ofLp
    rw [boundaryStandardComplex_ofLp, hSof, hRof]
    simp
  have hRR (x y : G) : form (R x) (R y) = 0 :=
    SymplecticForm.isIsotropic_iff.mp hL.isIsotropic _ (hR x) _ (hR y)
  have hSS (x y : G) : form (S x) (S y) = 0 := by
    rw [← hJR, ← hJR, hInv]
    exact hRR x y
  let g : LinearMap.BilinForm ℝ G := form.toBilinForm.compl₁₂ R.toLinearMap S.toLinearMap
  have hswap (x y : V) : form x y = -form y x := by
    exact (form.isAlt.neg_eq y x).symm
  have hg (x y : G) : g x y = form (R x) (S y) := rfl
  have hgs : g.IsSymm := ⟨fun x y ↦ by
    change form (R x) (S y) = form (R y) (S x)
    have hx := hInv (R x) (S y)
    rw [hJR, hJS] at hx
    change (form.toBilinForm (S x)) (-R y) = _ at hx
    rw [map_neg] at hx
    change -form (S x) (R y) = form (R x) (S y) at hx
    rw [hswap (S x) (R y), neg_neg] at hx
    exact hx.symm⟩
  have hgp (x : G) (hx : x ≠ 0) : 0 < g x x := by
    have hx' : R x ≠ 0 := by
      intro h
      have h' := congrArg (fun w : V ↦ w.ofLp.1) h
      exact hx h'
    simpa only [hJR, ← hg] using hPos (R x) hx'
  have hn : finrank ℝ G = n := by simp [G, finrank_euclideanSpace]
  obtain ⟨e, he⟩ := exists_linearEquiv_inner_eq hn g hgs hgp
  let T := e.toContinuousLinearEquiv
  let A := (B.trans (T.prodCongr T)).trans B.symm
  have hA (v : V) : (A v).ofLp = (T v.ofLp.1, T v.ofLp.2) := rfl
  refine ⟨A, fun v ↦ ?_, fun v ↦ ?_, fun v w ↦ ?_⟩
  · rw [mem_boundaryPlane, mem_boundaryPlane, hA]
    exact T.map_eq_zero_iff
  · apply B.injective
    change (A (boundaryStandardComplex n v)).ofLp = (boundaryStandardComplex n (A v)).ofLp
    rw [hA, boundaryStandardComplex_ofLp, boundaryStandardComplex_ofLp, hA]
    simp
  · have hrep (z : V) : z = R z.ofLp.1 + S z.ofLp.2 := by
      apply B.injective
      rw [map_add]
      change z.ofLp = (z.ofLp.1, 0) + (0, z.ofLp.2)
      simp
      rfl
    rw [hA, hA]
    change form v w = ⟪T v.ofLp.1, T w.ofLp.2⟫_ℝ - ⟪T v.ofLp.2, T w.ofLp.1⟫_ℝ
    change form v w = ⟪e v.ofLp.1, e w.ofLp.2⟫_ℝ - ⟪e v.ofLp.2, e w.ofLp.1⟫_ℝ
    rw [he, he, hg, hg]
    conv_lhs => rw [hrep v, hrep w]
    change (form.toBilinForm (R v.ofLp.1 + S v.ofLp.2)) (R w.ofLp.1 + S w.ofLp.2) = _
    simp only [map_add, LinearMap.add_apply]
    change form (R v.ofLp.1) (R w.ofLp.1) + form (S v.ofLp.2) (R w.ofLp.1) +
      (form (R v.ofLp.1) (S w.ofLp.2) + form (S v.ofLp.2) (S w.ofLp.2)) = _
    rw [hRR, hSS, hswap (S v.ofLp.2) (R w.ofLp.1)]
    simp [sub_eq_add_neg, add_comm]
    change g w.ofLp.1 v.ofLp.2 = g v.ofLp.2 w.ofLp.1
    exact hgs.eq _ _

/-- Relative Darboux coordinates with the standard symplectic form, the real plane as boundary,
and multiplication by the imaginary unit as the structure at the center. -/
theorem exists_lagrangianBoundaryStandardDarbouxChart {form : SmoothTwoForm I M}
    (hω : form.IsSymplectic) {J : SmoothAlmostComplexStructure I M} (hJ : form.Compatible J)
    {i : N → M} (hL : hω.isNondegenerate.IsLagrangianEmbedding I' i) (p : N) :
    ∃ ψ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates (finrank ℝ F))
        M (BoundaryCoordinates (finrank ℝ F)) ∞,
      i p ∈ ψ.source ∧ ψ (i p) = 0 ∧
      ψ.toOpenPartialHomeomorph.IsImage (range i) (boundaryPlane (finrank ℝ F)) ∧
      (∀ z ∈ ψ.target, ∀ v w, boundaryChartForm form ψ z ![v, w] =
        ⟪v.ofLp.1, w.ofLp.2⟫_ℝ - ⟪v.ofLp.2, w.ofLp.1⟫_ℝ) ∧
      J.chartPushforward ψ.toOpenPartialHomeomorph 0 = boundaryStandardComplex (finrank ℝ F) := by
  let n := finrank ℝ F
  let V := BoundaryCoordinates n
  let P := boundaryPlane n
  let J₀ := boundaryStandardComplex n
  obtain ⟨χ, form₀, hp, hχ₀, hχL, hLag, hform, hχJ⟩ :=
    exists_lagrangianBoundaryDarbouxChart hω hJ hL p
  have h₀ : (0 : V) ∈ χ.target := hχ₀ ▸ χ.map_source hp
  let x := χ.symm 0
  have hx : x ∈ χ.source := χ.map_target h₀
  have hχx : χ x = 0 := χ.right_inv h₀
  let B := mfderiv 𝓘(ℝ, V) I χ.symm 0
  let D := mfderiv I 𝓘(ℝ, V) χ x
  have hBJ (v : V) : B (J₀ v) = J x (B v) := by
    have h := DFunLike.congr_fun hχJ v
    rw [← J.toContMDiff_chartPushforward ⊤,
      ContMDiffAlmostComplexStructure.chartPushforward_apply,
      SmoothAlmostComplexStructure.toContMDiff_apply] at h
    change (D (J x (B v)) : V) = J₀ v at h
    have h' := χ.mfderiv_symm_apply_mfderiv_apply (by simp) hx (J x (B v))
    rw [hχx] at h'
    exact (congrArg (fun a : V ↦ B a) h).symm.trans h'
  have hB (v w : V) : form₀ v w = form.eval₂ x (B v) (B w) := by
    rw [← hform 0 h₀, boundaryChartForm, SmoothBundleForm.eval₂_apply]
    exact TauCeti.mpullback_apply_pair (I := 𝓘(ℝ, V)) (I' := I) χ.symm form.1 0 v w
  have hInv (v w : V) : form₀ (J₀ v) (J₀ w) = form₀ v w := by
    rw [hB, hB v w, hBJ, hBJ]
    exact hJ.invariant.apply _ _ _
  have hPos (v : V) (hv : v ≠ 0) : 0 < form₀ v (J₀ v) := by
    have hBv : B v ≠ 0 := by
      intro h
      have hD : D (B v) = v := χ.mfderiv_apply_mfderiv_symm_apply (by simp) h₀ v
      rw [h, map_zero] at hD
      exact hv hD.symm
    rw [hB, hBJ]
    exact (SmoothTwoForm.tames_iff.mp hJ.tames) _ _ hBv
  obtain ⟨A, hAP, hAJ, hAform⟩ := exists_boundaryLinear_normalization form₀ hLag hInv hPos
  let T : PartialDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, V) V V ∞ :=
    { toPartialEquiv := A.toHomeomorph.toPartialEquiv
      open_source := isOpen_univ
      open_target := isOpen_univ
      contMDiffOn_toFun := A.contDiff.contMDiff.contMDiffOn
      contMDiffOn_invFun := A.symm.contDiff.contMDiff.contMDiffOn }
  let ψ := χ.trans T
  have hs : ψ.source = χ.source := by
    rw [PartialDiffeomorph.trans_source]
    change χ.source ∩ χ ⁻¹' univ = χ.source
    simp
  have hψ : (ψ : M → V) = A ∘ χ := by
    rw [PartialDiffeomorph.coe_trans]
    rfl
  have hψs : (ψ.symm : V → M) = χ.symm ∘ A.symm := by
    rw [PartialDiffeomorph.coe_trans_symm]
    rfl
  have hψ₀ : ψ (i p) = 0 := by simp [hψ, hχ₀]
  refine ⟨ψ, hs.symm ▸ hp, hψ₀, ?_, ?_, ?_⟩
  · intro y hy
    change ψ y ∈ P ↔ y ∈ range i
    rw [hψ, Function.comp_apply, hAP]
    exact hχL (hs ▸ hy)
  · intro z hz v w
    change z ∈ ψ.target at hz
    have ht : A.symm z ∈ χ.target := by
      rw [PartialDiffeomorph.trans_target] at hz
      exact hz.2
    have hd : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) A.symm z :=
      A.symm.differentiableAt.mdifferentiableAt
    have hdf : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) A.symm z : V →L[ℝ] V) =
        A.symm.toContinuousLinearMap :=
      (fderiv_model_eq _ _).symm.trans A.symm.toContinuousLinearMap.fderiv
    have he : boundaryChartForm form ψ z ![v, w] =
        boundaryChartForm form χ (A.symm z) ![A.symm v, A.symm w] := by
      rw [boundaryChartForm, hψs, TauCeti.mpullback_comp_at hd
        (χ.symm.mdifferentiableAt (by simp) ht)]
      have h := TauCeti.mpullback_apply_pair (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V))
        (A.symm : V → V) (boundaryChartForm form χ) z v w
      rw [hdf] at h
      exact h
    rw [he, hform _ ht]
    simpa only [A.apply_symm_apply] using hAform (A.symm v) (A.symm w)
  · have hψx : ψ.symm 0 = x := by
      rw [hψs, Function.comp_apply, A.symm.map_zero]
    have hψD : (mfderiv I 𝓘(ℝ, V) ψ x : TangentSpace I x →L[ℝ] V) =
        A.toContinuousLinearMap.comp D := by
      have hAd : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) A (χ x) :=
        A.differentiableAt.mdifferentiableAt
      rw [hψ, mfderiv_comp x hAd (χ.mdifferentiableAt (by simp) hx), ← fderiv_model_eq,
        ← ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.fderiv]
      rfl
    have hψB : mfderiv 𝓘(ℝ, V) I ψ.symm 0 = B.comp A.symm.toContinuousLinearMap := by
      have hd : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) A.symm 0 :=
        A.symm.differentiableAt.mdifferentiableAt
      have hc : MDifferentiableAt 𝓘(ℝ, V) I χ.symm (A.symm 0) := by
        rw [A.symm.map_zero]
        exact χ.symm.mdifferentiableAt (by simp) h₀
      rw [hψs, mfderiv_comp 0 hc hd, A.symm.map_zero, ← fderiv_model_eq,
        ← ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.fderiv]
      rfl
    ext v
    rw [← J.toContMDiff_chartPushforward ⊤,
      ContMDiffAlmostComplexStructure.chartPushforward_apply,
      SmoothAlmostComplexStructure.toContMDiff_apply]
    change (mfderiv I 𝓘(ℝ, V) ψ (ψ.symm 0))
      (J (ψ.symm 0) (mfderiv 𝓘(ℝ, V) I ψ.symm 0 v)) = _
    rw [hψx, hψD, hψB]
    change A (D (J x (B (A.symm v)))) = J₀ v
    have h := DFunLike.congr_fun hχJ (A.symm v)
    rw [← J.toContMDiff_chartPushforward ⊤,
      ContMDiffAlmostComplexStructure.chartPushforward_apply,
      SmoothAlmostComplexStructure.toContMDiff_apply] at h
    change (D (J x (B (A.symm v))) : V) = J₀ (A.symm v) at h
    rw [h, hAJ, A.apply_symm_apply]

end JainFirst
