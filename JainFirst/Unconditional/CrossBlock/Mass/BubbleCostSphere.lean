module

public import JainFirst.Unconditional.CrossBlock.Mass.BubbleCostLower
public import JainFirst.Unconditional.Extraction.BubbleEnergy.SelectedBubbles
public import JainFirst.J0TriangleSphereArea
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import all JainFirst.J0TriangleSphereArea
import all JainFirst.RelativeAreaValues
import all JainFirst.Native.BlockC2SphereDegree
import all JainFirst.SphereProductMaslovSections
import all JainFirst.Pairwise.MixedStageCobordismDiscClassPlanarReduction

/-!
# The sphere cost on the fixed cylinder

Action `cross-block-bubbles--profile-bubble-mass`, bubble cost, spheres. Every smooth sphere in the cylindrical
ambient `(ℂ × S² × S²) × (D → S²)` has area in `4πℤ`; a nonconstant sphere holomorphic for a tame structure therefore
has area at least `4π`.

* The planar factor carries an exact form. The contraction of the plane keeping the actual lower graph invariant is a
  homotopy of the whole ambient from the identity to the map freezing the planar coordinate; homotopic smooth spheres
  have the same integral of the closed native form (both equal the relative area of the same integral class, read
  with the lower label as the auxiliary Lagrangian, `relativeArea_singularHomologyπ_map_of_smooth_cycle`).
* The frozen sphere has no planar contribution, and every round sphere factor contributes `4π` times a degree
  (`riemannSphere_integral_eq_four_pi_mul_degree`).

No monotonicity of a brane and no bubble cost is assumed; the literal product data enter only to build the auxiliary
relative pair.
-/

@[expose] public noncomputable section

open CategoryTheory Complex Function Manifold MeasureTheory Set TauCeti Topology
open scoped BigOperators ContDiff Manifold TauCeti.ComplexManifold

namespace JainFirst.Unconditional.CrossBlock

open Floer JainFirst.Pairwise JainFirst.Pairwise.GraphTrace JainFirst.SphereAreaComparison
open JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false

local notation "Iℂ" => 𝓘(ℝ, ℂ)

/-! ### Round sphere factors -/

/-- A smooth sphere in one round sphere factor has integral `4π` times its degree. -/
theorem unitSphere_integral_mem_four_pi (g : OnePoint ℂ → UnitSphere) (hg : ContMDiff Iℂ (𝓡 2) ∞ g) :
    ∃ n : ℤ, integralTopForm riemannSphereOrientation (SmoothForm.mpullback g hg sphereAreaForm).val =
      (4 * Real.pi) * (n : ℝ) := by
  let f : C(OnePoint ℂ, OnePoint ℂ) :=
    ⟨fun z ↦ OnePoint.homeomorphSphere.symm (g z),
      OnePoint.homeomorphSphere.symm.continuous.comp hg.continuous⟩
  have hf : ContMDiff Iℂ Iℂ ∞ f := by
    simpa only [f, ContinuousMap.coe_mk, Function.comp_def, roundRiemannSphere_symm_apply] using
      (roundRiemannSphere.symm.contMDiff.of_le (by simp)).comp hg
  have hφ : SmoothForm.mpullback g hg sphereAreaForm = SmoothForm.mpullback f hf
      ((4 * Real.pi : ℝ) • OnePoint.fubiniStudyForm) := by
    have heq : (sphereDiffeomorph : OnePoint ℂ → UnitSphere) ∘ f = g := by
      funext z
      change roundRiemannSphere (OnePoint.homeomorphSphere.symm (g z)) = _
      rw [roundRiemannSphere_apply, Homeomorph.apply_symm_apply]
    have h := SmoothForm.mpullback_mpullback f sphereDiffeomorph
      hf sphereDiffeomorph.contMDiff sphereAreaForm
    rw [sphereDiffeomorph_pullback] at h
    simpa only [heq, sphereForm] using h.symm
  refine ⟨riemannSphere_degree f, ?_⟩
  rw [hφ, SmoothForm.coe_mpullback, SmoothForm.smul_toRoughForm]
  exact riemannSphere_integral_eq_four_pi_mul_degree f hf

/-- A smooth sphere in a finite round product has integral of the product form in `4πℤ`. -/
theorem sphereProduct_integral_mem_four_pi (D : Type) [Fintype D] (g : OnePoint ℂ → (D → UnitSphere))
    (hg : ContMDiff Iℂ (sphereProductModel D) ∞ g) :
    ∃ n : ℤ, integralTopForm riemannSphereOrientation
      (SmoothForm.mpullback g hg (sphereProductForm D)).val = (4 * Real.pi) * (n : ℝ) := by
  classical
  have hgi (i : D) : ContMDiff Iℂ (𝓡 2) ∞ (fun z ↦ g z i) :=
    (contMDiff_apply (Ii := fun _ : D ↦ 𝓡 2) (i := i)).comp hg
  let φ (i : D) : SmoothTwoForm Iℂ (OnePoint ℂ) :=
    SmoothForm.mpullback (fun z ↦ g z i) (hgi i) sphereAreaForm
  have hsum : SmoothForm.mpullback g hg (sphereProductForm D) = ∑ i, φ i := by
    rw [sphereProductForm, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [SmoothForm.mpullback_mpullback]
    rfl
  have hsumIntegral (s : Finset D) :
      integralTopForm riemannSphereOrientation (∑ i ∈ s, φ i).val =
        ∑ i ∈ s, integralTopForm riemannSphereOrientation (φ i).val := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact integralTopForm_zero _
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, SmoothForm.add_toRoughForm,
        integralTopForm_add_of_compactSpace riemannSphereOrientation
          ((φ i).isSmoothForm.of_le (by simp))
          ((∑ j ∈ s, φ j).isSmoothForm.of_le (by simp)), ih]
  choose n hn using fun i ↦ unitSphere_integral_mem_four_pi (fun z ↦ g z i) (hgi i)
  refine ⟨∑ i, n i, ?_⟩
  rw [hsum, hsumIntegral]
  simp only [φ, hn, Int.cast_sum, Finset.mul_sum]

/-- The integral of a product form splits over the two factors of a smooth sphere. -/
theorem integralTopForm_mpullback_prod {E₁ H₁ M₁ E₂ H₂ M₂ : Type}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
    (g : OnePoint ℂ → M₁ × M₂) (hg : ContMDiff Iℂ (I₁.prod I₂) ∞ g)
    (σ : SmoothTwoForm I₁ M₁) (τ : SmoothTwoForm I₂ M₂) :
    integralTopForm riemannSphereOrientation (SmoothForm.mpullback g hg (σ.prod τ)).val =
      integralTopForm riemannSphereOrientation
          (SmoothForm.mpullback (fun z ↦ (g z).1) (contMDiff_fst.comp hg) σ).val +
        integralTopForm riemannSphereOrientation
          (SmoothForm.mpullback (fun z ↦ (g z).2) (contMDiff_snd.comp hg) τ).val := by
  rw [SmoothTwoForm.prod_def, map_add, SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback,
    SmoothForm.add_toRoughForm, integralTopForm_add_of_compactSpace riemannSphereOrientation
      ((SmoothForm.mpullback _ _ σ).isSmoothForm.of_le (by simp))
      ((SmoothForm.mpullback _ _ τ).isSmoothForm.of_le (by simp))]
  rfl

/-- A constant sphere has zero integral. -/
theorem integralTopForm_mpullback_const {E₁ H₁ M₁ : Type}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁] (f : OnePoint ℂ → M₁)
    (hf : ContMDiff Iℂ I₁ ∞ f) (p : M₁) (hfp : ∀ z, f z = p) (σ : SmoothTwoForm I₁ M₁) :
    integralTopForm riemannSphereOrientation (SmoothForm.mpullback f hf σ).val = 0 := by
  obtain rfl : f = fun _ ↦ p := funext hfp
  have hz : (SmoothForm.mpullback (fun _ : OnePoint ℂ ↦ p) hf σ).val = 0 := by
    funext x
    ext v
    rw [SmoothForm.coe_mpullback, TauCeti.mpullback_apply]
    have h0 : (fun i ↦ mfderiv Iℂ I₁ (fun _ : OnePoint ℂ ↦ p) x (v i)) = fun _ ↦ 0 := by
      funext i
      rw [mfderiv_const]
      rfl
    rw [h0]
    simp
    exact (σ.1 p).map_zero
  rw [hz]
  exact integralTopForm_zero _

private theorem sphereOrientation_eq_riemann : sphereOrientation = riemannSphereOrientation := rfl

variable (D : Type) [Fintype D]
local notation "Pair" => UnitSphere × UnitSphere
local notation "PModel" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hNative" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))
local notation "hPair" => (isSymplectic_sphereAreaForm.isNondegenerate.prod
  isSymplectic_sphereAreaForm.isNondegenerate)

/-- A smooth sphere whose planar coordinate is constant has integral in `4πℤ`. -/
theorem frozenSphere_integral_mem_four_pi (c : ℂ) (g : OnePoint ℂ → Xₘ D)
    (hg : ContMDiff Iℂ (Iₘ D) ∞ g) (hc : ∀ z, (g z).1.1 = c) :
    ∃ n : ℤ, integralTopForm riemannSphereOrientation (SmoothForm.mpullback g hg (nativeForm D)).val =
      (4 * Real.pi) * (n : ℝ) := by
  have h₁ := integralTopForm_mpullback_prod g hg nativeLiftedCollarForm (sphereProductForm D)
  have h₂ := integralTopForm_mpullback_prod (fun z ↦ (g z).1) (contMDiff_fst.comp hg)
    stdComplexSymplecticForm.constSmooth (sphereAreaForm.prod sphereAreaForm)
  have h₃ := integralTopForm_mpullback_prod (fun z ↦ (g z).1.2)
    (contMDiff_snd.comp (contMDiff_fst.comp hg)) sphereAreaForm sphereAreaForm
  have h₀ := integralTopForm_mpullback_const (fun z ↦ (g z).1.1)
    (contMDiff_fst.comp (contMDiff_fst.comp hg)) c hc stdComplexSymplecticForm.constSmooth
  obtain ⟨a, ha⟩ := unitSphere_integral_mem_four_pi (fun z ↦ (g z).1.2.1)
    (contMDiff_fst.comp (contMDiff_snd.comp (contMDiff_fst.comp hg)))
  obtain ⟨b, hb⟩ := unitSphere_integral_mem_four_pi (fun z ↦ (g z).1.2.2)
    (contMDiff_snd.comp (contMDiff_snd.comp (contMDiff_fst.comp hg)))
  obtain ⟨d, hd⟩ := sphereProduct_integral_mem_four_pi D (fun z ↦ (g z).2) (contMDiff_snd.comp hg)
  refine ⟨a + b + d, ?_⟩
  rw [h₁, h₂, h₃, h₀, ha, hb, hd]
  push_cast
  ring

variable {B H N : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace H] {I : ModelWithCorners ℝ B H} [I.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- **Homotopy invariance across the planar contraction.** A smooth sphere in the cylindrical ambient and the same
sphere with its planar coordinate frozen at the graph point over `0` have the same integral of the native form. -/
theorem sphere_integral_eq_frozen {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (P : SmoothEmbedding I ((PModel).prod (sphereProductModel D)) ∞ N (Pair × (D → UnitSphere)))
    (hClosed : IsClosed (range P))
    (hLag : ((hPair).prod (sphereProductForm_isSymplectic D).isNondegenerate).IsLagrangianMap I
      (P : N → Pair × (D → UnitSphere)))
    (g : OnePoint ℂ → Xₘ D) (hg : ContMDiff Iℂ (Iₘ D) ∞ g) :
    let g' : OnePoint ℂ → Xₘ D := fun z ↦ ((cobordismFixedPlanarParam profile 0, (g z).1.2), (g z).2)
    ∀ hg' : ContMDiff Iℂ (Iₘ D) ∞ g',
    integralTopForm riemannSphereOrientation (SmoothForm.mpullback g hg (nativeForm D)).val =
      integralTopForm riemannSphereOrientation (SmoothForm.mpullback g' hg' (nativeForm D)).val := by
  intro g' hg'
  obtain ⟨c, hc, hL, -⟩ := exists_lowerLabel_atlas D hprofile P hClosed hLag
  let := c
  let := hc
  let : SigmaCompactSpace (cobordismFixedBoundaryLower profile (range P)) :=
    (isClosed_cobordismFixedBoundaryLower D hprofile.continuous hClosed).sigmaCompactSpace
  obtain ⟨z, hz⟩ := exists_normalized_cycle
  have hclosed : mextDeriv (nativeForm D).val = 0 := (SmoothForm.isClosed_def _).mp (hNative D).isClosed
  have hvanish := mpullback_eq_zero_of_isLagrangianEmbedding (hNative D).isNondegenerate hL
  have h₁ := relativeArea_singularHomologyπ_map_of_smooth_cycle hL.isSmoothEmbedding.contMDiff
    IsEmbedding.subtypeVal (nativeForm D) hclosed hvanish hg z
  have h₂ := relativeArea_singularHomologyπ_map_of_smooth_cycle hL.isSmoothEmbedding.contMDiff
    IsEmbedding.subtypeVal (nativeForm D) hclosed hvanish hg' z
  have hhom : ContinuousMap.singularHomologyMap ℤ 2 ⟨g, hg.continuous⟩ =
      ContinuousMap.singularHomologyMap ℤ 2 ⟨g', hg'.continuous⟩ := by
    have H := mixedStageCobordismLowerContraction (N := D → UnitSphere) profile hprofile.continuous
    exact ContinuousMap.singularHomologyMap_eq_of_homotopic ℤ 2
      (ContinuousMap.Homotopic.comp (show ContinuousMap.Homotopic _ _ from ⟨H⟩)
        (ContinuousMap.Homotopic.refl ⟨g, hg.continuous⟩))
  rw [hhom, h₂] at h₁
  have e₁ := integral_eq_cycle z hz (SmoothForm.mpullback g hg (nativeForm D))
  have e₂ := integral_eq_cycle z hz (SmoothForm.mpullback g' hg' (nativeForm D))
  rw [SmoothForm.coe_mpullback, sphereOrientation_eq_riemann] at e₁ e₂
  rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, e₁, e₂]
  exact h₁.symm

/-- **Every smooth sphere in the cylindrical ambient has area in `4πℤ`.** -/
theorem sphere_area_mem_four_pi {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (P : SmoothEmbedding I ((PModel).prod (sphereProductModel D)) ∞ N (Pair × (D → UnitSphere)))
    (hClosed : IsClosed (range P))
    (hLag : ((hPair).prod (sphereProductForm_isSymplectic D).isNondegenerate).IsLagrangianMap I
      (P : N → Pair × (D → UnitSphere)))
    {J : SmoothAlmostComplexStructure (Iₘ D) (Xₘ D)} (s : HolomorphicSphere J) :
    ∃ n : ℤ, s.area (nativeForm D) = (4 * Real.pi) * (n : ℝ) := by
  let g' : OnePoint ℂ → Xₘ D := fun z ↦ ((cobordismFixedPlanarParam profile 0, (s.val z).1.2), (s.val z).2)
  have hg' : ContMDiff Iℂ (Iₘ D) ∞ g' :=
    (contMDiff_const.prodMk (contMDiff_snd.comp contMDiff_fst)).prodMk contMDiff_snd |>.comp s.property.1
  have heq := sphere_integral_eq_frozen D hprofile P hClosed hLag s.val s.property.1 hg'
  obtain ⟨n, hn⟩ := frozenSphere_integral_mem_four_pi D (cobordismFixedPlanarParam profile 0) g' hg'
    (fun _ ↦ rfl)
  refine ⟨n, ?_⟩
  have harea : s.area (nativeForm D) =
      integralTopForm riemannSphereOrientation (SmoothForm.mpullback s.val s.property.1 (nativeForm D)).val := by
    rw [HolomorphicSphere.area, SmoothForm.coe_mpullback, ← sphereOrientation_eq_riemann,
      integral_eq_affine_area (nativeForm D) s.property.1]
  rw [harea]
  exact heq.trans hn

/-- **The sphere cost on the fixed cylinder.** For every structure tamed by the native product form, every
nonconstant holomorphic sphere has area at least `4π`. -/
theorem four_pi_le_sphere_area {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (P : SmoothEmbedding I ((PModel).prod (sphereProductModel D)) ∞ N (Pair × (D → UnitSphere)))
    (hClosed : IsClosed (range P))
    (hLag : ((hPair).prod (sphereProductForm_isSymplectic D).isNondegenerate).IsLagrangianMap I
      (P : N → Pair × (D → UnitSphere)))
    {J : SmoothAlmostComplexStructure (Iₘ D) (Xₘ D)} (hJ : (nativeForm D).Tames J)
    (s : HolomorphicSphere J) (hnc : ∃ x y, s.val x ≠ s.val y) :
    4 * Real.pi ≤ s.area (nativeForm D) := by
  obtain ⟨n, hn⟩ := sphere_area_mem_four_pi D hprofile P hClosed hLag s
  have hpos := holomorphicSphere_area_pos s hJ hnc
  rw [hn] at hpos ⊢
  have hnpos : 0 < n := by
    have h : 0 < (n : ℝ) := pos_of_mul_pos_right hpos (by positivity)
    exact_mod_cast h
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hnR (by positivity : (0 : ℝ) ≤ 4 * Real.pi)

end JainFirst.Unconditional.CrossBlock
