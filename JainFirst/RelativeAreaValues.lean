module

public import JainFirst.AntidiagonalRelativeArea
public import JainFirst.SphereFundamentalArea
public import JainFirst.TrineRelativeArea
import all JainFirst.AntidiagonalRelative
import all JainFirst.AntidiagonalRelativeArea
import all JainFirst.RelativeArea
import all JainFirst.TrineLagrangian
import all JainFirst.TrineRelativeArea
import all JainFirst.TrineSphereHomology
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Values of the relative area pairings

A sphere factor pulls back the ambient product form to the round sphere form.
The area pairing on relative homology evaluates its class by integration on the
same smooth sphere cycle. The relative bases then determine the area of every class.
-/

public noncomputable section

open CategoryTheory HomologicalComplex TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst

local notation "Zₘ" => ModuleCat.of ℤ ℤ

section SmoothCycles

variable {E H E' H' F K : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K] [FiniteDimensional ℝ F]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {B : ModelWithCorners ℝ F K}
  {L N X : Type} [TopologicalSpace L] [ChartedSpace H L]
  [TopologicalSpace N] [ChartedSpace H' N] [TopologicalSpace X] [ChartedSpace K X]
  [T2Space L] [SigmaCompactSpace L] [IsManifold I ∞ L]
  [T2Space N] [SigmaCompactSpace N] [IsManifold J ∞ N]
  [T2Space X] [SigmaCompactSpace X] [IsManifold B ∞ X] {n : ℕ}

-- Evaluate the relative area on the image of a smooth cycle in the ambient manifold.
private theorem relativeArea_singularHomologyπ_map_of_smooth_cycle
    {f : L → N} (hf : ContMDiff I J ∞ f) (he : Topology.IsEmbedding f)
    (φ : SmoothForm J N ℝ n) (hφ : mextDeriv φ.val = 0) (hvanish : mpullback I J f φ.val = 0)
    {g : X → N} (hg : ContMDiff B J ∞ g)
    (z : ((smoothSingularSubcomplex B X : SSet).chainComplex Zₘ).cycles n) :
    relativeArea hf he φ hφ hvanish
      (((TopPair.of (TopCat.ofHom ⟨f, hf.continuous⟩) he).singularHomologyπ Zₘ n).hom
        (ContinuousMap.singularHomologyMap ℤ n ⟨g, hg.continuous⟩
          ((smoothSingularHomologyIso B X Zₘ n).hom
            (((smoothSingularSubcomplex B X : SSet).chainComplex Zₘ).homologyπ n z)))) =
      integrationIntCochain (mpullback B J g φ.val)
        (((smoothSingularSubcomplex B X : SSet).chainComplex Zₘ).iCycles n z) := by
  let P := smoothRelativePair hf he
  let G := SSet.chainComplexMap (smoothSingularSubcomplexMap g hg) Zₘ
  let q : (smoothSingularSubcomplex J N : SSet).chainComplex Zₘ ⟶
      P.chainComplex Zₘ := P.chainComplexπ Zₘ
  let C := (smoothSingularSubcomplex B X : SSet).chainComplex Zₘ
  let w := cyclesMap (G ≫ q) n z
  have hw : (P.chainComplex Zₘ).iCycles n w = (q.f n).hom ((G.f n).hom (C.iCycles n z)) := by
    dsimp only [w]
    rw [moduleCat_iCycles_cyclesMap_apply, comp_f, ModuleCat.comp_apply]
  have hmap : (smoothRelativeHomologyIso hf he).hom
      ((P.chainComplex Zₘ).homologyπ n w) =
      ((TopPair.of (TopCat.ofHom ⟨f, hf.continuous⟩) he).singularHomologyπ Zₘ n).hom
        (ContinuousMap.singularHomologyMap ℤ n ⟨g, hg.continuous⟩
          ((smoothSingularHomologyIso B X Zₘ n).hom (C.homologyπ n z))) := by
    unfold w
    rw [← moduleCat_homologyMap_homologyπ, homologyMap_comp, ModuleCat.comp_apply]
    change (smoothRelativeHomologyIso hf he).hom
        (homologyMap q n (SSet.homologyMap (smoothSingularSubcomplexMap g hg) Zₘ n
          (C.homologyπ n z))) =
      ((TopPair.of (TopCat.ofHom ⟨f, hf.continuous⟩) he).singularHomologyπ Zₘ n).hom
        (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom ⟨g, hg.continuous⟩)) Zₘ n
          ((smoothSingularHomologyIso B X Zₘ n).hom (C.homologyπ n z)))
    have hIso : (smoothRelativeHomologyIso hf he).hom =
        SSetPair.homologyMap (smoothRelativeForgetful hf he) Zₘ n := by
      unfold smoothRelativeHomologyIso
      rfl
    have h : (smoothSingularHomologyIso J N Zₘ n).hom ≫
        (TopPair.of (TopCat.ofHom ⟨f, hf.continuous⟩) he).singularHomologyπ Zₘ n =
      homologyMap q n ≫ (smoothRelativeHomologyIso hf he).hom := by
      rw [smoothSingularHomologyIso_hom, hIso]
      exact SSetPair.homologyπ_naturality (smoothRelativeForgetful hf he) Zₘ n
    erw [← ModuleCat.comp_apply, ← h, ModuleCat.comp_apply, ← ModuleCat.comp_apply
      (SSet.homologyMap (smoothSingularSubcomplexMap g hg) Zₘ n),
      ← smoothSingularHomologyIso_hom_naturality, ModuleCat.comp_apply]
  rw [← hmap, relativeArea_apply_of_smooth_lift hf he φ hφ hvanish w _ hw,
    ← ModuleCat.comp_apply, integrationIntCochain_naturality]

end SmoothCycles

section RelativeAreaValues

local notation "I₂" => ModelWithCorners.prod (𝓡 2) (𝓡 2)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) I₂

private theorem mpullback_prod_twoForm
    {E H E' H' F K : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {B : ModelWithCorners ℝ F K}
    {L N X : Type} [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [TopologicalSpace X] [ChartedSpace K X]
    {f : X → L} {g : X → N} (hf : ContMDiff B I ∞ f) (hg : ContMDiff B J ∞ g)
    (σ : SmoothTwoForm I L) (τ : SmoothTwoForm J N) :
    mpullback B (I.prod J) (fun x ↦ (f x, g x)) (σ.prod τ).val =
      mpullback B I f σ.val + mpullback B J g τ.val := by
  have h := (hf.prodMk hg).mdifferentiable (by simp)
  rw [SmoothTwoForm.prod_def, SmoothForm.add_toRoughForm, SmoothForm.coe_mpullback,
    SmoothForm.coe_mpullback, mpullback_add]
  rw [← mpullback_comp h mdifferentiable_fst, ← mpullback_comp h mdifferentiable_snd]
  rfl

private theorem mpullback_const_twoForm
    {E H E' H' : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {L N : Type} [TopologicalSpace L] [ChartedSpace H L] [TopologicalSpace N] [ChartedSpace H' N]
    (φ : RoughForm J N ℝ 2) (p : N) :
    mpullback I J (fun _ : L ↦ p) φ = 0 := by
  funext x
  ext v
  rw [mpullback_apply, mfderiv_const]
  exact (φ p).map_zero

private theorem trine_factor_pullback_aux {f g h : UnitSphere → UnitSphere}
    (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) (hg : ContMDiff (𝓡 2) (𝓡 2) ∞ g)
    (hh : ContMDiff (𝓡 2) (𝓡 2) ∞ h) :
    mpullback (𝓡 2) I₃ (fun x ↦ (f x, g x, h x)) trineProductForm.val =
      mpullback (𝓡 2) (𝓡 2) f sphereAreaForm.val +
        (mpullback (𝓡 2) (𝓡 2) g sphereAreaForm.val +
          mpullback (𝓡 2) (𝓡 2) h sphereAreaForm.val) := by
  rw [trineProductForm, mpullback_prod_twoForm hf (hg.prodMk hh), mpullback_prod_twoForm hg hh]

private theorem contMDiff_trineSphereFactor (p : TrineProduct) (i : Fin 3) :
    ContMDiff (𝓡 2) I₃ ∞ (trineSphereFactor p i : UnitSphere → TrineProduct) := by
  fin_cases i
  · exact contMDiff_id.prodMk (contMDiff_const.prodMk contMDiff_const)
  · exact contMDiff_const.prodMk (contMDiff_id.prodMk contMDiff_const)
  · exact contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id)

private theorem mpullback_trineSphereFactor (p : TrineProduct) (i : Fin 3) :
    mpullback (𝓡 2) I₃ (trineSphereFactor p i) trineProductForm.val = sphereAreaForm.val := by
  fin_cases i
  · change mpullback (𝓡 2) I₃ (fun x ↦ (id x, p.2.1, p.2.2)) trineProductForm.val = _
    simpa only [mpullback_id, mpullback_const_twoForm, add_zero] using
      trine_factor_pullback_aux contMDiff_id
        (contMDiff_const (c := p.2.1)) (contMDiff_const (c := p.2.2))
  · change mpullback (𝓡 2) I₃ (fun x ↦ (p.1, id x, p.2.2)) trineProductForm.val = _
    simpa only [mpullback_id, mpullback_const_twoForm, zero_add, add_zero] using
      trine_factor_pullback_aux (contMDiff_const (c := p.1))
        contMDiff_id (contMDiff_const (c := p.2.2))
  · change mpullback (𝓡 2) I₃ (fun x ↦ (p.1, p.2.1, id x)) trineProductForm.val = _
    simpa only [mpullback_id, mpullback_const_twoForm, zero_add] using
      trine_factor_pullback_aux (contMDiff_const (c := p.1))
        (contMDiff_const (c := p.2.1)) contMDiff_id

private theorem contMDiff_sphereProductFactor (p : UnitSphere) (j : Bool) :
    ContMDiff (𝓡 2) I₂ ∞ (sphereProductFactor p j : UnitSphere → SphereProduct) := by
  cases j
  · exact contMDiff_id.prodMk contMDiff_const
  · exact contMDiff_const.prodMk contMDiff_id

private theorem mpullback_sphereProductFactor (p : UnitSphere) (j : Bool) :
    mpullback (𝓡 2) I₂ (sphereProductFactor p j) (sphereAreaForm.prod sphereAreaForm).val =
      sphereAreaForm.val := by
  cases j
  · change mpullback (𝓡 2) I₂ (fun x ↦ (id x, p)) (sphereAreaForm.prod sphereAreaForm).val = _
    simpa only [mpullback_id, mpullback_const_twoForm, add_zero] using
      mpullback_prod_twoForm contMDiff_id (contMDiff_const (c := p)) sphereAreaForm sphereAreaForm
  · change mpullback (𝓡 2) I₂ (fun x ↦ (p, id x)) (sphereAreaForm.prod sphereAreaForm).val = _
    simpa only [mpullback_id, mpullback_const_twoForm, zero_add] using
      mpullback_prod_twoForm (contMDiff_const (c := p)) contMDiff_id sphereAreaForm sphereAreaForm

/-- The relative class of each trine factor sphere has round area `4π`. -/
theorem trineRelativeArea_sphereFactor (p : TrineProduct) (i : Fin 3) :
    trineRelativeArea ((trinePair.singularHomologyπ Zₘ 2).hom (trineSphereFactorClass p i)) =
      2 * (2 * Real.pi) := by
  obtain ⟨z, hz, harea⟩ := exists_smoothSphereCycle_area
  rw [trineSphereFactorClass, show orientedSphereClass = sphereTwoHomologyIso.inv 1 from rfl, ← hz]
  have h := relativeArea_singularHomologyπ_map_of_smooth_cycle contMDiff_trineLevel_val
    Topology.IsEmbedding.subtypeVal trineProductForm
    ((SmoothForm.isClosed_def _).mp isSymplectic_trineProductForm.isClosed)
    mpullback_trineProductForm_trineLevel (contMDiff_trineSphereFactor p i) z
  rw [mpullback_trineSphereFactor, harea] at h
  exact h.trans (by ring)

/-- A trine class with a single unit diagonal intersection has round area `2π`. -/
theorem trineRelativeArea_diagonalBasis (i : Fin 3) :
    trineRelativeArea (trineDiagonalBasis i) = 2 * Real.pi :=
  trineRelativeArea_diagonalBasis_of_sphereAreas
    (roundSphereNorth, roundSphereNorth, roundSphereNorth) (2 * Real.pi)
    (trineRelativeArea_sphereFactor _) i

/-- The trine area is `2π` times the sum of the three integral intersection numbers. -/
theorem trineRelativeArea_eq_intersection_sum (a : IntegralTrineRelativeSecondHomology) :
    trineRelativeArea a = 2 * Real.pi * ∑ i, (trineIntersection a i : ℝ) := by
  rw [trineRelativeArea_eq_sum_diagonalBasis, Finset.mul_sum]
  simp only [zsmul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (congrArg (fun r : ℝ ↦ (trineIntersection a i : ℝ) * r)
    (trineRelativeArea_diagonalBasis i)).trans (mul_comm _ _)

/-- Each antidiagonal factor sphere represents a relative class of round area `4π`. -/
theorem antidiagonalRelativeArea_sphereFactor (p : UnitSphere) (j : Bool) :
    antidiagonalRelativeArea (antidiagonalSphereFactorClass p j) = 4 * Real.pi := by
  obtain ⟨z, hz, harea⟩ := exists_smoothSphereCycle_area
  rw [antidiagonalSphereFactorClass, ← hz]
  have h := relativeArea_singularHomologyπ_map_of_smooth_cycle contMDiff_antidiagonal
    (isEmbedding_graph continuous_neg) (sphereAreaForm.prod sphereAreaForm)
    ((SmoothForm.isClosed_def _).mp isSymplectic_sphereProduct.isClosed)
    mpullback_sphereProduct_antidiagonal (contMDiff_sphereProductFactor p j) z
  rw [mpullback_sphereProductFactor, harea] at h
  exact h

/-- The antidiagonal area is `4π` times the normalized integral degree. -/
theorem antidiagonalRelativeArea_eq_degree_mul
    (a : ↥(antidiagonalPair.singularHomology Zₘ 2)) :
    antidiagonalRelativeArea a = (antidiagonalSecondHomologyIso.hom a : ℝ) * (4 * Real.pi) := by
  rw [antidiagonalRelativeArea_eq_degree_smul roundSphereNorth false,
    antidiagonalRelativeArea_sphereFactor, zsmul_eq_mul]

end RelativeAreaValues

end JainFirst
