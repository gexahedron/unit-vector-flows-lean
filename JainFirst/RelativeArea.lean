module

public import TauCeti.AlgebraicTopology.Singular.Relative
public import TauCeti.Geometry.Manifold.SmoothSingular.Stokes
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import TauCeti.Geometry.Manifold.SmoothSingular.Smoothing
import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# Integration on relative singular homology

Integration of a closed form on integral smooth singular chains vanishes on
boundaries by Stokes. If the form pulls back to zero on a smooth submanifold,
the integration cochain descends to the relative chains. Relative smoothing
then defines its pairing with ordinary singular homology.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex TauCeti
open scoped Manifold ContDiff Simplicial

namespace JainFirst

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Rₘ" => ModuleCat.of ℤ ℝ

section QuotientCochain

variable (P : SSetPair.{0}) (n : ℕ)
  (c : (P.right.chainComplex Zₘ).X n ⟶ Rₘ)
  (hleft : (SSet.chainComplexMap P.hom Zₘ).f n ≫ c = 0)

/-- A cochain zero on the subcomplex descends to relative chains. -/
def relativeCochain : (P.chainComplex Zₘ).X n ⟶ Rₘ :=
  (CokernelCofork.IsColimit.desc' (P.isColimitCokernelCoforkChainComplexX Zₘ n) c hleft).val

/-- The descended cochain evaluates as the original one on a lifted relative chain. -/
@[reassoc]
theorem chainComplexπ_comp_relativeCochain :
    (P.chainComplexπ Zₘ).f n ≫ relativeCochain P n c hleft = c :=
  (CokernelCofork.IsColimit.desc' (P.isColimitCokernelCoforkChainComplexX Zₘ n) c hleft).property

private theorem d_comp_relativeCochain (hc : (P.right.chainComplex Zₘ).d (n + 1) n ≫ c = 0) :
    (P.chainComplex Zₘ).d (n + 1) n ≫ relativeCochain P n c hleft = 0 := by
  apply (cancel_epi ((P.chainComplexπ Zₘ).f (n + 1))).mp
  rw [← Category.assoc, (P.chainComplexπ Zₘ).comm, Category.assoc,
    chainComplexπ_comp_relativeCochain, hc, comp_zero]

/-- A relative cocycle with real values pairs with the integral homology of the pair. -/
def relativeHomologyFunctional (hc : (P.right.chainComplex Zₘ).d (n + 1) n ≫ c = 0) :
    P.homology Zₘ n ⟶ Rₘ :=
  (P.chainComplex Zₘ).homologyι n ≫ (P.chainComplex Zₘ).descOpcycles
    (relativeCochain P n c hleft) (n + 1) (ChainComplex.prev ℕ n) (d_comp_relativeCochain P n c hleft hc)

/-- The pairing on relative cycles is evaluation of the descended cocycle. -/
theorem homologyπ_comp_relativeHomologyFunctional
    (hc : (P.right.chainComplex Zₘ).d (n + 1) n ≫ c = 0) :
    (P.chainComplex Zₘ).homologyπ n ≫ relativeHomologyFunctional P n c hleft hc =
      (P.chainComplex Zₘ).iCycles n ≫ relativeCochain P n c hleft := by
  rw [relativeHomologyFunctional, HomologicalComplex.homology_π_ι_assoc,
    HomologicalComplex.p_descOpcycles]

/-- A cochain pairing with a relative cycle can be evaluated on any ambient chain
lifting that cycle. -/
theorem relativeHomologyFunctional_apply_of_lift
    (hc : (P.right.chainComplex Zₘ).d (n + 1) n ≫ c = 0)
    (z : (P.chainComplex Zₘ).cycles n) (u : (P.right.chainComplex Zₘ).X n)
    (hu : (P.chainComplex Zₘ).iCycles n z = (P.chainComplexπ Zₘ).f n u) :
    relativeHomologyFunctional P n c hleft hc ((P.chainComplex Zₘ).homologyπ n z) = c u := by
  rw [← ModuleCat.comp_apply, homologyπ_comp_relativeHomologyFunctional, ModuleCat.comp_apply,
    hu, ← ModuleCat.comp_apply, chainComplexπ_comp_relativeCochain]

end QuotientCochain

section SmoothChains

variable {E H E' H' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {L N : Type} [TopologicalSpace L] [ChartedSpace H L]
  [TopologicalSpace N] [ChartedSpace H' N] {n : ℕ}

private abbrev smoothChains (J : ModelWithCorners ℝ E' H') (N : Type)
    [TopologicalSpace N] [ChartedSpace H' N] :=
  (smoothSingularSubcomplex J N : SSet).chainComplex Zₘ

/-- Integration with real values, on smooth chains with integer coefficients. -/
def integrationIntCochain (φ : RoughForm J N ℝ n) :
    ((smoothSingularSubcomplex J N : SSet).chainComplex Zₘ).X n ⟶ Rₘ :=
  ModuleCat.ofHom ((Finsupp.linearCombination ℤ (fun σ : SmoothSimplex J N n ↦ σ.integral φ)).comp
    (SSet.chainsLinearEquivFinsupp _ ℤ n).toLinearMap)

/-- Integral cochain evaluation on a generator is the integral over its simplex. -/
@[simp]
theorem integrationIntCochain_ιChainComplex (φ : RoughForm J N ℝ n) (σ : SmoothSimplex J N n)
    (a : ℤ) :
    (integrationIntCochain φ).hom
        (((smoothSingularSubcomplex J N : SSet).ιChainComplex (R := Zₘ) σ).hom a) =
      a • σ.integral φ := by
  change Finsupp.linearCombination ℤ (fun τ : SmoothSimplex J N n ↦ τ.integral φ)
    (SSet.chainsLinearEquivFinsupp _ ℤ n
      (((smoothSingularSubcomplex J N : SSet).ιChainComplex (R := Zₘ) σ).hom a)) = _
  rw [SSet.chainsLinearEquivFinsupp_ιChainComplex, Finsupp.linearCombination_single]

private theorem integrationIntCochain_zero :
    integrationIntCochain (0 : RoughForm J N ℝ n) = 0 := by
  refine SSet.chainComplex_hom_ext fun σ ↦ ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
  exact (integrationIntCochain_ιChainComplex (0 : RoughForm J N ℝ n) σ 1).trans (by simp)

/-- Integrating a smooth chain after applying a map is integrating the pulled-back form. -/
@[reassoc]
theorem integrationIntCochain_naturality {f : L → N} (hf : ContMDiff I J ∞ f)
    (φ : RoughForm J N ℝ n) :
    (SSet.chainComplexMap (smoothSingularSubcomplexMap f hf) Zₘ).f n ≫
      integrationIntCochain φ = integrationIntCochain (mpullback I J f φ) := by
  refine SSet.chainComplex_hom_ext fun σ ↦ ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  rw [SSet.ι_chainComplexMap_f_assoc]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  exact (integrationIntCochain_ιChainComplex φ
    ((smoothSingularSubcomplexMap f hf).app (Opposite.op ⦋n⦌) σ) 1).trans
      ((congrArg ((1 : ℤ) • ·) (SmoothSimplex.integral_smoothSingularSubcomplexMap_app hf σ φ)).trans
        (integrationIntCochain_ιChainComplex (mpullback I J f φ) σ 1).symm)

private theorem d_comp_integrationIntCochain_eq_zero [IsManifold J 2 N] {φ : SmoothForm J N ℝ n}
    (hφ : mextDeriv φ.val = 0) :
    (smoothChains J N).d (n + 1) n ≫ integrationIntCochain φ.val = 0 := by
  refine SSet.chainComplex_hom_ext fun σ ↦ ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  simp only [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul,
    ModuleCat.hom_zero, LinearMap.zero_apply]
  have hs := SmoothSimplex.sum_integral_δ_eq_zero_of_mextDeriv_eq_zero σ
    (φ.isSmoothForm.of_le (by exact_mod_cast le_top)) hφ
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hs
  let τ : SmoothSimplex J N n := (smoothSingularSubcomplex J N : SSet).δ i σ
  let g := ((smoothSingularSubcomplex J N : SSet).ιChainComplex (R := Zₘ) τ).hom
  let ev : (ℤ →ₗ[ℤ] (smoothChains J N).X n) →+ (smoothChains J N).X n :=
    ⟨⟨fun l ↦ l 1, rfl⟩, fun _ _ ↦ rfl⟩
  change (integrationIntCochain φ.val).hom (ev (((-1 : ℤ) ^ (i : ℕ)) • g)) =
    ((-1 : ℝ) ^ (i : ℕ)) • τ.integral φ.val
  rw [map_zsmul ev, map_zsmul]
  change ((-1 : ℤ) ^ (i : ℕ)) • (integrationIntCochain φ.val).hom (g 1) = _
  rw [integrationIntCochain_ιChainComplex φ.val τ 1, one_smul, ← Int.cast_smul_eq_zsmul ℝ]
  simp

/-- The smooth singular simplicial pair associated to a smooth embedding. -/
@[expose]
def smoothRelativePair {f : L → N} (hf : ContMDiff I J ∞ f) (he : Topology.IsEmbedding f) :
    SSetPair.{0} :=
  let : Mono (smoothSingularSubcomplexMap f hf) :=
    mono_smoothSingularSubcomplexMap_of_injective hf he.injective
  SSetPair.of (smoothSingularSubcomplexMap f hf)

/-- Forgetting smoothness is a map from the smooth singular pair to the singular pair. -/
def smoothRelativeForgetful {f : L → N} (hf : ContMDiff I J ∞ f)
    (he : Topology.IsEmbedding f) :
    smoothRelativePair hf he ⟶ TopPair.toSSetPair.obj
      (TopPair.of (TopCat.ofHom ⟨f, hf.continuous⟩) he) :=
  SSetPair.homMk (smoothSingularSubcomplex I L).ι (smoothSingularSubcomplex J N).ι
    (smoothSingularSubcomplexMap_ι hf).symm

/-- A closed form vanishing on the submanifold defines a pairing on smooth relative homology. -/
def smoothRelativeArea [IsManifold J 2 N] {f : L → N} (hf : ContMDiff I J ∞ f)
    (he : Topology.IsEmbedding f) (φ : SmoothForm J N ℝ n) (hφ : mextDeriv φ.val = 0)
    (hvanish : mpullback I J f φ.val = 0) :
    (smoothRelativePair hf he).homology Zₘ n ⟶ Rₘ :=
  relativeHomologyFunctional (smoothRelativePair hf he) n (integrationIntCochain φ.val)
    (by
      change (SSet.chainComplexMap (smoothSingularSubcomplexMap f hf) Zₘ).f n ≫
        integrationIntCochain φ.val = 0
      rw [integrationIntCochain_naturality hf, hvanish, integrationIntCochain_zero])
    (d_comp_integrationIntCochain_eq_zero hφ)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  [T2Space L] [SigmaCompactSpace L] [IsManifold I ∞ L]
  [T2Space N] [SigmaCompactSpace N] [IsManifold J ∞ N]

/-- Relative smoothing is an isomorphism on singular homology, with integer coefficients. -/
def smoothRelativeHomologyIso {f : L → N} (hf : ContMDiff I J ∞ f)
    (he : Topology.IsEmbedding f) :
    (smoothRelativePair hf he).homology Zₘ n ≅
      (TopPair.of (TopCat.ofHom ⟨f, hf.continuous⟩) he).singularHomology Zₘ n := by
  let g := smoothRelativeForgetful hf he
  let : QuasiIso (SSet.chainComplexMap g.left Zₘ) := by
    change QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex I L).ι Zₘ)
    infer_instance
  let : QuasiIso (SSet.chainComplexMap g.right Zₘ) := by
    change QuasiIso (SSet.chainComplexMap (smoothSingularSubcomplex J N).ι Zₘ)
    infer_instance
  let : IsIso (SSetPair.homologyMap g Zₘ n) := SSetPair.isIso_homologyMap_of_quasiIso g Zₘ n
  exact asIso (SSetPair.homologyMap g Zₘ n)

/-- The area pairing of a closed form on ordinary relative singular homology. -/
def relativeArea {f : L → N} (hf : ContMDiff I J ∞ f) (he : Topology.IsEmbedding f)
    (φ : SmoothForm J N ℝ n) (hφ : mextDeriv φ.val = 0)
    (hvanish : mpullback I J f φ.val = 0) :
    (TopPair.of (TopCat.ofHom ⟨f, hf.continuous⟩) he).singularHomology Zₘ n ⟶ Rₘ :=
  (smoothRelativeHomologyIso hf he).inv ≫ smoothRelativeArea hf he φ hφ hvanish

/-- The ordinary area pairing agrees with integration on smooth relative homology. -/
@[reassoc]
theorem smoothRelativeHomologyIso_hom_comp_relativeArea {f : L → N}
    (hf : ContMDiff I J ∞ f) (he : Topology.IsEmbedding f)
    (φ : SmoothForm J N ℝ n) (hφ : mextDeriv φ.val = 0)
    (hvanish : mpullback I J f φ.val = 0) :
    (smoothRelativeHomologyIso hf he).hom ≫ relativeArea hf he φ hφ hvanish =
      smoothRelativeArea hf he φ hφ hvanish := by
  rw [relativeArea, Iso.hom_inv_id_assoc]

/-- Evaluate relative area using an ambient smooth chain lifting a smooth relative cycle. -/
theorem relativeArea_apply_of_smooth_lift {f : L → N}
    (hf : ContMDiff I J ∞ f) (he : Topology.IsEmbedding f)
    (φ : SmoothForm J N ℝ n) (hφ : mextDeriv φ.val = 0)
    (hvanish : mpullback I J f φ.val = 0)
    (z : ((smoothRelativePair hf he).chainComplex Zₘ).cycles n)
    (u : ((smoothSingularSubcomplex J N : SSet).chainComplex Zₘ).X n)
    (hu : ((smoothRelativePair hf he).chainComplex Zₘ).iCycles n z =
      ((smoothRelativePair hf he).chainComplexπ Zₘ).f n u) :
    relativeArea hf he φ hφ hvanish ((smoothRelativeHomologyIso hf he).hom
      (((smoothRelativePair hf he).chainComplex Zₘ).homologyπ n z)) =
        integrationIntCochain φ.val u := by
  rw [← ModuleCat.comp_apply, smoothRelativeHomologyIso_hom_comp_relativeArea]
  exact relativeHomologyFunctional_apply_of_lift _ _ _ _ _ z u hu

end SmoothChains

end JainFirst
