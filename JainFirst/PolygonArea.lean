module

public import JainFirst.RelativeArea
public import JainFirst.RelativeEvaluation
import all JainFirst.RelativeEvaluation
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import TauCeti.Geometry.Manifold.SmoothSingular.Smoothing

/-!
# Integration on labelled polygon classes

Integration of a closed form on smooth singular chains extends to the labelled mapping cone.
The smoothing homotopy supplies a correction on each boundary label. The correction can be
chosen to vanish on smooth one-chains, so that the evaluation of a smooth polygon is the
integral on its ambient two-chain. This also fixes the normalization on smooth chord chains.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open HomologicalComplex.homotopyCofiber TauCeti
open scoped ContDiff Manifold Simplicial

namespace JainFirst
namespace PolygonClass

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Rₘ" => ModuleCat.of ℤ ℝ
local notation "Ch" => ChainComplex (ModuleCat ℤ) ℕ
local notation "Cₛ" X:max => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of X)) Zₘ
local notation "Cₘ" I:max X:max => SSet.chainComplex (smoothSingularSubcomplex I X : SSet) Zₘ

private theorem exists_closedCochain_extension {S T : Ch} (e : HomotopyEquiv S T) (n : ℕ)
    [Mono (e.hom.f n)] (c : S.X (n + 1) ⟶ Rₘ) (hc : S.d (n + 2) (n + 1) ≫ c = 0) :
    ∃ b : T.X (n + 1) ⟶ Rₘ,
      T.d (n + 2) (n + 1) ≫ b = 0 ∧ e.hom.f (n + 1) ≫ b = c := by
  let : Injective Rₘ := (AddCommGrpCat.injective_as_module_iff ℝ).mpr inferInstance
  let h := e.homotopyHomInvId
  let a := h.hom n (n + 1) ≫ c
  let a' := Injective.factorThru a (e.hom.f n)
  have ha : e.hom.f n ≫ a' = a := Injective.comp_factorThru _ _
  let b := e.inv.f (n + 1) ≫ c - T.d (n + 1) n ≫ a'
  refine ⟨b, ?_, ?_⟩
  · dsimp only [b]
    rw [Preadditive.comp_sub, ← e.inv.comm_assoc, hc, comp_zero, d_comp_d_assoc,
      zero_comp, sub_zero]
  have hn : (ComplexShape.down ℕ).Rel (n + 1) n := rfl
  have hn' : (ComplexShape.down ℕ).Rel (n + 2) (n + 1) := rfl
  have heq := congrArg (fun f ↦ f ≫ c) (h.comm (n + 1))
  simp only [comp_f, dNext_eq _ hn, prevD_eq _ hn', id_f, Preadditive.add_comp, Category.assoc,
    hc, comp_zero, add_zero, Category.id_comp] at heq
  dsimp only [b]
  rw [Preadditive.comp_sub, heq, Hom.comm_assoc, ha]
  change S.d (n + 1) n ≫ a + c - S.d (n + 1) n ≫ a = c
  abel

private theorem exists_relativeCochain_primitive {S T : Ch} (e : HomotopyEquiv S T)
    [Mono (e.hom.f 0)] (q : T.X 2 ⟶ Rₘ) (hq : T.d 3 2 ≫ q = 0)
    (hzero : e.hom.f 2 ≫ q = 0) :
    ∃ a : T.X 1 ⟶ Rₘ, T.d 2 1 ≫ a = q ∧ e.hom.f 1 ≫ a = 0 := by
  let h := e.homotopyInvHomId
  let a₀ := -(h.hom 1 2 ≫ q)
  have ha₀ : T.d 2 1 ≫ a₀ = q := by
    have heq := congrArg (fun f ↦ f ≫ q) (h.comm 2)
    have h21 : (ComplexShape.down ℕ).Rel 2 1 := rfl
    have h32 : (ComplexShape.down ℕ).Rel 3 2 := rfl
    simp only [comp_f, dNext_eq _ h21, prevD_eq _ h32, id_f, Preadditive.add_comp,
      Category.assoc, hzero, comp_zero, hq, add_zero, Category.id_comp] at heq
    dsimp only [a₀]
    rw [Preadditive.comp_neg, ← Category.assoc]
    exact neg_eq_of_add_eq_zero_right heq.symm
  have hclosed : S.d 2 1 ≫ e.hom.f 1 ≫ a₀ = 0 := by
    rw [← e.hom.comm_assoc, ha₀, hzero]
  obtain ⟨a₁, ha₁, ha₁restriction⟩ :=
    exists_closedCochain_extension e 0 (e.hom.f 1 ≫ a₀) hclosed
  refine ⟨a₀ - a₁, by rw [Preadditive.comp_sub, ha₀, ha₁, sub_zero], ?_⟩
  rw [Preadditive.comp_sub, ha₁restriction, sub_self]

variable {E H M F H' ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
private theorem integrationClosed {φ : SmoothForm I M ℝ 2} (hφ : mextDeriv φ.val = 0) :
    (Cₘ I M).d 3 2 ≫ integrationIntCochain φ.val = 0 := by
  refine SSet.chainComplex_hom_ext fun σ ↦ ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  simp only [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply, ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul,
    ModuleCat.hom_zero, LinearMap.zero_apply]
  have hs := SmoothSimplex.sum_integral_δ_eq_zero_of_mextDeriv_eq_zero σ
    (φ.isSmoothForm.of_le (by exact_mod_cast le_top)) hφ
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hs
  let τ : SmoothSimplex I M 2 := (smoothSingularSubcomplex I M : SSet).δ i σ
  let g := ((smoothSingularSubcomplex I M : SSet).ιChainComplex (R := Zₘ) τ).hom
  let ev : (ℤ →ₗ[ℤ] (Cₘ I M).X 2) →+ (Cₘ I M).X 2 :=
    ⟨⟨fun l ↦ l 1, rfl⟩, fun _ _ ↦ rfl⟩
  change (integrationIntCochain φ.val).hom (ev (((-1 : ℤ) ^ (i : ℕ)) • g)) =
    ((-1 : ℝ) ^ (i : ℕ)) • τ.integral φ.val
  rw [map_zsmul ev, map_zsmul]
  change ((-1 : ℤ) ^ (i : ℕ)) • (integrationIntCochain φ.val).hom (g 1) = _
  rw [integrationIntCochain_ιChainComplex φ.val τ 1, one_smul, ← Int.cast_smul_eq_zsmul ℝ]
  simp

omit [FiniteDimensional ℝ F] in
private theorem integrationZero {N : Type} [TopologicalSpace N] [ChartedSpace H' N] :
    integrationIntCochain (0 : RoughForm I' N ℝ 2) = 0 := by
  refine SSet.chainComplex_hom_ext fun σ ↦ ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
  exact (integrationIntCochain_ιChainComplex (0 : RoughForm I' N ℝ 2) σ 1).trans (by simp)

variable (L : ι → Set M)
  [∀ j, ChartedSpace H' (L j)] [∀ j, SigmaCompactSpace (L j)] [∀ j, IsManifold I' ∞ (L j)]

private abbrev inclSide (j : ι) : Cₛ (L j) ⟶ Cₛ M :=
  SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal (L j)))) Zₘ

/-- Include integral smooth singular chains in the full singular chain complex. -/
abbrev smoothChainInclusion {G D N : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace D] [TopologicalSpace N] [ChartedSpace D N]
    (K : ModelWithCorners ℝ G D) : Cₘ K N ⟶ Cₛ N :=
  SSet.chainComplexMap (smoothSingularSubcomplex K N).ι Zₘ

set_option maxHeartbeats 700000 in
/-- A closed form vanishing on the boundary labels has a linear area evaluation on
`PolygonClass`. On a smooth ambient two-chain it evaluates as integration, and on a
smooth labelled one-chain it contributes zero. The two rules determine its value
on each class represented by smooth chains. -/
theorem exists_areaEvaluation (φ : SmoothForm I M ℝ 2) (hφ : mextDeriv φ.val = 0)
    (hSmooth : ∀ j, ContMDiff I' I ∞ (Subtype.val : L j → M))
    (hVan : ∀ j, mpullback I' I (Subtype.val : L j → M) φ.val = 0) :
    ∃ w : PolygonClass (TopCat.of M) L →ₗ[ℤ] ℝ,
      (∀ c : (Cₘ I M).X 2,
        w (ofChains (X := TopCat.of M) L ((smoothChainInclusion (N := M) I).f 2 c) 0) =
          (integrationIntCochain φ.val).hom c) ∧
      ∀ j (l : (Cₘ I' (L j)).X 1),
        w (ofChains (X := TopCat.of M) L 0 (side (X := TopCat.of M) L j 1
          ((smoothChainInclusion (N := L j) I').f 1 l))) = 0 := by
  classical
  let e := smoothSingularChainHomotopyEquiv I M Zₘ
  let eL (j : ι) := smoothSingularChainHomotopyEquiv I' (L j) Zₘ
  have hm : Mono (e.hom.f 1) := by
    rw [show e.hom = smoothChainInclusion (N := M) I from smoothSingularChainHomotopyEquiv_hom ..]
    infer_instance
  obtain ⟨b, hClosed, hRest⟩ :=
    exists_closedCochain_extension e 1 (integrationIntCochain φ.val) (integrationClosed hφ)
  have hRest' : (smoothChainInclusion (N := M) I).f 2 ≫ b = integrationIntCochain φ.val := by
    simpa only [e, smoothSingularChainHomotopyEquiv_hom] using hRest
  have hPrim (j : ι) : ∃ a : (Cₛ (L j)).X 1 ⟶ Rₘ,
      (Cₛ (L j)).d 2 1 ≫ a = (inclSide L j).f 2 ≫ b ∧
        (smoothChainInclusion (N := L j) I').f 1 ≫ a = 0 := by
    have hm' : Mono ((eL j).hom.f 0) := by
      rw [show (eL j).hom = smoothChainInclusion (N := L j) I' from
        smoothSingularChainHomotopyEquiv_hom ..]
      infer_instance
    have hnat : (eL j).hom ≫ inclSide L j =
        SSet.chainComplexMap (smoothSingularSubcomplexMap (Subtype.val : L j → M) (hSmooth j))
          Zₘ ≫ e.hom :=
      smoothSingularChainHomotopyEquiv_hom_naturality Zₘ (hSmooth j)
    let q := (inclSide L j).f 2 ≫ b
    have hq : (Cₛ (L j)).d 3 2 ≫ q = 0 := by
      dsimp only [q]
      rw [← Hom.comm_assoc, hClosed, comp_zero]
    have hz : (eL j).hom.f 2 ≫ q = 0 := by
      dsimp only [q]
      rw [← Category.assoc, ← comp_f, hnat, comp_f, Category.assoc, hRest,
        integrationIntCochain_naturality (hSmooth j), hVan j, integrationZero]
    simpa only [eL, smoothSingularChainHomotopyEquiv_hom] using
      exists_relativeCochain_primitive (eL j) q hq hz
  choose a₀ ha₀ ha₀rest using hPrim
  let A (j : ι) := Cₛ (L j)
  let a : (labelledChains (TopCat.of M) L).X 1 ⟶ Rₘ :=
    inv (sigmaComparison (eval _ _ 1) A) ≫ Sigma.desc a₀
  have ha (j : ι) : side (X := TopCat.of M) L j 1 ≫ a = a₀ j := by
    change (eval _ _ 1).map (Sigma.ι A j) ≫ inv (sigmaComparison (eval _ _ 1) A) ≫
      Sigma.desc a₀ = _
    rw [map_ι_comp_inv_sigmaComparison_assoc, Sigma.ι_comp_desc]
  let f := labelledInclusion (TopCat.of M) L
  have hcomp : (labelledChains (TopCat.of M) L).d 2 1 ≫ a = f.f 2 ≫ b := by
    rw [← cancel_epi (sigmaComparison (eval _ _ 2) A)]
    apply Sigma.hom_ext
    intro j
    rw [ι_comp_sigmaComparison_assoc, ι_comp_sigmaComparison_assoc]
    change (Sigma.ι A j).f 2 ≫ (labelledChains (TopCat.of M) L).d 2 1 ≫ a =
      (Sigma.ι A j).f 2 ≫ f.f 2 ≫ b
    rw [Hom.comm_assoc, show (Sigma.ι A j).f 1 = side (X := TopCat.of M) L j 1 from rfl, ha, ha₀,
      ← Category.assoc, ← comp_f,
      show Sigma.ι A j ≫ f = inclSide L j from Sigma.ι_comp_desc _ _]
  let P := polygonComplex (TopCat.of M) L
  let k : P.X 2 ⟶ Rₘ := sndX f 2 ≫ b + fstX f 2 1 rfl ≫ a
  have hk : P.d 3 2 ≫ k = 0 := by
    change d f 3 2 ≫ (sndX f 2 ≫ b + fstX f 2 1 rfl ≫ a) = 0
    rw [Preadditive.comp_add, d_sndX_assoc f 3 2 rfl, d_fstX_assoc f 3 2 1 rfl rfl,
      Preadditive.add_comp, Preadditive.neg_comp, Category.assoc, Category.assoc, Category.assoc,
      hClosed, hcomp, comp_zero, add_zero, add_neg_cancel]
  let w := P.descOpcycles k 3 (by simp) hk
  have hright : inrX f 2 ≫ P.pOpcycles 2 ≫ w = b := by
    rw [show P.pOpcycles 2 ≫ w = k from p_descOpcycles ..]
    simp only [k, Preadditive.comp_add, inrX_sndX_assoc, inrX_fstX_assoc f 2 1 rfl,
      zero_comp, add_zero]
  have hleft : inlX f 1 2 rfl ≫ P.pOpcycles 2 ≫ w = a := by
    rw [show P.pOpcycles 2 ≫ w = k from p_descOpcycles ..]
    dsimp only [k]
    rw [Preadditive.comp_add, inlX_sndX_assoc f 1 2 rfl, inlX_fstX_assoc f 1 2 rfl, zero_comp,
      zero_add]
  have hvalue (c : (Cₛ M).X 2) (l : (labelledChains (TopCat.of M) L).X 1) :
      w (ofChains (X := TopCat.of M) L c l) = b c - a l := by
    simp only [ofChains, map_sub]
    change (inrX f 2 ≫ P.pOpcycles 2 ≫ w) c - (inlX f 1 2 rfl ≫ P.pOpcycles 2 ≫ w) l = _
    rw [hright, hleft]
  refine ⟨w.hom, fun c ↦ ?_, fun j l ↦ ?_⟩
  · change w (ofChains (X := TopCat.of M) L ((smoothChainInclusion (N := M) I).f 2 c) 0) = _
    rw [hvalue, map_zero, sub_zero, ← ModuleCat.comp_apply, hRest']
  · change w (ofChains (X := TopCat.of M) L 0
      (side (X := TopCat.of M) L j 1 ((smoothChainInclusion (N := L j) I').f 1 l))) = 0
    rw [hvalue, map_zero, ← ModuleCat.comp_apply, ha, ← ModuleCat.comp_apply, ha₀rest]
    simp

/-- Choose an area evaluation with the smooth-chain normalization. All choices satisfying
this normalization have the same value on classes represented by smooth chains. -/
def areaEvaluation (φ : SmoothForm I M ℝ 2) (hφ : mextDeriv φ.val = 0)
    (hSmooth : ∀ j, ContMDiff I' I ∞ (Subtype.val : L j → M))
    (hVan : ∀ j, mpullback I' I (Subtype.val : L j → M) φ.val = 0) :
    PolygonClass (TopCat.of M) L →ₗ[ℤ] ℝ :=
  (exists_areaEvaluation L φ hφ hSmooth hVan).choose

/-- A smooth ambient two-chain with two labelled smooth sides evaluates to its integral. -/
theorem areaEvaluation_of_twoSmoothSides
    {L : Fin 2 → Set M}
    [∀ j, ChartedSpace H' (L j)] [∀ j, SigmaCompactSpace (L j)] [∀ j, IsManifold I' ∞ (L j)]
    (φ : SmoothForm I M ℝ 2) (hφ : mextDeriv φ.val = 0)
    (hSmooth : ∀ j, ContMDiff I' I ∞ (Subtype.val : L j → M))
    (hVan : ∀ j, mpullback I' I (Subtype.val : L j → M) φ.val = 0)
    (c : (Cₘ I M).X 2) (l : ∀ j, (Cₘ I' (L j)).X 1) :
    areaEvaluation L φ hφ hSmooth hVan
      (ofChains (X := TopCat.of M) L ((smoothChainInclusion (N := M) I).f 2 c)
        (side (X := TopCat.of M) L 0 1 ((smoothChainInclusion (N := L 0) I').f 1 (l 0)) +
          side (X := TopCat.of M) L 1 1 ((smoothChainInclusion (N := L 1) I').f 1 (l 1)))) =
      (integrationIntCochain φ.val).hom c := by
  classical
  let c' := (smoothChainInclusion (N := M) I).f 2 c
  let l₀ := side (X := TopCat.of M) L 0 1 ((smoothChainInclusion (N := L 0) I').f 1 (l 0))
  let l₁ := side (X := TopCat.of M) L 1 1 ((smoothChainInclusion (N := L 1) I').f 1 (l 1))
  let w := areaEvaluation L φ hφ hSmooth hVan
  have hsplit : ofChains (X := TopCat.of M) L c' (l₀ + l₁) =
      (ofChains (X := TopCat.of M) L c' 0 + ofChains (X := TopCat.of M) L 0 l₀) +
        ofChains (X := TopCat.of M) L 0 l₁ := by
    rw [← ofChains_add, ← ofChains_add]
    simp
  have hnorm := (exists_areaEvaluation L φ hφ hSmooth hVan).choose_spec
  change w (ofChains (X := TopCat.of M) L c' (l₀ + l₁)) = _
  rw [hsplit, map_add, map_add, show w (ofChains (X := TopCat.of M) L c' 0) = _ from hnorm.1 c,
    show w (ofChains (X := TopCat.of M) L 0 l₀) = 0 from hnorm.2 0 (l 0),
    show w (ofChains (X := TopCat.of M) L 0 l₁) = 0 from hnorm.2 1 (l 1)]
  simp

end PolygonClass
end JainFirst
