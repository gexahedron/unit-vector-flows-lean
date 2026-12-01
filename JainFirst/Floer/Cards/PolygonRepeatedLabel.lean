module

public import JainFirst.Floer.Cards.PolygonMapDisc
public import JainFirst.StripCompactnessRelativeCyclesCore
import all JainFirst.RelativeEvaluationCore

/-! When several labels are the same subspace, a relative cocycle gives a
normalization which vanishes on chains entirely contained in that subspace.
The induced values on closed labelled classes do not depend on this normalization. -/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Function Set TauCeti
open HomologicalComplex HomologicalComplex.homotopyCofiber
open scoped BigOperators

namespace JainFirst.PolygonClass

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ
local notation "Cᵣ" P => TopPair.singularChainComplex P Zₘ

variable {ι : Type} {X : TopCat.{0}} {M : ModuleCat.{0} ℤ}

set_option backward.isDefEq.respectTransparency false

/-- A relative degree-two class has a labelled extension vanishing on every
ambient chain in the repeated boundary subspace. -/
theorem exists_repeatedLabel_evaluation (A : Set X)
    (r : (TopPair.ofSubset A).singularCohomology Zₘ ℤ M 2) :
    ∃ E : PolygonClass X (fun _ : ι ↦ A) →ₗ[ℤ] M,
      (∀ (i : ι) (z : ↥((TopPair.ofSubset A).singularHomology Zₘ 2)),
        E (disc (fun _ : ι ↦ A) i z) =
          ((TopPair.ofSubset A).singularKronecker ℤ 2 r).hom z) ∧
      ∀ (c : (Cₛ (TopCat.of A)).X 2)
        (l : (labelledChains X (fun _ : ι ↦ A)).X 1),
        E (ofChains (fun _ : ι ↦ A)
          ((SSet.chainComplexMap (TopCat.toSSet.map
            (TopCat.ofHom (ContinuousMap.subtypeVal A))) Zₘ).f 2 c) l) = 0 := by
  let P := TopPair.ofSubset A
  let L : ι → Set X := fun _ ↦ A
  let f := labelledInclusion X L
  let q : (Cₛ X) ⟶ (Cᵣ P) := P.singularChainComplexπ Zₘ
  obtain ⟨y,hy⟩ := (P.singularCochainComplex Zₘ ℤ M).moduleCat_homologyπ_surjective 2 r
  let b := cochain (C := Cᵣ P) y
  let k := sndX f 2 ≫ q.f 2 ≫ b
  have hq : f ≫ q = 0 := by
    apply Sigma.hom_ext
    intro i
    simp only [f,labelledInclusion,Sigma.ι_comp_desc_assoc,comp_zero]
    exact P.chainComplexMap_comp_singularChainComplexπ Zₘ
  have hq₂ : f.f 2 ≫ q.f 2 = 0 := by
    rw [← comp_f,hq,zero_f]
  have hb : (Cᵣ P).d 3 2 ≫ b = 0 := ChainComplex.d_comp_linearYonedaObj_iCycles 2 3 y
  have hk : (polygonComplex X L).d 3 2 ≫ k = 0 := by
    change d f 3 2 ≫ sndX f 2 ≫ q.f 2 ≫ b = 0
    rw [d_sndX_assoc f 3 2 rfl,Preadditive.add_comp,Category.assoc,
      Category.assoc,reassoc_of% hq₂,zero_comp,comp_zero,zero_add]
    rw [← q.comm_assoc,hb,comp_zero,comp_zero]
  let w := (polygonComplex X L).descOpcycles k 3 (by simp) hk
  refine ⟨w.hom,?_,?_⟩
  · intro i z
    let g := discInclusion L i
    let d := discComparison L i
    have he : g.f 2 ≫ (polygonComplex X L).pOpcycles 2 ≫ w =
        d.f 2 ≫ b + (homotopyCofiber (pairInclusion X L i)).d 2 1 ≫ 0 := by
      rw [show w = _ from rfl,p_descOpcycles]
      change (discInclusion L i).f 2 ≫ sndX f 2 ≫ q.f 2 ≫ b = _
      rw [discInclusion_snd_assoc,comp_zero,add_zero,discComparison_f]
      rfl
    have h := cochain_evaluation g d w y 0 he
    have h' : disc L i ≫ w = P.singularKronecker ℤ 2 r := by
      rw [TopPair.singularKronecker_def,← hy]
      change inv (homologyMap d 2) ≫ homologyMap g 2 ≫
        (polygonComplex X L).homologyι 2 ≫ w = _
      rw [h,IsIso.inv_hom_id_assoc]
    exact ConcreteCategory.congr_hom h' z
  · intro c l
    change w (ofChains L _ l) = 0
    rw [ofChains,← ModuleCat.comp_apply,p_descOpcycles]
    change (sndX f 2 ≫ q.f 2 ≫ b) (inrX f 2 _ - inlX f 1 2 rfl l) = 0
    rw [map_sub,← ModuleCat.comp_apply (inrX f 2),
      ← ModuleCat.comp_apply (inlX f 1 2 rfl),inrX_sndX_assoc,inlX_sndX_assoc,
      zero_comp]
    change (q.f 2 ≫ b) _ - 0 = 0
    rw [sub_zero]
    have hz : (SSet.chainComplexMap (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.subtypeVal A))) Zₘ).f 2 ≫ q.f 2 = 0 := by
      simpa only [P,q,TopPair.ofSubset_map,comp_f,zero_f] using congrArg (fun g ↦ g.f 2)
        (P.chainComplexMap_comp_singularChainComplexπ Zₘ)
    rw [← ModuleCat.comp_apply,← Category.assoc,hz,zero_comp]
    rfl

/-- Equal ordinary relative restrictions determine an evaluation on every
closed labelled class whenever the ambient first homology vanishes. -/
theorem evaluations_agree_closed [Fintype ι] (L : ι → Set X) (i₀ : ι)
    (hX : (Cₛ X).ExactAt 1) (E F : PolygonClass X L →ₗ[ℤ] M)
    (hdisc : ∀ (i : ι) (z : ↥((TopPair.ofSubset (L i)).singularHomology Zₘ 2)),
      E (disc L i z) = F (disc L i z))
    (a : PolygonClass X L) (ha : boundary L a = 0) : E a = F a := by
  obtain ⟨z,hz⟩ := StripCompactness.exists_disc_sum_of_boundary_eq_zero L i₀ hX a ha
  rw [hz,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hdisc i (z i)

end JainFirst.PolygonClass
