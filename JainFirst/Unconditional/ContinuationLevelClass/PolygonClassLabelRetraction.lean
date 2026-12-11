module

public import JainFirst.Unconditional.ContinuationLevelClass.PolygonClassInclusionCriterion
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.Algebra.Homology.ShortComplex.Colimit
import Mathlib.Algebra.Category.ModuleCat.AB
import all JainFirst.Floer.Cards.PolygonMapCore

/-!
# Label deformations preserve the full integral polygon class

A family of actual boundary inclusions with continuous retractions and
homotopy-inverse readbacks induces an injective map on labelled polygon
classes. The exact retraction supplies degree-zero chain injectivity.
Homotopy invariance and exact coproducts supply a quasi-isomorphism on the
whole labelled-chain complex. The mapping-cone criterion then applies to
classes with arbitrary end data.

Only the project-pinned homotopy-invariance, exact-coproduct and
mapping-cone results are used. The coproduct comparison below is written
from the pinned universal-property lemmas; no dependency revision changes
are required.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Function Set TauCeti
open HomologicalComplex

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace JainFirst.PolygonClass

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Ch" => ChainComplex (ModuleCat ℤ) ℕ
local notation "Cₛ" X:max => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ
local notation "𝔐" f:max => SSet.chainComplexMap (TopCat.toSSet.map f) Zₘ

private theorem quasiIso_sigma_map_of_quasiIso
    {ι : Type} {K A : ι → Ch} (f : ∀ i,K i ⟶ A i)
    (hf : ∀ i,QuasiIso (f i)) :
    QuasiIso (Limits.Sigma.map f) := by
  classical
  refine ⟨fun n ↦ ?_⟩
  let G := HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n
  have hComparison :
      sigmaComparison G K ≫ G.map (Limits.Sigma.map f) =
        Limits.Sigma.map (fun i ↦ G.map (f i)) ≫ sigmaComparison G A := by
    apply Sigma.hom_ext
    intro i
    rw [ι_comp_sigmaComparison_assoc,← G.map_comp,Sigma.ι_map,G.map_comp,
      Sigma.ι_map_assoc,ι_comp_sigmaComparison]
  have (i : ι) : IsIso (G.map (f i)) := by
    change IsIso (homologyMap (f i) n)
    exact (quasiIsoAt_iff_isIso_homologyMap (f i) n).mp ((hf i).quasiIsoAt n)
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have : IsIso (sigmaComparison G K ≫ G.map (Limits.Sigma.map f)) := by
    rw [hComparison]
    infer_instance
  exact IsIso.of_isIso_comp_left (sigmaComparison G K) (G.map (Limits.Sigma.map f))

/-- A continuous retraction of each literal label inclusion, together
with the actual homotopy-equivalence readback, makes the common-label
pushforward injective on the entire integral polygon-class module.
No closed-boundary assumption is imposed on either class. -/
theorem inclusion_map_injective_of_label_retractions
    {ι : Type} {X : TopCat.{0}} (L A : ι → Set X)
    (h : ∀ i,L i ⊆ A i)
    (e : ∀ i,ContinuousMap.HomotopyEquiv (L i) (A i))
    (hForward : ∀ i,(e i).toFun = ContinuousMap.inclusion (h i))
    (hRetraction : ∀ i,(e i).invFun.comp (ContinuousMap.inclusion (h i)) =
      ContinuousMap.id (L i)) :
    Function.Injective (map L A (𝟙 X) id h) := by
  let f (i : ι) : Cₛ (TopCat.of (L i)) ⟶ Cₛ (TopCat.of (A i)) :=
    𝔐 (TopCat.ofHom (ContinuousMap.inclusion (h i)))
  let g (i : ι) : Cₛ (TopCat.of (A i)) ⟶ Cₛ (TopCat.of (L i)) :=
    𝔐 (TopCat.ofHom (e i).invFun)
  have hLabelled : labelledMap L A (𝟙 X) id h = Limits.Sigma.map f := by
    apply Sigma.hom_ext
    intro i
    simp only [labelledMap,Sigma.ι_comp_desc,Sigma.ι_map]
    rfl
  have hEachQuasi (i : ι) : QuasiIso (f i) := by
    refine ⟨fun n ↦ ?_⟩
    rw [quasiIsoAt_iff_isIso_homologyMap]
    change IsIso (SSet.homologyMap
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion (h i)))) Zₘ n)
    rw [← hForward i]
    exact (e i).isIso_homologyMap Zₘ n
  have hQuasi : QuasiIso (labelledMap L A (𝟙 X) id h) := by
    rw [hLabelled]
    exact quasiIso_sigma_map_of_quasiIso f hEachQuasi
  have hEachSplit (i : ι) : f i ≫ g i = 𝟙 (Cₛ (TopCat.of (L i))) := by
    have hTop : TopCat.ofHom (ContinuousMap.inclusion (h i)) ≫
        TopCat.ofHom (e i).invFun = 𝟙 (TopCat.of (L i)) := by
      change TopCat.ofHom ((e i).invFun.comp (ContinuousMap.inclusion (h i))) = _
      rw [hRetraction i]
      rfl
    dsimp only [f,g,SSet.chainComplexMap]
    rw [← Functor.map_comp,← Functor.map_comp,hTop,
      CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]
  have hSplit : labelledMap L A (𝟙 X) id h ≫ Limits.Sigma.map g =
      𝟙 (labelledChains X L) := by
    rw [hLabelled,Sigma.map_comp_map]
    simp only [hEachSplit,Sigma.map_id]
  have hZeroSplit : (labelledMap L A (𝟙 X) id h).f 0 ≫
      (Limits.Sigma.map g).f 0 = 𝟙 ((labelledChains X L).X 0) := by
    have H := congrArg (fun q : labelledChains X L ⟶ labelledChains X L ↦ q.f 0) hSplit
    simpa only [HomologicalComplex.comp_f,HomologicalComplex.id_f] using H
  have hZero : Mono ((labelledMap L A (𝟙 X) id h).f 0) :=
    mono_of_mono_fac hZeroSplit
  exact inclusion_map_injective_of_labelled_chain_quasiIso L A h hQuasi hZero

end JainFirst.PolygonClass

#print axioms JainFirst.PolygonClass.inclusion_map_injective_of_label_retractions
