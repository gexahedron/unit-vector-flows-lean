module

public import JainFirst.Unconditional.Extraction.EnergyArea.AreaFamily
import all JainFirst.PolygonArea
import all JainFirst.RelativeArea
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Actual relative restriction of label-specific-model area evaluation

The ambient and labelled-side smooth-chain normalizations derive the actual relative
integration pairing on every individual label. Each label retains its own smooth model.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory HomologicalComplex TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.Extraction.EnergyArea

open JainFirst.PolygonClass

set_option autoImplicit false

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X:max => SSet.chainComplex (TopCat.toSSet.obj (TopCat.of X)) Zₘ
local notation "Cₘ" I:max X:max => SSet.chainComplex (smoothSingularSubcomplex I X : SSet) Zₘ

variable {E H M ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold I ∞ M]
  (L : ι → Set M) {F H' : ι → Type}
  [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]
  [∀ j, FiniteDimensional ℝ (F j)] [∀ j, TopologicalSpace (H' j)]
  (I' : ∀ j, ModelWithCorners ℝ (F j) (H' j))
  [∀ j, ChartedSpace (H' j) (L j)] [∀ j, SigmaCompactSpace (L j)]
  [∀ j, IsManifold (I' j) ∞ (L j)]

/-- A smooth ambient chain and one smooth labelled side evaluate to the ambient
integral, using precisely the chosen label's native smooth model. -/
theorem areaEvaluationFamily_of_smoothSide
    (φ : SmoothForm I M ℝ 2) (hφ : mextDeriv φ.val = 0)
    (hSmooth : ∀ j, ContMDiff (I' j) I ∞ (Subtype.val : L j → M))
    (hVan : ∀ j, mpullback (I' j) I (Subtype.val : L j → M) φ.val = 0)
    (j : ι) (c : (Cₘ I M).X 2) (l : (Cₘ (I' j) (L j)).X 1) :
    areaEvaluationFamily L I' φ hφ hSmooth hVan
      (ofChains (X := TopCat.of M) L ((smoothChainInclusion I).f 2 c)
        (side (X := TopCat.of M) L j 1 ((smoothChainInclusion (I' j)).f 1 l))) =
      integrationIntCochain φ.val c := by
  have hsplit := ofChains_add (X := TopCat.of M) L
    ((smoothChainInclusion I).f 2 c) 0 0
    (side (X := TopCat.of M) L j 1 ((smoothChainInclusion (I' j)).f 1 l))
  simp only [add_zero, zero_add] at hsplit
  rw [hsplit, map_add]
  exact (congrArg₂ (· + ·)
    (areaEvaluationFamily_ambient L I' φ hφ hSmooth hVan c)
    (areaEvaluationFamily_side L I' φ hφ hSmooth hVan j l)).trans (add_zero _)

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- The family-labelled area restricts to actual relative integration on every
individual label, even when its native smooth model differs from all other labels. -/
theorem areaEvaluationFamily_disc
    (φ : SmoothForm I M ℝ 2) (hφ : mextDeriv φ.val = 0)
    (hSmooth : ∀ j, ContMDiff (I' j) I ∞ (Subtype.val : L j → M))
    (hVan : ∀ j, mpullback (I' j) I (Subtype.val : L j → M) φ.val = 0)
    (j : ι) (z : ↥((TopPair.ofSubset (X := TopCat.of M) (L j)).singularHomology Zₘ 2)) :
    areaEvaluationFamily L I' φ hφ hSmooth hVan (disc (X := TopCat.of M) L j z) =
      relativeArea (hSmooth j) (by exact Topology.IsEmbedding.subtypeVal)
        φ hφ (hVan j) z := by
  let he : Topology.IsEmbedding (Subtype.val : L j → M) := Topology.IsEmbedding.subtypeVal
  let P := smoothRelativePair (hSmooth j) he
  let R := P.chainComplex Zₘ
  let e := smoothRelativeHomologyIso (hSmooth j) he (n := 2)
  obtain ⟨x, hx⟩ := R.moduleCat_homologyπ_surjective 2 (e.inv z)
  have hex := (shortExact_iff_degreewise_shortExact _).mp
    (P.shortExact_chainComplexShortComplex Zₘ)
  have hsur : Function.Surjective
      ((P.chainComplexπ Zₘ).f 2 : (Cₘ I M).X 2 → R.X 2) :=
    (hex 2).moduleCat_surjective_g
  obtain ⟨c, hc⟩ := hsur (R.iCycles 2 x)
  change (Cₘ I M).X 2 at c
  have hdc : (P.chainComplexπ Zₘ).f 1 ((Cₘ I M).d 2 1 c) = 0 := by
    change (P.chainComplexπ Zₘ).f 1 ((P.right.chainComplex Zₘ).d 2 1 c) = 0
    rw [← ModuleCat.comp_apply, ← (P.chainComplexπ Zₘ).comm, ModuleCat.comp_apply, hc]
    exact R.iCycles_d_apply 2 1 x
  have hex1 : ∀ v : (Cₘ I M).X 1, (P.chainComplexπ Zₘ).f 1 v = 0 →
      ∃ l : (Cₘ (I' j) (L j)).X 1,
        (SSet.chainComplexMap (smoothSingularSubcomplexMap _ (hSmooth j)) Zₘ).f 1 l = v :=
    (ShortComplex.moduleCat_exact_iff _).mp (hex 1).exact
  obtain ⟨l, hl⟩ := hex1 _ hdc
  let c' := (smoothChainInclusion (N := M) I).f 2 c
  let l' := (smoothChainInclusion (N := L j) (I' j)).f 1 l
  have hbound : (Cₛ M).d 2 1 c' =
      ((TopPair.ofSubset (X := TopCat.of M) (L j)).singularChainComplexShortComplex Zₘ).f.f 1
        l' := by
    dsimp only [c', l']
    rw [← ModuleCat.comp_apply, (smoothChainInclusion I).comm, ModuleCat.comp_apply, ← hl]
    have hnat := congrArg (fun f ↦ f.f 1)
      (smoothSingularChainHomotopyEquiv_hom_naturality Zₘ (hSmooth j))
    simp only [smoothSingularChainHomotopyEquiv_hom, comp_f] at hnat
    exact (ConcreteCategory.congr_hom hnat l).symm
  obtain ⟨y, hy, hdisc⟩ := disc_ofChains (X := TopCat.of M) L j c' l' hbound
  let g := SSetPair.chainComplexMap (smoothRelativeForgetful (hSmooth j) he) Zₘ
  have hcycle : y = cyclesMap g 2 x := by
    apply (ModuleCat.mono_iff_injective
      (((TopPair.ofSubset (X := TopCat.of M) (L j)).singularChainComplex Zₘ).iCycles 2)).mp
        inferInstance
    rw [hy, moduleCat_iCycles_cyclesMap_apply, ← hc]
    have hnat := congrArg (fun f ↦ f.f 2)
      (SSetPair.chainComplexπ_naturality Zₘ (smoothRelativeForgetful (hSmooth j) he))
    exact ConcreteCategory.congr_hom hnat c
  have hz : ((TopPair.ofSubset (X := TopCat.of M) (L j)).singularChainComplex Zₘ).homologyπ
      2 y = z := by
    rw [hcycle, ← moduleCat_homologyMap_homologyπ]
    change e.hom (R.homologyπ 2 x) = z
    rw [hx]
    exact ConcreteCategory.congr_hom e.inv_hom_id z
  rw [← hz, hdisc, areaEvaluationFamily_of_smoothSide]
  rw [hz]
  have hz' : z = e.hom (R.homologyπ 2 x) := by
    rw [hx]
    exact (ConcreteCategory.congr_hom e.inv_hom_id z).symm
  rw [hz']
  exact (relativeArea_apply_of_smooth_lift (hSmooth j) he φ hφ (hVan j) x c hc.symm).symm

end JainFirst.Unconditional.Extraction.EnergyArea
