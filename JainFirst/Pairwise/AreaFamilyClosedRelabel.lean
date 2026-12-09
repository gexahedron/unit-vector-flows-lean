module

public import JainFirst.Unconditional.Extraction.EnergyArea.AreaFamilyDiscRestriction
public import JainFirst.Native.BlockC2ClassNaturality
public import JainFirst.StripCompactnessRelativeCyclesCore

/-!
# Actual family area under closed-class restriction of boundary labels

Restricting a physical boundary family uses the very same native model,
atlas, inclusion and form at every source label. Actual disc restrictions
and actual disc decomposition identify the two area evaluations on closed
classes. No equality of arbitrarily chosen open-class extensions is assumed.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Classical Set TauCeti
open scoped BigOperators ContDiff Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace JainFirst.Unconditional.Extraction.EnergyArea

open JainFirst.Native.Slice.Block

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {E H M ι κ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold I ∞ M]
  (K : κ → Set M) {F H' : κ → Type}
  [∀ k, NormedAddCommGroup (F k)] [∀ k, NormedSpace ℝ (F k)]
  [∀ k, FiniteDimensional ℝ (F k)] [∀ k, TopologicalSpace (H' k)]
  (I' : ∀ k, ModelWithCorners ℝ (F k) (H' k))
  [∀ k, ChartedSpace (H' k) (K k)] [∀ k, SigmaCompactSpace (K k)]
  [∀ k, IsManifold (I' k) ∞ (K k)]
  (form : SmoothTwoForm I M) (hclosed : mextDeriv form.val = 0)
  (hSmooth : ∀ k, ContMDiff (I' k) I ∞ (Subtype.val : K k → M))
  (hVan : ∀ k, mpullback (I' k) I (Subtype.val : K k → M) form.val = 0)
  (ρ : ι → κ)

/-- Restriction names only boundary labels; it fixes the actual ambient. -/
def familyRestrictionClassMap :
    PolygonClass (TopCat.of M) (fun j ↦ K (ρ j)) ⟶
      PolygonClass (TopCat.of M) K :=
  PolygonClass.map (ι := ι) (κ := κ) (X := TopCat.of M) (Y := TopCat.of M)
    (fun j ↦ K (ρ j)) K (𝟙 (TopCat.of M)) ρ
    (fun (j : ι) (x : M) (h : x ∈ K (ρ j)) ↦ h)

theorem areaEvaluationFamily_restriction_disc (j : ι)
    (B : ↥((TopPair.ofSubset (X := TopCat.of M) (K (ρ j))).singularHomology Zₘ 2)) :
    areaEvaluationFamily K I' form hclosed hSmooth hVan
        (familyRestrictionClassMap K ρ
          (PolygonClass.disc (X := TopCat.of M) (fun j ↦ K (ρ j)) j B)) =
      areaEvaluationFamily (fun j ↦ K (ρ j)) (fun j ↦ I' (ρ j)) form hclosed
        (fun j ↦ hSmooth (ρ j)) (fun j ↦ hVan (ρ j))
        (PolygonClass.disc (X := TopCat.of M) (fun j ↦ K (ρ j)) j B) := by
  rw [familyRestrictionClassMap, polygonClass_map_disc]
  have he : TopPair.ofSubsetMap (𝟙 (TopCat.of M))
      (show MapsTo (𝟙 (TopCat.of M)) (K (ρ j)) (K (ρ j)) from fun _ h ↦ h) =
        𝟙 (TopPair.ofSubset (X := TopCat.of M) (K (ρ j))) := by
    apply TopPair.hom_ext_of_fst
    rw [TopPair.ofSubsetMap_fst, TopPair.Hom.fst_id]
    rfl
  rw [he, TopPair.singularHomologyMap_id, ModuleCat.id_apply,
    areaEvaluationFamily_disc, areaEvaluationFamily_disc]

/-- On complete-boundary-zero classes, the chosen family area and its
restricted native-model family have equal actual product-form integration. -/
theorem areaEvaluationFamily_restriction_closed [Fintype ι] [SimplyConnectedSpace M]
    (x : M) (j₀ : ι)
    (a : PolygonClass (TopCat.of M) (fun j ↦ K (ρ j)))
    (ha : PolygonClass.boundary (X := TopCat.of M) (fun j ↦ K (ρ j)) a = 0) :
    areaEvaluationFamily K I' form hclosed hSmooth hVan
        (familyRestrictionClassMap K ρ a) =
      areaEvaluationFamily (fun j ↦ K (ρ j)) (fun j ↦ I' (ρ j)) form hclosed
        (fun j ↦ hSmooth (ρ j)) (fun j ↦ hVan (ρ j)) a := by
  obtain ⟨z, hz⟩ := StripCompactness.exists_disc_sum_of_simplyConnected
    (X := TopCat.of M) (fun j ↦ K (ρ j)) x j₀ a ha
  rw [hz, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact areaEvaluationFamily_restriction_disc K I' form hclosed hSmooth hVan ρ j (z j)

end JainFirst.Unconditional.Extraction.EnergyArea
