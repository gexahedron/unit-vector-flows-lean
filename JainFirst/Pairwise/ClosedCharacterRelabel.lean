module

public import JainFirst.RelativeEvaluation
public import JainFirst.Native.BlockC2ClassNaturality
public import JainFirst.StripCompactnessRelativeCyclesCore
public import JainFirst.Pairwise.StripNativeLabelledClass
public import JainFirst.Floer.StripQuotientClass
import all JainFirst.Pairwise.StripNativeLabelledClass

/-! The same background branes evaluated after merely naming fewer boundary
labels. Equality is derived on closed classes from actual ordinary relative
disc restrictions, without choosing a new character or assuming equality of
open-class extensions. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Classical Set TauCeti
open scoped BigOperators

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Pairwise

open JainFirst.Native.Slice.Block

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {ι κ : Type} {X : TopCat.{0}} (K : κ → Set X)
    {M : ModuleCat.{0} ℤ} {χ : CohomologyTwo M X}
    (β : ∀ k, BackgroundBrane (TopPair.ofSubset (X := X) (K k)) M χ)
    (ρ : ι → κ)

/-- Restriction fixes every ambient point and retains each source label. -/
def characterRestrictionClassMap :
    PolygonClass X (fun j ↦ K (ρ j)) ⟶ PolygonClass X K :=
  PolygonClass.map (ι := ι) (κ := κ) (X := X) (Y := X)
    (fun j ↦ K (ρ j)) K (𝟙 X) ρ
    (fun (j : ι) (x : X) (h : x ∈ K (ρ j)) ↦ h)

theorem evaluate_restriction_disc (j : ι)
    (B : ↥((TopPair.ofSubset (X := X) (K (ρ j))).singularHomology Zₘ 2)) :
    PolygonClass.evaluate (X := X) K β
        (characterRestrictionClassMap K ρ
          (PolygonClass.disc (X := X) (fun j ↦ K (ρ j)) j B)) =
      PolygonClass.evaluate (X := X) (fun j ↦ K (ρ j)) (fun j ↦ β (ρ j))
        (PolygonClass.disc (X := X) (fun j ↦ K (ρ j)) j B) := by
  rw [characterRestrictionClassMap, polygonClass_map_disc]
  have he : TopPair.ofSubsetMap (𝟙 X)
      (show MapsTo (𝟙 X) (K (ρ j)) (K (ρ j)) from fun _ h ↦ h) =
        𝟙 (TopPair.ofSubset (X := X) (K (ρ j))) := by
    apply TopPair.hom_ext_of_fst
    rw [TopPair.ofSubsetMap_fst, TopPair.Hom.fst_id]
    rfl
  rw [he, TopPair.singularHomologyMap_id, ModuleCat.id_apply,
    PolygonClass.evaluate_disc, PolygonClass.evaluate_disc]

/-- The restricted branes are the very same original branes on every
closed class; the ambient simply-connected disc decomposition proves it. -/
theorem evaluate_restriction_closed [Fintype ι] [SimplyConnectedSpace X]
    (x : X) (j₀ : ι) (a : PolygonClass X (fun j ↦ K (ρ j)))
    (ha : PolygonClass.boundary (X := X) (fun j ↦ K (ρ j)) a = 0) :
    PolygonClass.evaluate (X := X) K β (characterRestrictionClassMap K ρ a) =
      PolygonClass.evaluate (X := X) (fun j ↦ K (ρ j)) (fun j ↦ β (ρ j)) a := by
  obtain ⟨z, hz⟩ := StripCompactness.exists_disc_sum_of_simplyConnected
    (X := X) (fun j ↦ K (ρ j)) x j₀ a ha
  rw [hz, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact evaluate_restriction_disc K β ρ j (z j)

end JainFirst.Pairwise

namespace JainFirst.Floer

open JainFirst.Pairwise
open scoped ContDiff Manifold

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
    {input output : HamiltonianChord D L₀ L₁}

/-- Reindexing the two physical sides back preserves the entire original
native class, including the complete open chord ends and all signed triangles. -/
theorem Strip.nativeClassUnrelabel_back_polygonClass (u : Strip D input output) :
    characterRestrictionClassMap (ι := Fin 2) (κ := Bool) (X := TopCat.of M)
        (stripLabels L₀ L₁) (finTwoEquiv : Fin 2 → Bool)
        (nativeClassUnrelabel (M := M) L₀ L₁ u.polygonClass) = u.polygonClass := by
  simp only [Strip.polygonClass_eq_signedSquareClass (I := I) (D := D) u]
  rw [nativeClassUnrelabel,
    signedSquareClass_map (Y := M) (W := M) (O := Bool) (A := Fin 2),
    characterRestrictionClassMap]
  erw [signedSquareClass_map (Y := M) (W := M) (O := Fin 2) (A := Bool)]
  simp only [Equiv.apply_symm_apply] ; rfl

end JainFirst.Floer
