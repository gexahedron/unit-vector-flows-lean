module

public import JainFirst.Floer.GraphDiscNativeEvaluation
import all JainFirst.Floer.GraphDiscNativeEvaluation

/-!
# Intrinsic coordinate regrouping of the retained evaluation

For the graph branes, regrouping sphere and circle factors permutes their
literal product extended-chart coordinates.  This transport asks for that
exact chart identity and uses the same bounded linear coordinate map on
the derivative.  It never infers differentiability from a topological
chart or from a quotient-space homeomorphism.
-/

@[expose] public noncomputable section

open Function Manifold Set Topology
open scoped Manifold

namespace JainFirst.NativeInterface.V2.GraphDiscNativeEvaluation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {X X' Y Y' F F' H H' N N' M : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace N] [ChartedSpace H N]
  [TopologicalSpace N'] [ChartedSpace H' N']

/-- The actual product map and product operator retain the product of
the two original intrinsic chart evaluations and their kernel preimages. -/
def prod {M' : Type} {I : ModelWithCorners ℝ F H} {I' : ModelWithCorners ℝ F' H'}
    {embed : N → M} {embed' : N' → M'} {U : Set X} {U' : Set X'}
    {map : X → ℂ → M} {map' : X' → ℂ → M'}
    {A : X →L[ℝ] Y} {A' : X' →L[ℝ] Y'}
    (d : GraphDiscNativeEvaluation I embed U map A)
    (d' : GraphDiscNativeEvaluation I' embed' U' map' A') :
    GraphDiscNativeEvaluation (I.prod I') (Prod.map embed embed') (U ×ˢ U')
      (fun x z ↦ (map x.1 z, map' x.2 z)) (A.prodMap A') where
  region := d.region ×ˢ d'.region
  open_region := d.open_region.prod d'.open_region
  zero_mem := ⟨d.zero_mem, d'.zero_mem⟩
  region_subset := fun _ hx ↦ ⟨d.region_subset hx.1, d'.region_subset hx.2⟩
  centre := (d.centre, d'.centre)
  centre_map := Prod.ext d.centre_map d'.centre_map
  evaluation := Prod.map d.evaluation d'.evaluation
  evaluation_zero := Prod.ext d.evaluation_zero d'.evaluation_zero
  lift := by
    intro x hx
    obtain ⟨z, hz, hs, he⟩ := d.lift x.1 hx.1
    obtain ⟨z', hz', hs', he'⟩ := d'.lift x.2 hx.2
    refine ⟨(z, z'), Prod.ext hz hz', ?_, ?_⟩
    · rw [extChartAt_prod, PartialEquiv.prod_source]
      exact ⟨hs, hs'⟩
    · simp only [extChartAt_prod, PartialEquiv.prod_coe]
      exact Prod.ext he he'
  derivative := d.derivative.prodMap d'.derivative
  hasFDerivAt_zero := HasFDerivAt.prodMap (𝕜 := ℝ) (E := X) (F := F)
    (G := X') (G' := F') ((0 : X), (0 : X')) d.hasFDerivAt_zero d'.hasFDerivAt_zero
  kernel_onto := by
    intro v
    obtain ⟨x, hx, hv⟩ := d.kernel_onto v.1
    obtain ⟨x', hx', hv'⟩ := d'.kernel_onto v.2
    exact ⟨(x, x'), Prod.ext hx hx', Prod.ext hv hv'⟩

/-- Pull an intrinsic evaluation witness back along the same bounded
linear source equivalence as its physical map and actual operator. -/
def sourceEquiv {I : ModelWithCorners ℝ F H} {embed : N → M}
    {U : Set X} {map : X → ℂ → M} {A : X →L[ℝ] Y}
    (d : GraphDiscNativeEvaluation I embed U map A)
    (G : X' ≃L[ℝ] X) (T : Y ≃L[ℝ] Y') :
    GraphDiscNativeEvaluation I embed (G ⁻¹' U)
      (fun x z ↦ map (G x) z)
      (T.toContinuousLinearMap.comp (A.comp G.toContinuousLinearMap)) where
  region := G ⁻¹' d.region
  open_region := d.open_region.preimage G.continuous
  zero_mem := by simpa only [Set.mem_preimage, G.map_zero] using d.zero_mem
  region_subset := fun _ hx ↦ d.region_subset hx
  centre := d.centre
  centre_map := by simpa only [G.map_zero] using d.centre_map
  evaluation := d.evaluation ∘ G
  evaluation_zero := by simpa only [Function.comp_apply, G.map_zero] using d.evaluation_zero
  lift := fun x hx ↦ d.lift (G x) hx
  derivative := d.derivative.comp G.toContinuousLinearMap
  hasFDerivAt_zero := by
    have hd : HasFDerivAt d.evaluation d.derivative (G (0 : X')) := by
      simpa only [G.map_zero] using d.hasFDerivAt_zero
    exact hd.comp 0 G.toContinuousLinearMap.hasFDerivAt
  kernel_onto := by
    intro v
    obtain ⟨x, hx, hv⟩ := d.kernel_onto v
    refine ⟨G.symm x, ?_, ?_⟩
    · change T (A (G (G.symm x))) = 0
      rw [G.apply_symm_apply, hx, T.map_zero]
    · change d.derivative (G (G.symm x)) = v
      rwa [G.apply_symm_apply]


/-- Reindex the original intrinsic target when its literal extended
charts are intertwined by the specified bounded linear equivalence. -/
def reparametrize {I : ModelWithCorners ℝ F H} {I' : ModelWithCorners ℝ F' H'}
    {embed : N → M} {embed' : N' → M} {U : Set X}
    {map : X → ℂ → M} {A : X →L[ℝ] Y}
    (d : GraphDiscNativeEvaluation I embed U map A)
    (e : N ≃ N') (L : F ≃L[ℝ] F')
    (hEmbed : ∀ z, embed' (e z) = embed z)
    (hSource : ∀ z ∈ (extChartAt I d.centre).source,
      e z ∈ (extChartAt I' (e d.centre)).source)
    (hChart : ∀ z ∈ (extChartAt I d.centre).source,
      extChartAt I' (e d.centre) (e z) - extChartAt I' (e d.centre) (e d.centre) =
        L (extChartAt I d.centre z - extChartAt I d.centre d.centre)) :
    GraphDiscNativeEvaluation I' embed' U map A where
  region := d.region
  open_region := d.open_region
  zero_mem := d.zero_mem
  region_subset := d.region_subset
  centre := e d.centre
  centre_map := (hEmbed d.centre).trans d.centre_map
  evaluation := L ∘ d.evaluation
  evaluation_zero := by rw [Function.comp_apply, d.evaluation_zero, L.map_zero]
  lift := by
    intro x hx
    obtain ⟨z, hz, hs, he⟩ := d.lift x hx
    exact ⟨e z, (hEmbed z).trans hz, hSource z hs,
      (congrArg L he).trans (hChart z hs).symm⟩
  derivative := L.toContinuousLinearMap.comp d.derivative
  hasFDerivAt_zero := L.toContinuousLinearMap.hasFDerivAt.comp 0 d.hasFDerivAt_zero
  kernel_onto := by
    intro v
    obtain ⟨x, hx, hv⟩ := d.kernel_onto (L.symm v)
    refine ⟨x, hx, ?_⟩
    change L (d.derivative x) = v
    rw [hv, L.apply_symm_apply]

end JainFirst.NativeInterface.V2.GraphDiscNativeEvaluation
