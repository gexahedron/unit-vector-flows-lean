module

public import JainFirst.Unconditional.Polygon.Centre.SeedIndependence
import all JainFirst.Unconditional.Polygon.Centre.SeedIndependence
import all JainFirst.Floer.ConsecutiveBlockSeedFamily
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters

/-!
# Degree transport across seed parameters

The seed parameter changes only the stable one-forms of the selected geometry; the degree of a
chord is the degree of the underlying block geometry. This module proves

* `FloerGeometry.degree_cast_of_heq`: two Floer geometries with equal pair data and
  heterogeneously equal degree assignments assign the same degree to a chord and to its cast;
* `blockSeedFamilyFloerGeometry_degree_heq`: the seed family keeps the degree of its base geometry;
* `selectedGeometry_degree_heq`: `(D⋆ a).degree` is the degree of `selectedBlockGeometry`;
* **`selectedGeometry_degree_seed`**: `(D⋆ a').degree X Y (e g) = (D⋆ a).degree X Y g` for the
  seed-independence equivalence `e = selectedGeneratorsSeedEquiv G φ a a' X Y`.

No proof unfolds the selected geometry against a different seed parameter (a definitional
comparison of `D⋆ a` with `D⋆ a'` exhausts kernel memory); the transport goes through the
abstract lemma `FloerGeometry.degree_cast_of_heq`.
-/

public noncomputable section

open Set TauCeti
open scoped ContDiff ENNReal Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.FloerGeometry

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- Geometries with equal pair data and heterogeneously equal degrees assign the same degree to a
chord and to its cast. -/
theorem degree_cast_of_heq {S S' : FloerGeometry (form := form) L}
    (hP : S.pairData = S'.pairData) (hd : HEq S.degree S'.degree) (X Y : O)
    (h : S.Generators X Y = S'.Generators X Y) (k : S.Generators X Y) :
    S'.degree X Y (cast h k) = S.degree X Y k := by
  obtain ⟨P, pd, ex, deg⟩ := S
  obtain ⟨P', pd', ex', deg'⟩ := S'
  dsimp only at hP hd h k ⊢
  subst hP
  obtain rfl := eq_of_heq hd
  rw [cast_eq]

end JainFirst.Floer.FloerGeometry

namespace JainFirst.NativeInterface.V2

open Floer

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- The seed family keeps the degree assignment of its base geometry. -/
theorem blockSeedFamilyFloerGeometry_degree_heq (η : ℕ → ℂ → M → ℂ →L[ℝ] ℝ)
    (hη : ∀ r v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ η r p.1 p.2 v))
    (D : FloerGeometry (form := form) L) :
    HEq (blockSeedFamilyFloerGeometry η hη D).degree D.degree :=
  HEq.rfl

end JainFirst.NativeInterface.V2

namespace JainFirst.Unconditional.Polygon.Centre

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label

private theorem eq_seedFamily_aux (a : Λ) :
    selectedGeometry G φ a = blockSeedFamilyFloerGeometry (fun r ↦ selectedSeed E r a)
      (blockSeedFamilyParameter_smooth (selectedSeed E) (selectedSeed_smooth E) a)
      (selectedBlockGeometry G φ) :=
  rfl

/-- `D⋆ a` as the seed family over the selected block geometry (one unfolding step each). -/
theorem selectedGeometry_eq_seedFamily (a : Λ) :
    selectedGeometry G φ a = blockSeedFamilyFloerGeometry (fun r ↦ selectedSeed E r a)
      (blockSeedFamilyParameter_smooth (selectedSeed E) (selectedSeed_smooth E) a)
      (selectedBlockGeometry G φ) :=
  eq_seedFamily_aux G φ a

/-- The degree of `D⋆ a` is the degree of the selected block geometry, for every seed. -/
theorem selectedGeometry_degree_heq (a : Λ) :
    HEq (selectedGeometry G φ a).degree (selectedBlockGeometry G φ).degree := by
  rw [selectedGeometry_eq_seedFamily G φ a]
  exact blockSeedFamilyFloerGeometry_degree_heq _ _ _

private theorem apply_aux (a a' : Λ) (X Y : Label)
    (g : (selectedGeometry G φ a).Generators X Y) :
    selectedGeneratorsSeedEquiv G φ a a' X Y g =
      cast (selectedGeometry_generators_seed G φ a a' X Y) g :=
  rfl

/-- The seed transport of generators is a cast. -/
theorem selectedGeneratorsSeedEquiv_apply (a a' : Λ) (X Y : Label)
    (g : (selectedGeometry G φ a).Generators X Y) :
    selectedGeneratorsSeedEquiv G φ a a' X Y g =
      cast (selectedGeometry_generators_seed G φ a a' X Y) g :=
  apply_aux G φ a a' X Y g

/-- **Degree transport across seeds**: the seed-independence equivalence keeps the degree. -/
theorem selectedGeometry_degree_seed (a a' : Λ) (X Y : Label)
    (g : (selectedGeometry G φ a).Generators X Y) :
    (selectedGeometry G φ a').degree X Y (selectedGeneratorsSeedEquiv G φ a a' X Y g) =
      (selectedGeometry G φ a).degree X Y g := by
  rw [selectedGeneratorsSeedEquiv_apply]
  exact FloerGeometry.degree_cast_of_heq
    ((selectedGeometry_pairData G φ a).trans (selectedGeometry_pairData G φ a').symm)
    ((selectedGeometry_degree_heq G φ a).trans (selectedGeometry_degree_heq G φ a').symm) X Y _ g

end JainFirst.Unconditional.Polygon.Centre
