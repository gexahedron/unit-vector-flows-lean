module

public import JainFirst.Unconditional.Polygon.Spec.GateFacts
import all JainFirst.Floer.ConsecutiveBlockFloerGeometry
import all JainFirst.Floer.StablePerturbationDescent
import all JainFirst.Floer.ConsecutiveBlockStructures
import all JainFirst.Floer.ConsecutiveMarkBlockMasks
import all JainFirst.Floer.ConsecutiveBlockPolygonData
import all JainFirst.Floer.ConsecutiveBlockHamiltonians
import all JainFirst.Floer.ConsecutiveBlockSeedFamily
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters

/-!
# Decoration invariance of `D⋆` on torus label paths (Gate 7 R0, polygon level)

The block polygon family reads a label path `X : Fin (n + 1) → O` only through its pair table
`pairTable P X i j = P (X i) (X j)` (`blockPolygonFamily_reindex`: it equals the family of the
table with the identity path; the stable block data read NONADJACENT block endpoints, so the
whole table is needed). The seed of `D⋆` has no label argument. Hence equal pair tables give
equal polygon data and `HEq` expansions of `D⋆ a` (`selectedGeometry_polygonData_eq_of_pairTable`,
`selectedGeometry_expand_heq_of_pairTable`), and on torus label paths (all labels decorated by the
torus) the tables agree (`selectedGeometry_pairData_torus_eq`): Gate 7's `hdecPoly`
(`selectedGeometry_decorationInvariance_torus`). Mixed paths are NOT claimed (the relative family
is chosen on raw labels).
-/

public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.Polygon

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section General

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M}

/-- The pair table of a label path. -/
@[expose] def pairTable (P : O → O → StripData form) {n : ℕ} (X : Fin (n + 1) → O) :
    Fin (n + 1) → Fin (n + 1) → StripData form :=
  fun i j ↦ P (X i) (X j)

variable (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M)
  (hJ : form.Compatible J)

/-- **Naturality**: the block polygon family of a label path is the block family of its pair
table along the identity path. -/
theorem blockPolygonFamily_reindex (n : ℕ) (X : Fin (n + 1) → O) (d : PolygonDomain n) :
    blockPolygonFamily P J hJ n X d = blockPolygonFamily (pairTable P X) J hJ n id d := by
  rcases n with _ | _ | k <;> rfl

/-- Equal pair tables give equal block polygon families. -/
theorem blockPolygonFamily_eq_of_pairTable {n : ℕ} {X X' : Fin (n + 1) → O}
    (h : pairTable P X = pairTable P X') :
    blockPolygonFamily P J hJ n X = blockPolygonFamily P J hJ n X' := by
  funext d
  rw [blockPolygonFamily_reindex P J hJ n X d, blockPolygonFamily_reindex P J hJ n X' d, h]

end General

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Label" => Option V2.Label
local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Fₛ" => sphereProductForm (Dart E)
local notation "J₀" => potentialProductStructure (Dart E)
local notation "hJ₀" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Λ" => V5.Native.HamiltonianSeedParameters

/-- The seeded block geometry of a pair table on the labels `Fin (n + 1)` (dummy supports and
degree; only its polygon data and expansions along the identity path are used). -/
@[expose] def tableGeometry (n : ℕ) (Q : Fin (n + 1) → Fin (n + 1) → StripData (I := Iₛ) Fₛ)
    (a : Λ) : FloerGeometry (form := Fₛ) (fun _ : Fin (n + 1) ↦ (univ : Set Mₛ)) :=
  blockSeedParameterGeometry (selectedSeed E) (selectedSeed_smooth E)
    (blockFloerGeometry (L := fun _ : Fin (n + 1) ↦ (univ : Set Mₛ)) Q J₀ hJ₀ (fun _ _ _ ↦ 0)) a

/-- `D⋆ a` along a label path is the table geometry of its pair table (polygon data). -/
theorem selectedGeometry_polygonData_reindex (a : Λ) (n : ℕ) (X : Fin (n + 1) → Label) :
    (selectedGeometry G φ a).polygonData n X =
      (tableGeometry n (pairTable (selectedPair G φ) X) a).polygonData n id := by
  funext d
  rcases n with _ | _ | k <;> rfl

/-- `D⋆ a` along a label path is the table geometry of its pair table (expansions). -/
theorem selectedGeometry_expand_reindex (a : Λ) (n : ℕ) (X : Fin (n + 1) → Label) :
    HEq ((selectedGeometry G φ a).expand n X)
      ((tableGeometry n (pairTable (selectedPair G φ) X) a).expand n id) := by
  rcases n with _ | _ | k <;> exact HEq.rfl

/-- **Equal pair tables give equal polygon data of `D⋆ a`.** -/
theorem selectedGeometry_polygonData_eq_of_pairTable (a : Λ) {n : ℕ} {X X' : Fin (n + 1) → Label}
    (h : pairTable (selectedPair G φ) X = pairTable (selectedPair G φ) X') :
    (selectedGeometry G φ a).polygonData n X = (selectedGeometry G φ a).polygonData n X' := by
  rw [selectedGeometry_polygonData_reindex G φ a n X, selectedGeometry_polygonData_reindex G φ a n X', h]

/-- **Equal pair tables give `HEq` expansions of `D⋆ a`.** -/
theorem selectedGeometry_expand_heq_of_pairTable (a : Λ) {n : ℕ} {X X' : Fin (n + 1) → Label}
    (h : pairTable (selectedPair G φ) X = pairTable (selectedPair G φ) X') :
    HEq ((selectedGeometry G φ a).expand n X) ((selectedGeometry G φ a).expand n X') := by
  have hQ : ∀ Q Q' : Fin (n + 1) → Fin (n + 1) → StripData (I := Iₛ) Fₛ, Q = Q' →
      HEq ((tableGeometry n Q a).expand n id) ((tableGeometry n Q' a).expand n id) := by
    rintro Q _ rfl
    rfl
  exact (selectedGeometry_expand_reindex G φ a n X).trans
    ((hQ _ _ h).trans (selectedGeometry_expand_reindex G φ a n X').symm)

/-- On torus label paths the pair tables of `P⋆` agree. -/
theorem pairTable_selectedPair_torus {n : ℕ} {X X' : Fin (n + 1) → Label}
    (hX : ∀ i, V2.decoration (X i) = .torus) (hX' : ∀ i, V2.decoration (X' i) = .torus) :
    pairTable (selectedPair G φ) X = pairTable (selectedPair G φ) X' := by
  funext i j
  simp only [pairTable]
  rw [selectedPair_torus G φ (hX i) (hX j), selectedPair_torus G φ (hX' i) (hX' j)]
  exact roundGraphHeightPairData_eq_of_decoration G φ ((hX i).trans (hX' i).symm)
    ((hX j).trans (hX' j).symm)

/-- **Gate 7 R0 (`hdecPoly`)**: on torus label paths the polygon data and the expansions of `D⋆ a`
depend only on the decorated path (all torus), for every arity and every seed parameter. -/
theorem selectedGeometry_decorationInvariance_torus (a : Λ) (n : ℕ)
    (X X' : Fin (n + 1) → Label) (hX : ∀ i, X i ∈ ({none, some .torus} : Set Label))
    (hX' : ∀ i, X' i ∈ ({none, some .torus} : Set Label)) :
    (selectedGeometry G φ a).polygonData n X = (selectedGeometry G φ a).polygonData n X' ∧
      HEq ((selectedGeometry G φ a).expand n X) ((selectedGeometry G φ a).expand n X') := by
  have hdec : ∀ Y : Fin (n + 1) → Label, (∀ i, Y i ∈ ({none, some .torus} : Set Label)) →
      ∀ i, V2.decoration (Y i) = .torus := by
    intro Y hY i
    rcases hY i with h | h <;> rw [h] <;> rfl
  have h := pairTable_selectedPair_torus G φ (hdec X hX) (hdec X' hX')
  exact ⟨selectedGeometry_polygonData_eq_of_pairTable G φ a h,
    selectedGeometry_expand_heq_of_pairTable G φ a h⟩

end JainFirst.Unconditional.Polygon
