module

public import JainFirst.Pairwise.NativeVertexSwapDegrees
public import JainFirst.Pairwise.IntegralCoefficientAssembly
import all JainFirst.Pairwise.NativeVertexSwapDegrees

/-!
# The integer degree shift of the native vertex swap

The existing integral coefficient construction assembles the actual trine and
torus degree vectors into one labelled evaluation. The physical swap permutes
that vector on closed classes. Its total degree therefore has a constant integer
shift on each fixed end-chain fibre, exactly as required for a Laurent endpoint
gauge.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Function TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise.NativeTorusWeights

open NativeTrineWeights IntegralCoefficients

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Dₘ" => ModuleCat.of ℤ (Fin 3 → ℤ)
local notation "P" => PolygonClass (TopCat.of TrineProduct) nativeLabels

/-- The actual integral degree character of either retained boundary label. -/
def nativeLabelIntegerDegreeHom :
    (b : Bool) → ↥((nativeLabelPair b).singularHomology Zₘ 2) →+ (Fin 3 → ℤ)
  | false => nativeTrineDoubleDegrees
  | true => nativeTorusDegrees

/-- The actual degree character with the existing integer module structures. -/
def nativeLabelIntegerDegreeLinear (b : Bool) :
    ↥((nativeLabelPair b).singularHomology Zₘ 2) →ₗ[ℤ] (Fin 3 → ℤ) where
  toFun := nativeLabelIntegerDegreeHom b
  map_add' := (nativeLabelIntegerDegreeHom b).map_add
  map_smul' z B := by
    simpa only [Int.cast_id, RingHom.id_apply] using
      map_intCast_smul (nativeLabelIntegerDegreeHom b) ℤ ℤ z B

/-- The native degree vectors, as morphisms of integral coefficient modules. -/
def nativeLabelIntegerDegrees (b : Bool) :
    (nativeLabelPair b).singularHomology Zₘ 2 ⟶ Dₘ :=
  ModuleCat.ofHom (nativeLabelIntegerDegreeLinear b)

/-- Both degree vectors restrict to twice the actual sphere projection degrees. -/
def nativeAbsoluteIntegerDegrees :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj Zₘ).obj (TopCat.of TrineProduct) ⟶ Dₘ :=
  ModuleCat.ofHom ((2 : ℕ) • trineProjectionDegrees)

theorem nativeLabelIntegerDegrees_absolute (b : Bool) :
    (nativeLabelPair b).singularHomologyπ Zₘ 2 ≫ nativeLabelIntegerDegrees b =
      nativeAbsoluteIntegerDegrees := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  cases b
  · exact nativeTrineDoubleDegrees_sphere s
  · exact nativeTorusDegrees_absolute s

/-- The common degree background is constructed in the integer lattice itself. -/
def nativeIntegerDegreeBackground : CohomologyTwo Dₘ (TopCat.of TrineProduct) :=
  ambientBackground (TopCat.of TrineProduct) Dₘ nativeAmbient_homologyOne_zero
    nativeAbsoluteIntegerDegrees

/-- Both actual boundary labels carry relative lifts of this integer background. -/
def nativeIntegerDegreeBranes (b : Bool) :
    BackgroundBrane (nativeLabelPair b) Dₘ nativeIntegerDegreeBackground :=
  brane (nativeLabelPair b) Dₘ (nativeLabel_homologyOne_zero b)
    nativeAmbient_homologyOne_zero (nativeLabelIntegerDegrees b)
    nativeAbsoluteIntegerDegrees (nativeLabelIntegerDegrees_absolute b)

/-- The actual integral degree vector of a labelled native class. -/
def nativePolygonDegrees : P →ₗ[ℤ] (Fin 3 → ℤ) :=
  PolygonClass.evaluate (X := TopCat.of TrineProduct) (M := Dₘ)
    (χ := nativeIntegerDegreeBackground) nativeLabels nativeIntegerDegreeBranes

/-- Every single-label class retains its original integral degree vector. -/
theorem nativePolygonDegrees_disc (b : Bool)
    (B : ↥((nativeLabelPair b).singularHomology Zₘ 2)) :
    nativePolygonDegrees (PolygonClass.disc (X := TopCat.of TrineProduct) nativeLabels b B) =
      nativeLabelIntegerDegrees b B := by
  rw [nativePolygonDegrees, PolygonClass.evaluate_disc]
  exact brane_evaluate _ _ _ _ _ _ _ B

/-- The integer labelled evaluation retains the common sphere degrees. -/
theorem nativePolygonDegrees_absolute (s : IntegralSecondHomology TrineProduct) :
    nativePolygonDegrees (PolygonClass.absolute (X := TopCat.of TrineProduct) nativeLabels s) =
      (2 : ℕ) • trineProjectionDegrees s := by
  erw [nativePolygonDegrees, PolygonClass.evaluate_absolute]
  exact ConcreteCategory.congr_hom
    (ambientBackground_kronecker (TopCat.of TrineProduct) Dₘ
      nativeAmbient_homologyOne_zero nativeAbsoluteIntegerDegrees) s

/-- Each relative degree vector undergoes the literal physical permutation. -/
theorem nativeLabelIntegerDegrees_swap (b : Bool)
    (B : ↥((nativeLabelPair b).singularHomology Zₘ 2)) (i : Fin 3) :
    nativeLabelIntegerDegrees b
      (TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (TopCat.ofHom trineAmbientSwap) (nativeLabels_swap_mem b)) Zₘ 2 B) i =
      nativeLabelIntegerDegrees b B (trineSwapIndex i) := by
  cases b
  · exact nativeTrineDoubleDegrees_swap B i
  · exact nativeTorusDegrees_swap B i

/-- On every closed native labelled class, the actual integer vector follows
exactly the geometric factor permutation. -/
theorem nativePolygonDegrees_swap_closed (a : P)
    (ha : PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels a = 0) :
    nativePolygonDegrees (nativeSwapLabelledClassMap a) =
      fun i ↦ nativePolygonDegrees a (trineSwapIndex i) := by
  obtain ⟨z, hz⟩ := StripCompactness.exists_disc_sum_of_boundary_eq_zero
    (X := TopCat.of TrineProduct) nativeLabels false nativeAmbient_chains_exact_one a ha
  rw [hz]
  funext i
  simp only [map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro b _
  rw [nativeSwapLabelledClassMap_disc, nativePolygonDegrees_disc, nativePolygonDegrees_disc]
  exact nativeLabelIntegerDegrees_swap b (z b) i

/-- Sum the actual native integer degree vector before any field specialization. -/
def nativePolygonTotalDegree : P →ₗ[ℤ] ℤ :=
  (∑ i : Fin 3, (LinearMap.proj i : (Fin 3 → ℤ) →ₗ[ℤ] ℤ)).comp nativePolygonDegrees

@[simp] theorem nativePolygonTotalDegree_apply (a : P) :
    nativePolygonTotalDegree a = ∑ i, nativePolygonDegrees a i := by
  simp [nativePolygonTotalDegree]

/-- The physical swap preserves total integer degree on closed labelled classes. -/
theorem nativePolygonTotalDegree_swap_closed (a : P)
    (ha : PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels a = 0) :
    nativePolygonTotalDegree (nativeSwapLabelledClassMap a) = nativePolygonTotalDegree a := by
  simp only [nativePolygonTotalDegree_apply, nativePolygonDegrees_swap_closed a ha]
  exact Equiv.sum_comp trineSwapIndex (nativePolygonDegrees a)

/-- For open classes, the integer discrepancy depends only on the actual end chain. -/
theorem nativePolygonTotalDegree_swap_same_boundary (a b : P)
    (h : PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels a =
      PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels b) :
    nativePolygonTotalDegree (nativeSwapLabelledClassMap a) - nativePolygonTotalDegree a =
      nativePolygonTotalDegree (nativeSwapLabelledClassMap b) - nativePolygonTotalDegree b := by
  have hz : PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels (a - b) = 0 := by
    rw [map_sub, h, sub_self]
  have he := nativePolygonTotalDegree_swap_closed (a - b) hz
  rw [map_sub, map_sub, map_sub] at he
  omega

/-- A fixed end-chain fibre has one integer degree shift under the physical swap. -/
theorem exists_nativePolygonTotalDegree_swap_shift (a : P) :
    ∃ k : ℤ, ∀ b : P,
      PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels b =
        PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels a →
      nativePolygonTotalDegree (nativeSwapLabelledClassMap b) = nativePolygonTotalDegree b + k := by
  refine ⟨nativePolygonTotalDegree (nativeSwapLabelledClassMap a) - nativePolygonTotalDegree a, ?_⟩
  intro b h
  have he := nativePolygonTotalDegree_swap_same_boundary b a h
  omega

/-- Specializing the actual integer vector recovers the existing native
coefficient evaluation on every closed labelled class. -/
theorem nativePolygonEvaluation_eq_degrees_closed {K : Type} [Field K]
    (lambda : Fin 3 → Kˣ) (a : P)
    (ha : PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels a = 0) :
    nativePolygonEvaluation lambda a =
      CanonicalDoubleWeights.sphereRootCharacter lambda (nativePolygonDegrees a) := by
  symm
  apply nativeEvaluation_agree_closed lambda
    ((CanonicalDoubleWeights.sphereRootCharacter lambda).toIntLinearMap.comp nativePolygonDegrees)
    _ a ha
  intro b B
  change CanonicalDoubleWeights.sphereRootCharacter lambda
    (nativePolygonDegrees (PolygonClass.disc (X := TopCat.of TrineProduct) nativeLabels b B)) = _
  rw [nativePolygonDegrees_disc]
  cases b <;> rfl

end JainFirst.Pairwise.NativeTorusWeights
