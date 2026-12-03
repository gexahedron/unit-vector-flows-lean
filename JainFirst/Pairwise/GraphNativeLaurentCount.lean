module

public import JainFirst.Pairwise.FiniteLaurentFamilies
public import JainFirst.Pairwise.GraphNativeCount
public import JainFirst.Pairwise.GraphCompletedInsertion

/-!
# Complete Laurent counts for the native base product

The actual isolated product carrier is a finite disjoint union of complete
local isolated carriers. The inactive factors contribute endpoint
compatibility and an openness predicate, both independent of the moving
strip. Combining the inserted local summable families therefore constructs
the full graph family and its degree support. No graph compactness,
regularity, or Fredholm-index assumption enters this construction.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators Manifold Classical

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.SplitProduct NativeTorusWeights TrineReindex Unconditional.PSS
  DiscreteLaurentCounts

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (D : V → StripData trineProductForm)
    (P : StripData (sphereProductForm (Dart E))) {c : ℝ}
    (hH : ∀ t x, P.hamiltonian (t,x) =
      c + ∑ v, (piData (D v)).hamiltonian (t,blockRestrict (vertexDartEquiv G φ) v x))
    (hJ : ∀ (t : ℝ) (x : Dart E → UnitSphere)
      (w : TangentSpace (sphereProductModel (Dart E)) x) (v : V) (i : Fin 3),
      P.complexStructure.tangentEndomorphism (t,x) w (vertexDartEquiv G φ ⟨v,i⟩) =
        (piData (D v)).complexStructure.tangentEndomorphism
          (t,blockRestrict (vertexDartEquiv G φ) v x)
          (fun j ↦ w (vertexDartEquiv G φ ⟨v,j⟩)) i)

local notation "ι" => vertexDartEquiv G φ
local notation "A" => fun v ↦ piData (D v)
local notation "L" => mem_vertexConstraint_iff G φ
local notation "T" => mem_base_torus G φ
local notation "cr" => chordRestrict ι A P hH L T
local notation "LocalChord" v => HamiltonianChord (D v) (nativeLabels false) (nativeLabels true)
local notation "GlobalChord" => HamiltonianChord P G.vertexConstraint (edgeStage (∅ : Finset E))

/-- A sector records its moving vertex and the two conditions on the fixed
inactive factors. Neither condition selects a subset of the moving fibre. -/
def NativeBaseSector (x y : GlobalChord) : Type :=
  Σ v : V, Σ h : PLift (∀ w, w ≠ v → cr w x = cr w y),
    PLift (inactiveOpen ι A P hH L T v h.down)

instance nativeBaseSectorFintype (x y : GlobalChord) :
    Fintype (NativeBaseSector G φ D P hH x y) := by
  unfold NativeBaseSector
  infer_instance

/-- Reassociate the existing exact product-carrier equivalence so that
the finite sector index is separate from the complete moving fibre. -/
def nativeBaseSectorEquiv (x y : GlobalChord) :
    IsolatedStrip x y ≃
      Σ z : NativeBaseSector G φ D P hH x y, IsolatedStrip (cr z.1 x) (cr z.1 y) :=
  (narySplitInactiveRigidEquiv ι A P hH hJ L T).trans
    { toFun := fun ⟨v, h, ho, q⟩ ↦ ⟨⟨v, h, ho⟩, q⟩
      invFun := fun ⟨⟨v, h, ho⟩, q⟩ ↦ ⟨v, h, ho, q⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

theorem nativeBaseSectorEquiv_symm_apply (x y : GlobalChord)
    (z : NativeBaseSector G φ D P hH x y)
    (q : IsolatedStrip (cr z.1 x) (cr z.1 y)) :
    (nativeBaseSectorEquiv G φ D P hH hJ x y).symm ⟨z, q⟩ =
      insertIsolatedOfInactive ι A P hH hJ L T z.1 z.2.1.down z.2.2.down q := by
  exact narySplitInactiveRigidEquiv_symm_apply ι A P hH hJ L T
    z.1 z.2.1.down z.2.2.down q

variable
    (hbelow : ∀ (v : V)
      (a b : HamiltonianChord (D v) (nativeLabels false) (nativeLabels true)),
      BddBelow (range (nativeIsolatedDegree (input := a) (output := b))))
    (hfinite : ∀ (v : V)
      (a b : HamiltonianChord (D v) (nativeLabels false) (nativeLabels true)) (n : ℤ),
      {q : IsolatedStrip a b | nativeIsolatedDegree q = n}.Finite)
    {F : Type} [Field F]

include hH hJ hbelow hfinite

/-- The existing completed insertion family, transported through the
actual tuple-coordinate homeomorphism of the native isolated carrier. -/
theorem exists_nativeBaseInsertedLaurentFamily (x y : GlobalChord)
    (v : V) (h : ∀ w, w ≠ v → cr w x = cr w y) (f : E → Fˣ) :
    ∃ (s : HahnSeries.SummableFamily ℤ F (IsolatedStrip (cr v x) (cr v y)))
      (a : (LaurentSeries F)ˣ),
      (∀ q, s q = (stageModuliWeight G φ (fun e ↦ completedEdgeUnit (f e))
        (insertModuli ι A P hH hJ L T v h q.val) : LaurentSeries F)) ∧
      s.hsum = (a : LaurentSeries F) * nativeLaurentCount
        (fun i ↦ (f (φ v i).val.1)⁻¹)
        (hbelow v (tupleChord (D v) (cr v x)) (tupleChord (D v) (cr v y)))
        (hfinite v (tupleChord (D v) (cr v x)) (tupleChord (D v) (cr v y))) := by
  obtain ⟨s, a, hs, hsum⟩ := exists_insertedLaurentFamily G φ
    (D := D) (x := fun w ↦ tupleChord (D w) (cr w x))
    (y := fun w ↦ tupleChord (D w) (cr w y)) v
    (fun w hw ↦ congrArg (tupleChord (D w)) (h w hw)) f
    (hbelow v _ _) (hfinite v _ _)
  refine ⟨HahnSeries.SummableFamily.Equiv (isolatedStripHomeomorph (D v)).symm.toEquiv s,
    a, ?_, ?_⟩
  · intro q
    change s (isolatedStripHomeomorph (D v) q) = _
    rw [hs]
    exact congrArg Units.val (stageModuliWeight_insertModuli G φ D P hH hJ v h
      (fun e ↦ completedEdgeUnit (f e)) q.val).symm
  · rw [HahnSeries.SummableFamily.hsum_equiv]
    exact hsum

/-- All actual isolated graph strips form a summable family. Its sum is
the finite sector sum of complete local counts with endpoint units. -/
theorem exists_nativeBaseLaurentFamily (x y : GlobalChord) (f : E → Fˣ) :
    ∃ (s : HahnSeries.SummableFamily ℤ F (IsolatedStrip x y))
      (a : NativeBaseSector G φ D P hH x y → (LaurentSeries F)ˣ),
      (∀ q, s q = (stageModuliWeight G φ (fun e ↦ completedEdgeUnit (f e)) q.val :
        LaurentSeries F)) ∧
      s.hsum = ∑ z : NativeBaseSector G φ D P hH x y,
        (a z : LaurentSeries F) * nativeLaurentCount
          (fun i ↦ (f (φ z.1 i).val.1)⁻¹)
          (hbelow z.1 (tupleChord (D z.1) (cr z.1 x)) (tupleChord (D z.1) (cr z.1 y)))
          (hfinite z.1 (tupleChord (D z.1) (cr z.1 x)) (tupleChord (D z.1) (cr z.1 y))) := by
  choose s a hs hsum using fun z : NativeBaseSector G φ D P hH x y ↦
    exists_nativeBaseInsertedLaurentFamily G φ D P hH hJ hbelow hfinite
      x y z.1 z.2.1.down f
  let e := nativeBaseSectorEquiv G φ D P hH hJ x y
  refine ⟨HahnSeries.SummableFamily.Equiv e.symm (finiteSigmaFamily s), a, ?_, ?_⟩
  · intro q
    obtain ⟨⟨z, u⟩, rfl⟩ := e.symm.surjective q
    change finiteSigmaFamily s (e (e.symm ⟨z, u⟩)) = _
    rw [Equiv.apply_symm_apply, finiteSigmaFamily_apply, hs]
    exact congrArg (fun q' : IsolatedStrip x y ↦
      (stageModuliWeight G φ (fun j ↦ completedEdgeUnit (f j)) q'.val : LaurentSeries F))
      (nativeBaseSectorEquiv_symm_apply G φ D P hH hJ x y z u).symm
  · rw [HahnSeries.SummableFamily.hsum_equiv, finiteSigmaFamily_hsum]
    exact Finset.sum_congr rfl fun z _ ↦ hsum z

/-- Local degree support implies the support of the actual graph degree.
The graph carrier requires no separate energy or compactness hypothesis. -/
theorem nativeBaseTotalDegree_support (x y : GlobalChord) :
    BddBelow (range (stageIsolatedTotalDegree G φ (input := x) (output := y))) ∧
      ∀ n : ℤ, {q : IsolatedStrip x y | stageIsolatedTotalDegree G φ q = n}.Finite := by
  obtain ⟨s, _a, hs, _hsum⟩ :=
    exists_nativeBaseLaurentFamily G φ D P hH hJ hbelow hfinite x y
      (fun _ : E ↦ (1 : ℚˣ))
  apply degree_support_of_monomialFamily (stageIsolatedTotalDegree G φ)
    (fun q ↦ stageModuliWeight G φ (fun _ : E ↦ (1 : ℚˣ)) q.val) s
  intro q
  rw [hs q]
  change (stripWeight (fun _ : E ↦ completedEdgeUnit (1 : ℚˣ))
    (stageModuliExponent G φ q.val) : LaurentSeries ℚ) = _
  rw [stripWeight_completedEdgeUnit]
  rfl

/-- Construct the complete base-stage count from finite local chord sets
and local Laurent support. Every graph exponent is its actual labelled
class evaluation; graph support is proved by product assembly. -/
def nativeBaseLaurentCounts (chords : ∀ v, Fintype (LocalChord v)) :
    LaurentStageCounts G ∅ where
  datum := P
  chords := by
    letI := chords
    letI : ∀ v, Finite (LocalChord v) := fun v ↦ inferInstance
    exact @Fintype.ofFinite GlobalChord (finite_nativeBase_chords G φ D P hH)
  exponent := stageIsolatedExponent G φ
  degree_bddBelow x y :=
    (nativeBaseTotalDegree_support G φ D P hH hJ hbelow hfinite x y).1
  degree_finite x y :=
    (nativeBaseTotalDegree_support G φ D P hH hJ hbelow hfinite x y).2

@[simp] theorem nativeBaseLaurentCounts_exponent
    (chords : ∀ v, Fintype (LocalChord v)) {x y : GlobalChord} (q : IsolatedStrip x y) :
    (nativeBaseLaurentCounts G φ D P hH hJ hbelow hfinite chords).exponent q =
      stageIsolatedExponent G φ q := rfl

/-- The complete matrix entry is the sum of the complete moving-factor
counts over the finite compatible sectors, with their actual endpoint units. -/
theorem nativeBaseLaurentCounts_matrix_decomposition
    (chords : ∀ v, Fintype (LocalChord v)) (f : E → Fˣ) (x y : GlobalChord) :
    ∃ a : NativeBaseSector G φ D P hH x y → (LaurentSeries F)ˣ,
      (nativeBaseLaurentCounts G φ D P hH hJ hbelow hfinite chords).matrix f y x =
        ∑ z : NativeBaseSector G φ D P hH x y,
          (a z : LaurentSeries F) * nativeLaurentCount
            (fun i ↦ (f (φ z.1 i).val.1)⁻¹)
            (hbelow z.1 (tupleChord (D z.1) (cr z.1 x)) (tupleChord (D z.1) (cr z.1 y)))
            (hfinite z.1 (tupleChord (D z.1) (cr z.1 x))
              (tupleChord (D z.1) (cr z.1 y))) := by
  obtain ⟨s, a, hs, hsum⟩ :=
    exists_nativeBaseLaurentFamily G φ D P hH hJ hbelow hfinite x y f
  let C := nativeBaseLaurentCounts G φ D P hH hJ hbelow hfinite chords
  let t := monomialFamily (C.degree (x := x) (y := y))
    (fun q ↦ (stripWeight f (C.exponent q) : F))
    (C.degree_bddBelow x y) (C.degree_finite x y)
  have ht : t = s := by
    apply HahnSeries.SummableFamily.ext
    intro q
    rw [hs q]
    change HahnSeries.single (-∑ e, stageModuliExponent G φ q.val e)
      (stripWeight f (stageModuliExponent G φ q.val) : F) =
      (stripWeight (fun e ↦ completedEdgeUnit (f e))
        (stageModuliExponent G φ q.val) : LaurentSeries F)
    rw [stripWeight_completedEdgeUnit]
    rfl
  refine ⟨a, ?_⟩
  change t.hsum = _
  rw [ht]
  exact hsum

/-- Vanishing of every complete local Laurent count gives the zero
canonical graph matrix. No global-support or regularity premise remains. -/
theorem nativeBaseLaurentCounts_matrix_zero
    (chords : ∀ v, Fintype (LocalChord v)) (f : E → Fˣ)
    (hz : ∀ (v : V) (a b : LocalChord v),
      nativeLaurentCount (fun i ↦ (f (φ v i).val.1)⁻¹)
        (hbelow v a b) (hfinite v a b) = 0) :
    (nativeBaseLaurentCounts G φ D P hH hJ hbelow hfinite chords).matrix f = 0 := by
  funext y x
  obtain ⟨a, ha⟩ := nativeBaseLaurentCounts_matrix_decomposition G φ D P hH hJ
    hbelow hfinite chords f x y
  rw [ha]
  exact Finset.sum_eq_zero fun z _ ↦ by
    rw [hz z.1 (tupleChord (D z.1) (cr z.1 x)) (tupleChord (D z.1) (cr z.1 y)), mul_zero]

end JainFirst.Pairwise.GraphCoefficients
