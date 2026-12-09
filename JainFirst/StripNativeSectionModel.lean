module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.FiniteAtlas
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SecondCountable
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import Mathlib.Analysis.Normed.Group.Submodule
import all TauCeti.Geometry.Manifold.VectorBundle.Section.FiniteAtlas
import all TauCeti.Geometry.Manifold.VectorBundle.Section.Module

/-!
# Native global section models with exact boundary constraints

The parameter carrier consists of actual bundle sections, with pointwise linear
constraints and vanishing on an arbitrary prescribed set. The native finite-atlas
norm from Tau Ceti makes this closed subspace complete and second countable.
Bundle gluing, equivalence of atlas norms, and completeness of the native section
space are reused rather than postulated as properties of a new carrier.

Taking the bundle to be `End(TM)` and the fibre subspaces to be the compatible
Cayley equations gives the global linear parameter model. Constructing the
nonlinear compatible chart in this native model remains separate.
-/

public noncomputable section

open Bundle Function Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.UREG

set_option backward.isDefEq.respectTransparency false

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] {k : ℕ}

/-- Actual global `Cᵏ` sections satisfying fibrewise linear equations and exact
vanishing on the prescribed set. The definition is independent of every atlas. -/
def nativeSectionDirections (L : ∀ x, Submodule ℝ (V x)) (S : Set M) :
    Submodule ℝ Cₛ^k⟮I; F, V⟯ :=
  (⨅ x, (L x).comap (ContMDiffSection.evalLinearMap I F k V x)) ⊓
    ⨅ x ∈ S, (ContMDiffSection.evalLinearMap I F k V x).ker

/-- Native section constraints are exactly the stated pointwise equations. -/
@[simp]
theorem mem_nativeSectionDirections (L : ∀ x, Submodule ℝ (V x)) (S : Set M)
    (s : Cₛ^k⟮I; F, V⟯) :
    s ∈ nativeSectionDirections L S ↔ (∀ x, s x ∈ L x) ∧ ∀ x ∈ S, s x = 0 := by
  simp [nativeSectionDirections]

variable [ContMDiffVectorBundle k F V I] [IsManifold I k M]
  {ι : Type*} (e : ι → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)

/-- Every closed fibre equation and every prescribed pointwise boundary equation
is closed in the native section topology of a covering frame system. -/
theorem isClosed_nativeSectionDirections (hcover : ∀ x, ∃ i, x ∈ U i)
    (L : ∀ x, Submodule ℝ (V x)) (hL : ∀ x, IsClosed (L x : Set (V x))) (S : Set M) :
    letI := ContMDiffSection.frameTopology (I := I) (n := k) e U hU
    IsClosed (nativeSectionDirections (I := I) (F := F) (k := k) L S :
      Set Cₛ^k⟮I; F, V⟯) := by
  let _ := ContMDiffSection.frameTopology (I := I) (n := k) e U hU
  have heq : (nativeSectionDirections (I := I) (F := F) (k := k) L S :
      Set Cₛ^k⟮I; F, V⟯) =
      (⋂ x, {s | s x ∈ L x}) ∩ ⋂ x ∈ S, {s | s x = 0} := by
    ext s
    simp
  rw [heq]
  exact (isClosed_iInter fun x ↦ (hL x).preimage
    (ContMDiffSection.continuous_eval_const e U hU hcover x)).inter
      (isClosed_biInter fun x _ ↦ isClosed_eq
        (ContMDiffSection.continuous_eval_const e U hU hcover x) continuous_const)

section FiniteAtlas

variable [Fintype ι] {c : ∀ i, U i}
  {K : ∀ i, Compacts (extChartAt I (c i)).target}
  (hK : ∀ y : M, ∃ i, ∃ hyU : y ∈ U i,
    ∃ hy : (⟨y, hyU⟩ : U i) ∈ (extChartAt I (c i)).source,
      (⟨extChartAt I (c i) ⟨y, hyU⟩, (extChartAt I (c i)).map_source hy⟩ :
        (extChartAt I (c i)).target) ∈ interior (K i : Set (extChartAt I (c i)).target))

/-- The native finite-atlas norm with its original section addition exposed.
The metric and norm are exactly Tau Ceti's; exposing the additive instance lets
closed section submodules inherit their norm across module boundaries. -/
@[expose, instance_reducible]
def nativeSectionNormedAddCommGroup : NormedAddCommGroup Cₛ^k⟮I; F, V⟯ :=
  letI := ContMDiffSection.frameTopology (I := I) (n := k) e U hU
  letI : Norm Cₛ^k⟮I; F, V⟯ :=
    ⟨ContMDiffSection.finiteAtlasSeminorm e U hU c K k le_rfl⟩
  let hp := ContMDiffSection.withSeminorms_finiteAtlasSeminorm k e U hU hK
  NormedAddCommGroup.ofCoreReplaceTopology (𝕜 := ℝ)
    { norm_nonneg s := apply_nonneg _ s
      norm_smul a s := map_smul_eq_mul _ a s
      norm_triangle s t := map_add_le_add _ s t
      norm_eq_zero_iff s := ContMDiffSection.finiteAtlasSeminorm_eq_zero_iff e U hU
        (TauCeti.extChartAt_cover_of_interior_cover hK) k le_rfl s }
    (hp.topologicalSpace_eq_iInf.trans ciInf_unique)

/-- The exposed section norm is exactly the existing native finite-atlas norm,
including its metric and additive structure. -/
theorem nativeSectionNormedAddCommGroup_eq :
    nativeSectionNormedAddCommGroup (k := k) e U hU hK =
      ContMDiffSection.finiteAtlasNormedAddCommGroup k e U hU hK := by rfl

/-- The native finite-atlas norm is compatible with the actual scalar action
on sections, including after restriction to a closed parameter submodule. -/
@[expose, instance_reducible]
def nativeSectionNormedSpace :
    letI := nativeSectionNormedAddCommGroup (k := k) e U hU hK
    NormedSpace ℝ Cₛ^k⟮I; F, V⟯ := by
  letI := nativeSectionNormedAddCommGroup (k := k) e U hU hK
  refine { norm_smul_le := fun a s ↦ ?_ }
  change ContMDiffSection.finiteAtlasSeminorm e U hU c K k le_rfl (a • s) ≤
    ‖a‖ * ContMDiffSection.finiteAtlasSeminorm e U hU c K k le_rfl s
  exact (map_smul_eq_mul _ a s).le

/-- Native point evaluation is a bounded linear map in the actual global
finite-atlas `Cᵏ` norm. The fibre norm need not agree with a chosen frame norm. -/
def nativeSectionEval (x : M) :
    letI := nativeSectionNormedAddCommGroup (k := k) e U hU hK
    letI := nativeSectionNormedSpace (k := k) e U hU hK
    Cₛ^k⟮I; F, V⟯ →L[ℝ] V x := by
  letI := nativeSectionNormedAddCommGroup (k := k) e U hU hK
  letI := nativeSectionNormedSpace (k := k) e U hU hK
  exact ⟨ContMDiffSection.evalLinearMap I F k V x,
    ContMDiffSection.continuous_eval_const e U hU (TauCeti.cover_of_extChartAt_cover hK) x⟩

/-- Bounded native evaluation is the ordinary value of the global bundle section. -/
@[simp]
theorem nativeSectionEval_apply (x : M)
    (s : Cₛ^k⟮I; F, V⟯) : nativeSectionEval e U hU hK x s = s x := by rfl

/-- The native constrained parameter carrier is complete in the inherited global
`Cᵏ` norm, without assuming a right inverse or projection for its linear equations. -/
theorem completeSpace_nativeSectionDirections [LocallyCompactSpace E] [CompleteSpace F]
    (L : ∀ x, Submodule ℝ (V x)) (hL : ∀ x, IsClosed (L x : Set (V x))) (S : Set M) :
    letI := nativeSectionNormedAddCommGroup (k := k) e U hU hK
    CompleteSpace (nativeSectionDirections (I := I) (F := F) (k := k) L S) := by
  let _ := nativeSectionNormedAddCommGroup (k := k) e U hU hK
  let := ContMDiffSection.completeSpace_finiteAtlas k e U hU hK
  exact (isClosed_nativeSectionDirections e U hU (TauCeti.cover_of_extChartAt_cover hK)
    L hL S).completeSpace_coe

/-- The native global constrained parameter model is second countable. This uses
sigma-compact frame domains and a second-countable fibre, not a countability
assumption on the collection of sections or on the boundary set. -/
theorem secondCountable_nativeSectionDirections [LocallyCompactSpace E]
    [SecondCountableTopology F] [∀ i, SigmaCompactSpace (U i)]
    (L : ∀ x, Submodule ℝ (V x)) (S : Set M) :
    letI := nativeSectionNormedAddCommGroup (k := k) e U hU hK
    SecondCountableTopology (nativeSectionDirections (I := I) (F := F) (k := k) L S) := by
  let _ := nativeSectionNormedAddCommGroup (k := k) e U hU hK
  let : SecondCountableTopology Cₛ^k⟮I; F, V⟯ :=
    ContMDiffSection.secondCountableTopology_frameTopology_of_sigmaCompactDomains e U hU
  infer_instance

/-- The norm of a constrained native section is exactly the global finite-atlas
`Cᵏ` norm of its underlying section. -/
theorem norm_nativeSectionDirections (L : ∀ x, Submodule ℝ (V x)) (S : Set M)
    (s : nativeSectionDirections (I := I) (F := F) (k := k) L S) :
    letI := nativeSectionNormedAddCommGroup (k := k) e U hU hK
    letI := nativeSectionNormedSpace (k := k) e U hU hK
    ‖s‖ = ContMDiffSection.finiteAtlasSeminorm e U hU c K k le_rfl s.val := by rfl

end FiniteAtlas

end JainFirst.UREG
