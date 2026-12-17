module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.Algebra.Homology.Curved.HomComplex
public import TauCeti.Algebra.Homology.Periodic.Duplex.Basic
public import TauCeti.CommutativeAlgebra.MatrixFactorization.Basic
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.Algebra.Homology.ModuleCat.Minimal
import TauCeti.Algebra.Homology.Periodic.GlobalDimension
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# No orthogonality for matrix factorizations

This formalizes `lem:mf-no-orthogonality` from the proof of Jain's first conjecture.
Noncontractible matrix factorizations have nonzero minimal retracts. If the Hom complex
between the minimal retracts were acyclic, the finite global dimension of a regular
local ring would make it contractible. Reducing the contracting homotopy modulo the
maximal ideal would then force the complex itself to be zero.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive Module TauCeti
open scoped Pointwise

namespace JainFirst

universe u

section CurvedKernel

variable {R C : Type*} [CommRing R] [Category C] [Preadditive C] [Linear R C] [HasKernels C]
variable {w : R} {T X D : CurvedDuplex C w}

private noncomputable def curvedKernel (p : X ⟶ D) : CurvedDuplex C w where
  X₀ := kernel p.f₀
  X₁ := kernel p.f₁
  d₀ := kernel.lift p.f₁ (kernel.ι p.f₀ ≫ X.d₀) (by
    rw [Category.assoc, ← p.comm₀, kernel.condition_assoc, zero_comp])
  d₁ := kernel.lift p.f₀ (kernel.ι p.f₁ ≫ X.d₁) (by
    rw [Category.assoc, ← p.comm₁, kernel.condition_assoc, zero_comp])
  d₀_comp_d₁ := by
    rw [← cancel_mono (kernel.ι p.f₀), Category.assoc, kernel.lift_ι, kernel.lift_ι_assoc,
      Category.assoc, X.d₀_comp_d₁, Linear.comp_smul, Linear.smul_comp, Category.comp_id,
      Category.id_comp]
  d₁_comp_d₀ := by
    rw [← cancel_mono (kernel.ι p.f₁), Category.assoc, kernel.lift_ι, kernel.lift_ι_assoc,
      Category.assoc, X.d₁_comp_d₀, Linear.comp_smul, Linear.smul_comp, Category.comp_id,
      Category.id_comp]

private noncomputable def curvedKernelι (p : X ⟶ D) : curvedKernel p ⟶ X where
  f₀ := kernel.ι p.f₀
  f₁ := kernel.ι p.f₁
  comm₀ := (kernel.lift_ι _ _ _).symm
  comm₁ := (kernel.lift_ι _ _ _).symm

private theorem curvedKernelι_comp (p : X ⟶ D) : curvedKernelι p ≫ p = 0 := by
  ext
  · exact kernel.condition p.f₀
  · exact kernel.condition p.f₁

private instance curvedKernelι_mono (p : X ⟶ D) : Mono (curvedKernelι p) := by
  constructor
  intro Z a b h
  ext
  · apply (cancel_mono (kernel.ι p.f₀)).mp
    exact congrArg (fun f : Z ⟶ X ↦ f.f₀) h
  · apply (cancel_mono (kernel.ι p.f₁)).mp
    exact congrArg (fun f : Z ⟶ X ↦ f.f₁) h

private noncomputable def curvedKernelLift (p : X ⟶ D) (f : T ⟶ X) (h : f ≫ p = 0) :
    T ⟶ curvedKernel p where
  f₀ := kernel.lift p.f₀ f.f₀ (by simpa using congrArg (fun f : T ⟶ D ↦ f.f₀) h)
  f₁ := kernel.lift p.f₁ f.f₁ (by simpa using congrArg (fun f : T ⟶ D ↦ f.f₁) h)
  comm₀ := by
    apply (cancel_mono (kernel.ι p.f₁)).mp
    simp only [curvedKernel, Category.assoc, kernel.lift_ι]
    rw [kernel.lift_ι_assoc, kernel.lift_ι, f.comm₀] <;>
      first | simpa using congrArg (fun k : T ⟶ D ↦ k.f₀) h
            | simpa using congrArg (fun k : T ⟶ D ↦ k.f₁) h
  comm₁ := by
    apply (cancel_mono (kernel.ι p.f₀)).mp
    simp only [curvedKernel, Category.assoc, kernel.lift_ι]
    rw [kernel.lift_ι_assoc, kernel.lift_ι, f.comm₁] <;>
      first | simpa using congrArg (fun k : T ⟶ D ↦ k.f₀) h
            | simpa using congrArg (fun k : T ⟶ D ↦ k.f₁) h

private theorem curvedKernelLift_comp_ι (p : X ⟶ D) (f : T ⟶ X) (h : f ≫ p = 0) :
    curvedKernelLift p f h ≫ curvedKernelι p = f := by
  ext
  · exact kernel.lift_ι _ _ _
  · exact kernel.lift_ι _ _ _

private noncomputable def curvedKernelRetract (p : X ⟶ D) (s : D ⟶ X) (h : s ≫ p = 𝟙 D) :
    X ⟶ curvedKernel p :=
  curvedKernelLift p (𝟙 X - p ≫ s) (by simp [Category.assoc, h])

private theorem curvedKernelRetract_comp_ι (p : X ⟶ D) (s : D ⟶ X) (h : s ≫ p = 𝟙 D) :
    curvedKernelRetract p s h ≫ curvedKernelι p = 𝟙 X - p ≫ s :=
  curvedKernelLift_comp_ι p _ _

private theorem curvedKernelι_comp_retract (p : X ⟶ D) (s : D ⟶ X) (h : s ≫ p = 𝟙 D) :
    curvedKernelι p ≫ curvedKernelRetract p s h = 𝟙 (curvedKernel p) := by
  rw [← cancel_mono (curvedKernelι p), Category.assoc, curvedKernelRetract_comp_ι]
  simp [← Category.assoc, curvedKernelι_comp]

end CurvedKernel

variable {R : Type u} [CommRing R] {w : R}

namespace MatrixFactorization

/-- The curved duplex obtained by forgetting finite generation of its two components. -/
def toModuleDuplex (X : TauCeti.MatrixFactorization R w) : CurvedDuplex (ModuleCat.{u} R) w where
  X₀ := X.obj.X₀.obj
  X₁ := X.obj.X₁.obj
  d₀ := X.obj.d₀.hom
  d₁ := X.obj.d₁.hom
  d₀_comp_d₁ := congrArg (fun f ↦ f.hom) X.obj.d₀_comp_d₁
  d₁_comp_d₀ := congrArg (fun f ↦ f.hom) X.obj.d₁_comp_d₀

/-- Each differential of the factorization has image in `I` times its target. -/
private def IsMinimalAt (I : Ideal R) (X : TauCeti.MatrixFactorization R w) : Prop :=
  (∀ x, X.obj.d₀.hom.hom x ∈ I • (⊤ : Submodule R X.obj.X₁)) ∧
  (∀ x, X.obj.d₁.hom.hom x ∈ I • (⊤ : Submodule R X.obj.X₀))

/-- The two-periodic internal Hom complex between factorizations of the same potential. -/
def periodicHom (X Y : TauCeti.MatrixFactorization R w) :
    CochainComplex (ModuleCat.{u} R) (ZMod 2) :=
  (CurvedDuplex.toPeriodicComplex (ModuleCat.{u} R) R).obj
    (CurvedDuplex.homComplex (toModuleDuplex X) (toModuleDuplex Y))

private theorem linearMap_mem_smul_top {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Free R M] [Module.Finite R M] {I : Ideal R}
    (f : M →ₗ[R] N) (hf : ∀ x, f x ∈ I • (⊤ : Submodule R N)) :
    f ∈ I • (⊤ : Submodule R (M →ₗ[R] N)) := by
  classical
  let b := Module.Free.chooseBasis R M
  have hsum : f = ∑ i : Module.Free.ChooseBasisIndex R M, (b.coord i).smulRight (f (b i)) := by
    apply b.ext
    intro i
    rw [LinearMap.sum_apply, Fintype.sum_eq_single i]
    · simp
    · intro j hji
      simp [Basis.coord_apply, Basis.repr_self, hji]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ ↦
    (Submodule.smul_top_le_comap_smul_top I (LinearMap.smulRightₗ (b.coord i))) (hf _)

private theorem hom_mem_smul_top {M N : ModuleCat.{u} R}
    [Module.Free R M] [Module.Finite R M] {I : Ideal R} (f : M ⟶ N)
    (hf : ∀ x, f.hom x ∈ I • (⊤ : Submodule R N)) :
    f ∈ I • (⊤ : Submodule R (M ⟶ N)) :=
  (Submodule.smul_top_le_comap_smul_top I (ModuleCat.homLinearEquiv (S := R)).symm.toLinearMap)
    (linearMap_mem_smul_top f.hom hf)

private theorem prod_mem_smul_top {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {I : Ideal R} {x : M} {y : N}
    (hx : x ∈ I • (⊤ : Submodule R M)) (hy : y ∈ I • (⊤ : Submodule R N)) :
    (x, y) ∈ I • (⊤ : Submodule R (M × N)) := by
  have h₁ : (x, 0) ∈ I • (⊤ : Submodule R (M × N)) :=
    (Submodule.smul_top_le_comap_smul_top I (LinearMap.inl R M N)) hx
  have h₂ : (0, y) ∈ I • (⊤ : Submodule R (M × N)) :=
    (Submodule.smul_top_le_comap_smul_top I (LinearMap.inr R M N)) hy
  simpa using (I • (⊤ : Submodule R (M × N))).add_mem h₁ h₂

private theorem evenDifferential_mem_smul_top (X Y : CurvedDuplex (ModuleCat.{u} R) w)
    [Module.Free R X.X₀] [Module.Free R X.X₁] [Module.Finite R X.X₀] [Module.Finite R X.X₁]
    {I : Ideal R} (hX₀ : ∀ x, X.d₀.hom x ∈ I • (⊤ : Submodule R X.X₁))
    (hX₁ : ∀ x, X.d₁.hom x ∈ I • (⊤ : Submodule R X.X₀))
    (hY₀ : ∀ y, Y.d₀.hom y ∈ I • (⊤ : Submodule R Y.X₁))
    (hY₁ : ∀ y, Y.d₁.hom y ∈ I • (⊤ : Submodule R Y.X₀)) (f : X.EvenCochain Y) :
    X.evenDifferential Y f ∈ I • (⊤ : Submodule R (X.OddCochain Y)) := by
  rw [CurvedDuplex.evenDifferential_apply]
  apply prod_mem_smul_top <;> apply hom_mem_smul_top <;> intro x
  · exact (I • (⊤ : Submodule R Y.X₁)).sub_mem (hY₀ (f.1.hom x))
      ((Submodule.smul_top_le_comap_smul_top I f.2.hom) (hX₀ x))
  · exact (I • (⊤ : Submodule R Y.X₀)).sub_mem (hY₁ (f.2.hom x))
      ((Submodule.smul_top_le_comap_smul_top I f.1.hom) (hX₁ x))

private theorem oddDifferential_mem_smul_top (X Y : CurvedDuplex (ModuleCat.{u} R) w)
    [Module.Free R X.X₀] [Module.Free R X.X₁] [Module.Finite R X.X₀] [Module.Finite R X.X₁]
    {I : Ideal R} (hX₀ : ∀ x, X.d₀.hom x ∈ I • (⊤ : Submodule R X.X₁))
    (hX₁ : ∀ x, X.d₁.hom x ∈ I • (⊤ : Submodule R X.X₀))
    (hY₀ : ∀ y, Y.d₀.hom y ∈ I • (⊤ : Submodule R Y.X₁))
    (hY₁ : ∀ y, Y.d₁.hom y ∈ I • (⊤ : Submodule R Y.X₀)) (f : X.OddCochain Y) :
    X.oddDifferential Y f ∈ I • (⊤ : Submodule R (X.EvenCochain Y)) := by
  rw [CurvedDuplex.oddDifferential_apply]
  apply prod_mem_smul_top <;> apply hom_mem_smul_top <;> intro x
  · exact (I • (⊤ : Submodule R Y.X₀)).add_mem
      ((Submodule.smul_top_le_comap_smul_top I f.2.hom) (hX₀ x)) (hY₁ (f.1.hom x))
  · exact (I • (⊤ : Submodule R Y.X₁)).add_mem
      ((Submodule.smul_top_le_comap_smul_top I f.1.hom) (hX₁ x)) (hY₀ (f.2.hom x))

private theorem zero_of_acyclic_minimal [IsRegularLocalRing R]
    (K : CochainComplex (ModuleCat.{u} R) (ZMod 2))
    [∀ i, Projective (K.X i)] [∀ i, Module.Finite R (K.X i)]
    (hmin : K.IsMinimal) (hacy : K.Acyclic) : IsZero K := by
  obtain ⟨h⟩ := PeriodicComplex.nonempty_homotopy_zero_of_hasProjectiveDimensionLT hacy _
    (fun i ↦ TauCeti.IsRegularLocalRing.hasProjectiveDimensionLE_spanFinrank_maximalIdeal
      (K.cycles i)) (𝟙 K)
  have : IsIso (0 : K ⟶ K) := hmin.isIso_of_homotopy_id h.symm
  apply (IsZero.iff_id_eq_zero _).mpr
  simpa only [zero_comp] using (IsIso.hom_inv_id (0 : K ⟶ K)).symm

private theorem nontrivial_hom [Nontrivial R] (M N : ModuleCat.{u} R)
    [Module.Free R M] [Module.Free R N] [Nontrivial M] [Nontrivial N] : Nontrivial (M ⟶ N) := by
  let bM := Module.Free.chooseBasis R M
  let bN := Module.Free.chooseBasis R N
  let i : Module.Free.ChooseBasisIndex R M := Classical.choice inferInstance
  let j : Module.Free.ChooseBasisIndex R N := Classical.choice inferInstance
  apply nontrivial_of_ne (ModuleCat.ofHom ((bM.coord i).smulRight (bN j))) 0
  intro h
  have hz := congrArg (fun f : M ⟶ N ↦ f.hom (bM i)) h
  exact bN.ne_zero j (by simpa using hz)

private instance free_hom (M N : ModuleCat.{u} R)
    [Module.Free R M] [Module.Free R N] [Module.Finite R M] : Module.Free R (M ⟶ N) :=
  Module.Free.of_equiv (ModuleCat.homLinearEquiv (S := R)).symm

private instance finite_hom (M N : ModuleCat.{u} R)
    [Module.Free R M] [Module.Free R N] [Module.Finite R M] [Module.Finite R N] :
    Module.Finite R (M ⟶ N) :=
  Module.Finite.equiv (ModuleCat.homLinearEquiv (S := R)).symm

/-- The internal Hom of two nonzero minimal finite-projective matrix factorizations over a
regular local ring has nonzero cohomology in at least one parity. -/
private theorem not_acyclic_periodicHom_of_minimal [IsRegularLocalRing R]
    {X Y : TauCeti.MatrixFactorization R w}
    (hX : IsMinimalAt (IsLocalRing.maximalIdeal R) X)
    (hY : IsMinimalAt (IsLocalRing.maximalIdeal R) Y)
    (hXne : Nontrivial X.obj.X₀ ∨ Nontrivial X.obj.X₁)
    (hYne : Nontrivial Y.obj.X₀ ∨ Nontrivial Y.obj.X₁) :
    ¬ (periodicHom X Y).Acyclic := by
  let X' := toModuleDuplex X
  let Y' := toModuleDuplex Y
  have : Module.Finite R X'.X₀ := X.obj.X₀.property
  have : Module.Finite R X'.X₁ := X.obj.X₁.property
  have : Module.Finite R Y'.X₀ := Y.obj.X₀.property
  have : Module.Finite R Y'.X₁ := Y.obj.X₁.property
  have : Module.Projective R X'.X₀ := X.property.1
  have : Module.Projective R X'.X₁ := X.property.2
  have : Module.Projective R Y'.X₀ := Y.property.1
  have : Module.Projective R Y'.X₁ := Y.property.2
  have : Module.Free R X'.X₀ := Module.free_of_flat_of_isLocalRing
  have : Module.Free R X'.X₁ := Module.free_of_flat_of_isLocalRing
  have : Module.Free R Y'.X₀ := Module.free_of_flat_of_isLocalRing
  have : Module.Free R Y'.X₁ := Module.free_of_flat_of_isLocalRing
  let K := periodicHom X Y
  have : ∀ i, Projective (K.X i) := by
    intro i
    fin_cases i
    · change Projective (ModuleCat.of R (X'.EvenCochain Y'))
      exact ModuleCat.projective_of_categoryTheory_projective _
    · change Projective (ModuleCat.of R (X'.OddCochain Y'))
      exact ModuleCat.projective_of_categoryTheory_projective _
  have : ∀ i, Module.Finite R (K.X i) := by
    intro i
    fin_cases i
    · change Module.Finite R (X'.EvenCochain Y')
      infer_instance
    · change Module.Finite R (X'.OddCochain Y')
      infer_instance
  have hmin : K.IsMinimal := by
    rw [HomologicalComplex.isMinimal_iff_range_le_maximalIdeal_smul]
    intro i j
    fin_cases i <;> fin_cases j
    · change (K.d 0 0).hom.range ≤ _
      rw [show K.d 0 0 = 0 from K.shape 0 0 (by decide)]
      simp
    · rintro _ ⟨f, rfl⟩
      exact evenDifferential_mem_smul_top X' Y' hX.1 hX.2 hY.1 hY.2 f
    · rintro _ ⟨f, rfl⟩
      exact oddDifferential_mem_smul_top X' Y' hX.1 hX.2 hY.1 hY.2 f
    · change (K.d 1 1).hom.range ≤ _
      rw [show K.d 1 1 = 0 from K.shape 1 1 (by decide)]
      simp
  intro hacy
  have hzero := zero_of_acyclic_minimal K hmin hacy
  have h₀ : Subsingleton (X'.EvenCochain Y') :=
    ModuleCat.isZero_iff_subsingleton.mp
      ((HomologicalComplex.eval _ _ (0 : ZMod 2)).map_isZero hzero)
  have h₁ : Subsingleton (X'.OddCochain Y') :=
    ModuleCat.isZero_iff_subsingleton.mp
      ((HomologicalComplex.eval _ _ (1 : ZMod 2)).map_isZero hzero)
  rcases hXne with hX₀ | hX₁ <;> rcases hYne with hY₀ | hY₁
  · have : Nontrivial X'.X₀ := hX₀
    have : Nontrivial Y'.X₀ := hY₀
    have := nontrivial_hom X'.X₀ Y'.X₀
    exact (not_nontrivial_iff_subsingleton.mpr h₀) inferInstance
  · have : Nontrivial X'.X₀ := hX₀
    have : Nontrivial Y'.X₁ := hY₁
    have := nontrivial_hom X'.X₀ Y'.X₁
    exact (not_nontrivial_iff_subsingleton.mpr h₁) inferInstance
  · have : Nontrivial X'.X₁ := hX₁
    have : Nontrivial Y'.X₀ := hY₀
    have := nontrivial_hom X'.X₁ Y'.X₀
    exact (not_nontrivial_iff_subsingleton.mpr h₁) inferInstance
  · have : Nontrivial X'.X₁ := hX₁
    have : Nontrivial Y'.X₁ := hY₁
    have := nontrivial_hom X'.X₁ Y'.X₁
    exact (not_nontrivial_iff_subsingleton.mpr h₀) inferInstance

private theorem exists_functional_eq_one [IsLocalRing R] {M : Type u} [AddCommGroup M]
    [Module R M] [Module.Free R M] [Module.Finite R M] (x : M)
    (hx : x ∉ IsLocalRing.maximalIdeal R • (⊤ : Submodule R M)) :
    ∃ ℓ : M →ₗ[R] R, ℓ x = 1 := by
  classical
  let b := Module.Free.chooseBasis R M
  have hn : ∃ i, b.repr x i ∉ IsLocalRing.maximalIdeal R := by
    by_contra! hall
    apply hx
    rw [← b.sum_repr x]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul (hall i) Submodule.mem_top
  obtain ⟨i, hi⟩ := hn
  obtain ⟨a, ha⟩ := IsLocalRing.notMem_maximalIdeal.mp hi
  refine ⟨(↑a⁻¹ : R) • b.coord i, ?_⟩
  change (↑a⁻¹ : R) * b.coord i x = 1
  rw [b.coord_apply, ← ha, Units.inv_mul]

private theorem finrank_kernel_add_of_split [IsNoetherianRing R] [IsLocalRing R]
    {M N : FGModuleCat.{u} R} [Module.Projective R M] [Module.Projective R N] (p : M ⟶ N)
    (s : N ⟶ M) (h : s ≫ p = 𝟙 _) :
    Module.finrank R (↥(kernel (C := FGModuleCat.{u} R) p)) + Module.finrank R N =
      Module.finrank R M := by
  let F := forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)
  let k := ((PreservesKernel.iso F p) ≪≫ ModuleCat.kernelIsoKer (F.map p)).toLinearEquiv
  have hk : Module.finrank R (↥(kernel (C := FGModuleCat.{u} R) p)) =
      Module.finrank R (LinearMap.ker p.hom.hom) := k.finrank_eq
  have hs : p.hom.hom.comp s.hom.hom = LinearMap.id :=
    congrArg (fun f : N ⟶ N ↦ f.hom.hom) h
  obtain ⟨e, _⟩ := ((LinearMap.exact_subtype_ker_map p.hom.hom).splitSurjectiveEquiv
    (LinearMap.ker p.hom.hom).injective_subtype) ⟨s.hom.hom, hs⟩
  have : Module.Projective R (LinearMap.ker p.hom.hom × N) := Module.Projective.of_equiv e
  have : Module.Projective R (LinearMap.ker p.hom.hom) :=
    Module.Projective.of_split (LinearMap.inl R _ N) (LinearMap.fst R _ N) (by ext; rfl)
  have : Module.Free R (LinearMap.ker p.hom.hom) := Module.free_of_flat_of_isLocalRing
  have : Module.Free R N := Module.free_of_flat_of_isLocalRing
  rw [hk, e.finrank_eq, Module.finrank_prod]

private theorem projective_of_retract {M N : FGModuleCat.{u} R} [Module.Projective R N]
    (i : M ⟶ N) (p : N ⟶ M) (h : i ≫ p = 𝟙 M) : Module.Projective R M :=
  Module.Projective.of_split i.hom.hom p.hom.hom
    (congrArg (fun f : M ⟶ M ↦ f.hom.hom) h)

private noncomputable abbrev rankSum (X : TauCeti.MatrixFactorization R w) : ℕ :=
  Module.finrank R X.obj.X₀ + Module.finrank R X.obj.X₁

private theorem exists_smaller_retract_of_contractible_summand [IsNoetherianRing R] [IsLocalRing R]
    {X D : TauCeti.MatrixFactorization R w} (p : X ⟶ D) (s : D ⟶ X)
    (h : s ≫ p = 𝟙 D) (hRank : 0 < rankSum D)
    (hD : 𝟙 D ∈ (TauCeti.MatrixFactorization.nullHomotopic (S := R) (w := w)).hom D D)
    (hX : 𝟙 X ∉ (TauCeti.MatrixFactorization.nullHomotopic (S := R) (w := w)).hom X X) :
    ∃ Y : TauCeti.MatrixFactorization R w, rankSum Y < rankSum X ∧
      (𝟙 Y ∉ (TauCeti.MatrixFactorization.nullHomotopic (S := R) (w := w)).hom Y Y) ∧
      ∃ (i : Y ⟶ X) (r : X ⟶ Y), i ≫ r = 𝟙 Y := by
  let K := curvedKernel p.hom
  have hp : s.hom ≫ p.hom = 𝟙 D.obj := congrArg (fun g : D ⟶ D ↦ g.hom) h
  let i := curvedKernelι p.hom
  let r := curvedKernelRetract p.hom s.hom hp
  have hir : i ≫ r = 𝟙 K := curvedKernelι_comp_retract p.hom s.hom hp
  let Y := TauCeti.MatrixFactorization.ofCurvedDuplex K
    (projective_of_retract i.f₀ r.f₀ (congrArg (fun f : K ⟶ K ↦ f.f₀) hir))
    (projective_of_retract i.f₁ r.f₁ (congrArg (fun f : K ⟶ K ↦ f.f₁) hir))
  let i' : Y ⟶ X := ⟨i⟩
  let r' : X ⟶ Y := ⟨r⟩
  have hr'i' : r' ≫ i' = 𝟙 X - p ≫ s :=
    ObjectProperty.hom_ext _ (curvedKernelRetract_comp_ι p.hom s.hom hp)
  refine ⟨Y, ?_, ?_, i', r', ObjectProperty.hom_ext _ hir⟩
  · have h₀ := finrank_kernel_add_of_split p.hom.f₀ s.hom.f₀
      (congrArg (fun f : D.obj ⟶ D.obj ↦ f.f₀) hp)
    have h₁ := finrank_kernel_add_of_split p.hom.f₁ s.hom.f₁
      (congrArg (fun f : D.obj ⟶ D.obj ↦ f.f₁) hp)
    change Module.finrank R (↥(kernel (C := FGModuleCat.{u} R) p.hom.f₀)) +
      Module.finrank R (↥(kernel (C := FGModuleCat.{u} R) p.hom.f₁)) <
        Module.finrank R X.obj.X₀ + Module.finrank R X.obj.X₁
    dsimp [rankSum] at hRank
    omega
  · intro hY
    let I := TauCeti.MatrixFactorization.nullHomotopic (S := R) (w := w)
    have hd : p ≫ s ∈ I.hom X X := by
      simpa using I.comp_mem_left p (I.comp_mem_right s hD)
    have hy : r' ≫ i' ∈ I.hom X X := by
      simpa using I.comp_mem_left r' (I.comp_mem_right i' hY)
    have := (I.hom X X).add_mem hy hd
    rw [hr'i', sub_add_cancel] at this
    exact hX this

private abbrev oddDisk (U : FGModuleCat.{u} R) [Module.Projective R U] :
    TauCeti.MatrixFactorization R w :=
  TauCeti.MatrixFactorization.ofCurvedDuplex
    { X₀ := U
      X₁ := U
      d₀ := w • 𝟙 U
      d₁ := 𝟙 U
      d₀_comp_d₁ := by simp
      d₁_comp_d₀ := by simp } inferInstance inferInstance

private theorem oddDisk_id_nullHomotopic (U : FGModuleCat.{u} R) [Module.Projective R U] :
    𝟙 (oddDisk (w := w) U) ∈
      (TauCeti.MatrixFactorization.nullHomotopic (S := R) (w := w)).hom _ _ := by
  rw [TauCeti.MatrixFactorization.mem_nullHomotopic_iff]
  let D := oddDisk (w := w) U
  let h₀ : D.obj.X₀ ⟶ D.obj.X₁ := 𝟙 U
  refine ⟨h₀, 0, ?_⟩
  ext : 1
  · rw [CurvedDuplex.nullHomotopicMap_f₀]
    change (w • 𝟙 U) ≫ (0 : U ⟶ U) + (𝟙 U ≫ 𝟙 U) = 𝟙 U
    simp
  · rw [CurvedDuplex.nullHomotopicMap_f₁]
    change (𝟙 U ≫ 𝟙 U) + (0 : U ⟶ U) ≫ (w • 𝟙 U) = 𝟙 U
    simp

private theorem coord_smulRight_comp [IsLocalRing R] {M N : FGModuleCat.{u} R}
    (f : M ⟶ N) (x : M) (ℓ : N →ₗ[R] R) (h : ℓ (f.hom.hom x) = 1) :
    FGModuleCat.ofHom ((LinearMap.id : R →ₗ[R] R).smulRight x) ≫ f ≫
      FGModuleCat.ofHom ℓ = 𝟙 (FGModuleCat.of R R) := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change ℓ (f.hom.hom (r • x)) = r
  simp [h]

private theorem exists_smaller_retract_of_not_minimal [IsRegularLocalRing R]
    {X : TauCeti.MatrixFactorization R w}
    (hmin : ¬ IsMinimalAt (IsLocalRing.maximalIdeal R) X)
    (hX : 𝟙 X ∉ (TauCeti.MatrixFactorization.nullHomotopic (S := R) (w := w)).hom X X) :
    ∃ Y : TauCeti.MatrixFactorization R w, rankSum Y < rankSum X ∧
      (𝟙 Y ∉ (TauCeti.MatrixFactorization.nullHomotopic (S := R) (w := w)).hom Y Y) ∧
      ∃ (i : Y ⟶ X) (r : X ⟶ Y), i ≫ r = 𝟙 Y := by
  classical
  have : Module.Free R X.obj.X₀ := Module.free_of_flat_of_isLocalRing
  have : Module.Free R X.obj.X₁ := Module.free_of_flat_of_isLocalRing
  let U := FGModuleCat.of R R
  simp only [IsMinimalAt, not_and_or, not_forall] at hmin
  rcases hmin with ⟨x, hx⟩ | ⟨x, hx⟩
  · obtain ⟨ℓ, hℓ⟩ := exists_functional_eq_one _ hx
    let e : U ⟶ X.obj.X₀ := FGModuleCat.ofHom ((LinearMap.id : R →ₗ[R] R).smulRight x)
    let v : X.obj.X₁ ⟶ U := FGModuleCat.ofHom ℓ
    have hev : e ≫ X.obj.d₀ ≫ v = 𝟙 U := coord_smulRight_comp X.obj.d₀ x ℓ hℓ
    let D := TauCeti.MatrixFactorization.disk (w := w) U
    let s : D ⟶ X := ⟨{
      f₀ := e
      f₁ := e ≫ X.obj.d₀
      comm₀ := by simp [D]
      comm₁ := by simp [D, Category.assoc] }⟩
    let p : X ⟶ D := ⟨{
      f₀ := X.obj.d₀ ≫ v
      f₁ := v
      comm₀ := by simp [D]
      comm₁ := by
        change v ≫ (w • 𝟙 U) = X.obj.d₁ ≫ X.obj.d₀ ≫ v
        rw [← Category.assoc, X.obj.d₁_comp_d₀]
        simp }⟩
    have hsp : s ≫ p = 𝟙 D := by
      apply ObjectProperty.hom_ext
      ext : 1 <;> simpa [s, p, D, Category.assoc] using hev
    have hRank : 0 < rankSum D := by change 0 < Module.finrank R R + Module.finrank R R; simp
    exact exists_smaller_retract_of_contractible_summand p s hsp hRank
      (TauCeti.MatrixFactorization.id_disk_mem_nullHomotopic U) hX
  · obtain ⟨ℓ, hℓ⟩ := exists_functional_eq_one _ hx
    let e : U ⟶ X.obj.X₁ := FGModuleCat.ofHom ((LinearMap.id : R →ₗ[R] R).smulRight x)
    let v : X.obj.X₀ ⟶ U := FGModuleCat.ofHom ℓ
    have hev : e ≫ X.obj.d₁ ≫ v = 𝟙 U := coord_smulRight_comp X.obj.d₁ x ℓ hℓ
    let D := oddDisk (w := w) U
    let s : D ⟶ X := ⟨{
      f₀ := e ≫ X.obj.d₁
      f₁ := e
      comm₀ := by simp [D, oddDisk, Category.assoc]
      comm₁ := by simp [D, oddDisk] }⟩
    let p : X ⟶ D := ⟨{
      f₀ := v
      f₁ := X.obj.d₁ ≫ v
      comm₀ := by
        change v ≫ (w • 𝟙 U) = X.obj.d₀ ≫ X.obj.d₁ ≫ v
        rw [← Category.assoc, X.obj.d₀_comp_d₁]
        simp
      comm₁ := by simp [D, oddDisk] }⟩
    have hsp : s ≫ p = 𝟙 D := by
      apply ObjectProperty.hom_ext
      ext : 1
      · change (e ≫ X.obj.d₁) ≫ v = 𝟙 U
        rwa [Category.assoc]
      · change e ≫ X.obj.d₁ ≫ v = 𝟙 U
        exact hev
    have hRank : 0 < rankSum D := by change 0 < Module.finrank R R + Module.finrank R R; simp
    exact exists_smaller_retract_of_contractible_summand p s hsp hRank
      (oddDisk_id_nullHomotopic U) hX

/-- A noncontractible matrix factorization over a regular local ring has a noncontractible
minimal retract. -/
private theorem exists_minimal_retract [IsRegularLocalRing R] {X : TauCeti.MatrixFactorization R w}
    (hX : 𝟙 X ∉ (TauCeti.MatrixFactorization.nullHomotopic (S := R) (w := w)).hom X X) :
    ∃ Y : TauCeti.MatrixFactorization R w, IsMinimalAt (IsLocalRing.maximalIdeal R) Y ∧
      (𝟙 Y ∉ (TauCeti.MatrixFactorization.nullHomotopic (S := R) (w := w)).hom Y Y) ∧
      ∃ (i : Y ⟶ X) (r : X ⟶ Y), i ≫ r = 𝟙 Y := by
  classical
  by_cases hmin : IsMinimalAt (IsLocalRing.maximalIdeal R) X
  · exact ⟨X, hmin, hX, 𝟙 X, 𝟙 X, Category.id_comp _⟩
  obtain ⟨Z, hZR, hZ, i, r, hir⟩ := exists_smaller_retract_of_not_minimal hmin hX
  obtain ⟨Y, hYmin, hY, j, s, hjs⟩ := exists_minimal_retract (X := Z) hZ
  refine ⟨Y, hYmin, hY, j ≫ i, r ≫ s, ?_⟩
  calc
    (j ≫ i) ≫ r ≫ s = j ≫ (i ≫ r) ≫ s := by simp [Category.assoc]
    _ = 𝟙 Y := by simp [hir, hjs]
termination_by rankSum X

section HomRetracts

variable {X' X Y Y' : CurvedDuplex (ModuleCat.{u} R) w}

private def mapHomEven (i : X' ⟶ X) (r : Y ⟶ Y') :
    X.EvenCochain Y →ₗ[R] X'.EvenCochain Y' where
  toFun f := (i.f₀ ≫ f.1 ≫ r.f₀, i.f₁ ≫ f.2 ≫ r.f₁)
  map_add' f g := by ext : 1 <;> simp [comp_add, add_comp]
  map_smul' a f := by ext : 1 <;> simp [Linear.comp_smul, Linear.smul_comp]

private def mapHomOdd (i : X' ⟶ X) (r : Y ⟶ Y') :
    X.OddCochain Y →ₗ[R] X'.OddCochain Y' where
  toFun f := (i.f₀ ≫ f.1 ≫ r.f₁, i.f₁ ≫ f.2 ≫ r.f₀)
  map_add' f g := by ext : 1 <;> simp [comp_add, add_comp]
  map_smul' a f := by ext : 1 <;> simp [Linear.comp_smul, Linear.smul_comp]

private def mapHomDuplex (i : X' ⟶ X) (r : Y ⟶ Y') :
    X.homComplex Y ⟶ X'.homComplex Y' where
  f₀ := ModuleCat.ofHom (mapHomEven i r)
  f₁ := ModuleCat.ofHom (mapHomOdd i r)
  comm₀ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    change X'.evenDifferential Y' (mapHomEven i r f) = mapHomOdd i r (X.evenDifferential Y f)
    rw [CurvedDuplex.evenDifferential_apply X Y f, CurvedDuplex.evenDifferential_apply]
    simp only [mapHomEven, mapHomOdd, LinearMap.coe_mk,
      AddHom.coe_mk, comp_sub, sub_comp, Category.assoc, r.comm₀, r.comm₁,
      ← i.comm₀_assoc, ← i.comm₁_assoc]
  comm₁ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    change X'.oddDifferential Y' (mapHomOdd i r f) = mapHomEven i r (X.oddDifferential Y f)
    rw [CurvedDuplex.oddDifferential_apply X Y f, CurvedDuplex.oddDifferential_apply]
    simp only [mapHomEven, mapHomOdd, LinearMap.coe_mk,
      AddHom.coe_mk, comp_add, add_comp, Category.assoc, r.comm₀, r.comm₁,
      ← i.comm₀_assoc, ← i.comm₁_assoc]

private theorem mapHomDuplex_comp (i : X' ⟶ X) (r : Y ⟶ Y')
    {X'' Y'' : CurvedDuplex (ModuleCat.{u} R) w} (j : X'' ⟶ X') (s : Y' ⟶ Y'') :
    mapHomDuplex i r ≫ mapHomDuplex j s = mapHomDuplex (j ≫ i) (r ≫ s) := by
  ext : 1 <;> apply ModuleCat.hom_ext <;> apply LinearMap.ext <;> intro f
  · change mapHomEven j s (mapHomEven i r f) = mapHomEven (j ≫ i) (r ≫ s) f
    simp [mapHomEven, Category.assoc]
  · change mapHomOdd j s (mapHomOdd i r f) = mapHomOdd (j ≫ i) (r ≫ s) f
    simp [mapHomOdd, Category.assoc]

private theorem mapHomDuplex_id (X Y : CurvedDuplex (ModuleCat.{u} R) w) :
    mapHomDuplex (𝟙 X) (𝟙 Y) = 𝟙 (X.homComplex Y) := by
  ext : 1 <;> apply ModuleCat.hom_ext <;> apply LinearMap.ext <;> intro f
  · change mapHomEven (𝟙 X) (𝟙 Y) f = f
    simp [mapHomEven]
    rfl
  · change mapHomOdd (𝟙 X) (𝟙 Y) f = f
    simp [mapHomOdd]
    rfl

private theorem acyclic_of_retract {K K' : CochainComplex (ModuleCat.{u} R) (ZMod 2)}
    (r : Retract K' K) (hK : K.Acyclic) : K'.Acyclic := by
  intro i
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  have h := (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp (hK i)
  let r' := r.map (HomologicalComplex.homologyFunctor _ _ i)
  apply (IsZero.iff_id_eq_zero _).mpr
  change 𝟙 ((HomologicalComplex.homologyFunctor _ _ i).obj K') = 0
  rw [← r'.retract, h.eq_zero_of_tgt r'.i, zero_comp]

private theorem acyclic_hom_of_retracts
    (iX : X' ⟶ X) (rX : X ⟶ X') (hX : iX ≫ rX = 𝟙 X')
    (iY : Y' ⟶ Y) (rY : Y ⟶ Y') (hY : iY ≫ rY = 𝟙 Y')
    (h : ((CurvedDuplex.toPeriodicComplex (ModuleCat.{u} R) R).obj
      (X.homComplex Y)).Acyclic) :
    ((CurvedDuplex.toPeriodicComplex (ModuleCat.{u} R) R).obj (X'.homComplex Y')).Acyclic := by
  let F := CurvedDuplex.toPeriodicComplex (ModuleCat.{u} R) R
  apply acyclic_of_retract (K := F.obj (X.homComplex Y)) _ h
  exact (Retract.mk (mapHomDuplex rX iY) (mapHomDuplex iX rY) (by
    rw [mapHomDuplex_comp, hX, hY, mapHomDuplex_id])).map F

end HomRetracts

private def toModuleDuplexMap {X Y : TauCeti.MatrixFactorization R w} (f : X ⟶ Y) :
    toModuleDuplex X ⟶ toModuleDuplex Y where
  f₀ := f.hom.f₀.hom
  f₁ := f.hom.f₁.hom
  comm₀ := congrArg (fun g ↦ g.hom) f.hom.comm₀
  comm₁ := congrArg (fun g ↦ g.hom) f.hom.comm₁

private theorem nontrivial_component_of_noncontractible {X : TauCeti.MatrixFactorization R w}
    (hX : 𝟙 X ∉ (TauCeti.MatrixFactorization.nullHomotopic (S := R) (w := w)).hom X X) :
    Nontrivial X.obj.X₀ ∨ Nontrivial X.obj.X₁ := by
  by_contra! h
  have hz : 𝟙 X = 0 := by
    apply ObjectProperty.hom_ext
    ext : 1 <;> apply FGModuleCat.hom_ext <;> apply LinearMap.ext <;> intro x
    · exact h.1.elim _ _
    · exact h.2.elim _ _
  apply hX
  rw [hz]
  exact AddSubgroup.zero_mem _

/-- The internal Hom of two noncontractible matrix factorizations over a regular local
ring has nonzero cohomology. -/
private theorem not_acyclic_periodicHom_of_noncontractible [IsRegularLocalRing R]
    {X Y : TauCeti.MatrixFactorization R w}
    (hX : 𝟙 X ∉ (TauCeti.MatrixFactorization.nullHomotopic (S := R) (w := w)).hom X X)
    (hY : 𝟙 Y ∉ (TauCeti.MatrixFactorization.nullHomotopic (S := R) (w := w)).hom Y Y) :
    ¬ (periodicHom X Y).Acyclic := by
  intro hacy
  obtain ⟨A, hAmin, hA, iX, rX, hrX⟩ := exists_minimal_retract hX
  obtain ⟨B, hBmin, hB, iY, rY, hrY⟩ := exists_minimal_retract hY
  have hrX' : toModuleDuplexMap iX ≫ toModuleDuplexMap rX = 𝟙 (toModuleDuplex A) :=
    congrArg (fun f : A ⟶ A ↦ toModuleDuplexMap f) hrX
  have hrY' : toModuleDuplexMap iY ≫ toModuleDuplexMap rY = 𝟙 (toModuleDuplex B) :=
    congrArg (fun f : B ⟶ B ↦ toModuleDuplexMap f) hrY
  exact not_acyclic_periodicHom_of_minimal hAmin hBmin
    (nontrivial_component_of_noncontractible hA) (nontrivial_component_of_noncontractible hB)
    (acyclic_hom_of_retracts _ _ hrX' _ _ hrY' hacy)

/-- Two matrix factorizations that are nonzero in the homotopy category have nonzero Hom
cohomology in at least one parity. This is `lem:mf-no-orthogonality` in the paper. -/
theorem exists_nonzero_periodicHom_homology [IsRegularLocalRing R]
    {X Y : TauCeti.MatrixFactorization R w}
    (hX : ¬ IsZero ((TauCeti.MatrixFactorization.nullHomotopic (S := R)
      (w := w)).quotientFunctor.obj X))
    (hY : ¬ IsZero ((TauCeti.MatrixFactorization.nullHomotopic (S := R)
      (w := w)).quotientFunctor.obj Y)) :
    ∃ i : ZMod 2, ¬ IsZero ((periodicHom X Y).homology i) := by
  by_contra! h
  exact not_acyclic_periodicHom_of_noncontractible
    (fun hx ↦ hX ((MorphismIdeal.isZero_quotientFunctor_obj_iff _ X).mpr hx))
    (fun hy ↦ hY ((MorphismIdeal.isZero_quotientFunctor_obj_iff _ Y).mpr hy))
    (fun i ↦ (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr (h i))

end MatrixFactorization

end JainFirst
