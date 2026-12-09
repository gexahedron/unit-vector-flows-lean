module

public import JainFirst.ParityHomologyContraction
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Quotient.Basic
import all JainFirst.ParityHomologyContraction
import all TauCeti.Algebra.Homology.SquareZero
import all Mathlib.LinearAlgebra.Dual.Defs

/-!
# Evaluation duality for differential modules

Dualizing a square-zero differential and passing to homology gives the dual of
the homology retract. The proof constructs the descent and proves bijectivity.
There is no finite-dimensionality assumption: the full algebraic dual separates
homology. A geometric Hochschild pairing still requires identification of its
cochain complex with this dual complex.
-/

public noncomputable section

open LinearMap TauCeti

namespace JainFirst.PaperFaithful.CO2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k M H : Type*} [CommRing k] [AddCommGroup M] [Module k M]
  [AddCommGroup H] [Module k H]
  (d : Module.End k M) (hd : d ∘ₗ d = 0)

local instance dualMGroup : AddCommGroup (Module.Dual k M) := inferInstance
local instance dualHGroup : AddCommGroup (Module.Dual k H) := inferInstance
local instance dualMModule : Module k (Module.Dual k M) := inferInstance
local instance dualHModule : Module k (Module.Dual k H) := inferInstance

include hd in
/-- The ordinary algebraic dual differential is square zero. -/
theorem dualDifferential_sq : d.dualMap ∘ₗ d.dualMap = 0 := by
  ext f x
  change f (d (d x)) = 0
  rw [show d (d x) = 0 from LinearMap.congr_fun hd x, map_zero]

variable (c : LinearSpecialContraction d (0 : Module.End k H))

/-- A dual cocycle evaluates on the chosen cycle representative of each retract class. -/
@[expose] def dualCycleEvaluation : ker d.dualMap →ₗ[k] Module.Dual k H where
  toFun f := f.val ∘ₗ c.incl
  map_add' f g := by ext a; rfl
  map_smul' a f := by ext b; rfl

/-- A dual boundary evaluates to zero on every representative from the retract. -/
theorem dualCycleEvaluation_boundary
    (f : ker d.dualMap) (hf : f ∈ d.dualMap.boundariesInKer) :
    dualCycleEvaluation d c f = 0 := by
  obtain ⟨g, hg⟩ := hf
  change d.dualMap g = f.val at hg
  ext a
  change f.val (c.incl a) = 0
  rw [← hg]
  change g (d (c.incl a)) = 0
  simp [c.dM_incl_apply]

/-- Evaluation descends through actual dual boundaries. -/
@[expose] def dualHomologyEvaluation :
    (ker d.dualMap ⧸ d.dualMap.boundariesInKer) →ₗ[k] Module.Dual k H := by
  have hh : d.dualMap.boundariesInKer ≤ LinearMap.ker (dualCycleEvaluation d c) := by
    intro f hf
    exact dualCycleEvaluation_boundary d c f hf
  exact Submodule.liftQ (R := k) (R₂ := k) (M := ker d.dualMap)
    (M₂ := Module.Dual k H) (τ₁₂ := RingHom.id k)
      d.dualMap.boundariesInKer (dualCycleEvaluation d c) hh

/-- On a cycle class, descended evaluation is literal evaluation on the chosen cycle. -/
@[simp] theorem dualHomologyEvaluation_mk (f : ker d.dualMap) (a : H) :
    dualHomologyEvaluation d c (d.dualMap.homologyπ (dualDifferential_sq d hd) f) a =
      f.val (c.incl a) := by
  simp [dualHomologyEvaluation, dualCycleEvaluation]

private theorem dualCycle_boundary_of_evaluation_zero
    (f : ker d.dualMap) (hf : dualCycleEvaluation d c f = 0) :
    f ∈ d.dualMap.boundariesInKer := by
  refine ⟨f.val ∘ₗ c.homotopy, ?_⟩
  apply LinearMap.ext
  intro x
  change f.val (c.homotopy (d x)) = f.val x
  have h := congrArg f.val
    (LinearMap.congr_fun c.dM_comp_homotopy_add_homotopy_comp_dM x)
  have hclosed (y : M) : f.val (d y) = 0 := by
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp f.property) y
  have hz (a : H) : f.val (c.incl a) = 0 := LinearMap.congr_fun hf a
  simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply, map_add, map_sub, hclosed, hz, zero_add, sub_zero] using h

include hd in
/-- Dual homology evaluation is injective, including for infinite-dimensional complexes. -/
theorem dualHomologyEvaluation_injective :
    Function.Injective (dualHomologyEvaluation d c) := by
  apply (LinearMap.ker_eq_bot).mp
  apply (LinearMap.ker_eq_bot').mpr
  intro a ha
  obtain ⟨f, rfl⟩ := d.dualMap.homologyπ_surjective (dualDifferential_sq d hd) a
  apply (d.dualMap.homologyπ_eq_zero_iff _ f).mpr
  apply dualCycle_boundary_of_evaluation_zero d c f
  exact ha

include hd in
/-- Every functional on the retract extends to a closed functional on the complex. -/
theorem dualHomologyEvaluation_surjective :
    Function.Surjective (dualHomologyEvaluation d c) := by
  intro a
  let f : ker d.dualMap := ⟨a ∘ₗ c.proj, by
    ext x
    change a (c.proj (d x)) = 0
    simp [c.proj_dM_apply]⟩
  refine ⟨d.dualMap.homologyπ (dualDifferential_sq d hd) f, ?_⟩
  ext b
  change a (c.proj (c.incl b)) = a b
  rw [c.proj_incl_apply]

/-- Homology of the dual complex is canonically the dual of the specified homology retract. -/
def dualHomologyEquiv :
    d.dualMap.homology (dualDifferential_sq d hd) ≃ₗ[k] Module.Dual k H :=
  LinearEquiv.ofBijective (dualHomologyEvaluation d c)
    ⟨dualHomologyEvaluation_injective d hd c, dualHomologyEvaluation_surjective d hd c⟩

section Adjointness

variable {Q : Type*} [AddCommGroup Q] [Module k Q]
  (pair : Q ≃ₗ[k] Module.Dual k Q)
  (oc : H →ₗ[k] Q)
  (co : Q →ₗ[k] d.dualMap.homology (dualDifferential_sq d hd))

/-- Adjointness on representatives descends to homology with no additional pairing premise. -/
theorem adjointness_of_cycle_formula
    (representative : Q → ker d.dualMap)
    (hco : ∀ q, co q = d.dualMap.homologyπ (dualDifferential_sq d hd) (representative q))
    (hformula : ∀ q a, (representative q).val (c.incl a) = pair q (oc a))
    (q : Q) (a : H) :
    pair q (oc a) = dualHomologyEquiv d hd c (co q) a := by
  rw [hco]
  exact (hformula q a).symm

end Adjointness

end JainFirst.PaperFaithful.CO2
