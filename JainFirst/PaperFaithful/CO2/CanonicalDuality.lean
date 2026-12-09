module

public import JainFirst.PaperFaithful.CO2.AlgebraicDuality
public import Mathlib.LinearAlgebra.Dual.Lemmas
import all JainFirst.PaperFaithful.CO2.AlgebraicDuality
import all Mathlib.LinearAlgebra.Dual.Lemmas
import all TauCeti.Algebra.Homology.SquareZero

/-!
# Canonical evaluation duality on homology over a field

A closed functional evaluates on cycle classes, independently of representatives.
Dual boundaries vanish, and all functionals on homology extend to closed functionals.
Mathlib's annihilator theorem proves injectivity. No grading, contraction or finite
dimensionality is assumed.
-/

public noncomputable section

open LinearMap TauCeti

namespace JainFirst.PaperFaithful.CO2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
  (d : Module.End k M) (hd : d ∘ₗ d = 0)

local instance canonicalDualGroup : AddCommGroup (Module.Dual k M) := inferInstance
local instance canonicalDualModule : Module k (Module.Dual k M) := inferInstance

/-- A closed functional descends to a functional on actual cycle classes. -/
def cycleClassEvaluation : ker d.dualMap →ₗ[k] Module.Dual k (d.homology hd) where
  toFun f := d.boundariesInKer.liftQ (f.val ∘ₗ (ker d).subtype) (by
    intro z hz
    obtain ⟨a, ha⟩ := hz
    change d a = z.val at ha
    change f.val z.val = 0
    rw [← ha]
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp f.property) a)
  map_add' f g := by
    ext a
    rfl
  map_smul' r f := by
    ext a
    rfl

/-- On a cycle class this descent is literal evaluation. -/
@[simp] theorem cycleClassEvaluation_mk (f : ker d.dualMap) (z : ker d) :
    cycleClassEvaluation d hd f (d.homologyπ hd z) = f.val z := by
  simp [cycleClassEvaluation]

/-- Dual boundaries vanish on every cycle class. -/
theorem cycleClassEvaluation_boundary (f : ker d.dualMap)
    (hf : f ∈ d.dualMap.boundariesInKer) : cycleClassEvaluation d hd f = 0 := by
  obtain ⟨g, hg⟩ := hf
  change d.dualMap g = f.val at hg
  ext z
  change cycleClassEvaluation d hd f (d.homologyπ hd z) = 0
  rw [cycleClassEvaluation_mk]
  change f.val z = 0
  rw [← hg]
  change g (d z) = 0
  rw [LinearMap.mem_ker.mp z.property, map_zero]

/-- The canonical evaluation map from dual homology to the dual of homology. -/
def canonicalDualHomologyEvaluation :
    d.dualMap.homology (dualDifferential_sq d hd) →ₗ[k] Module.Dual k (d.homology hd) :=
  d.dualMap.boundariesInKer.liftQ (cycleClassEvaluation d hd)
    (fun f hf ↦ cycleClassEvaluation_boundary d hd f hf)

/-- Canonical homology evaluation uses precisely the two chosen cycle representatives. -/
@[simp] theorem canonicalDualHomologyEvaluation_mk (f : ker d.dualMap) (z : ker d) :
    canonicalDualHomologyEvaluation d hd
      (d.dualMap.homologyπ (dualDifferential_sq d hd) f) (d.homologyπ hd z) = f.val z := by
  simp [canonicalDualHomologyEvaluation, cycleClassEvaluation]

/-- A dual cocycle which vanishes on all cycles is a dual boundary. -/
theorem dualCycle_boundary_of_vanishing (f : ker d.dualMap)
    (hf : ∀ z : ker d, f.val z = 0) : f ∈ d.dualMap.boundariesInKer := by
  have h : f.val ∈ LinearMap.range d.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro z hz
    exact hf ⟨z, hz⟩
  obtain ⟨g, hg⟩ := h
  exact ⟨g, hg⟩

/-- Canonical evaluation is injective for arbitrary vector-space dimension. -/
theorem canonicalDualHomologyEvaluation_injective :
    Function.Injective (canonicalDualHomologyEvaluation d hd) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro a ha
  obtain ⟨f, rfl⟩ := d.dualMap.homologyπ_surjective (dualDifferential_sq d hd) a
  apply (d.dualMap.homologyπ_eq_zero_iff _ f).mpr
  apply dualCycle_boundary_of_vanishing d f
  intro z
  have h := LinearMap.congr_fun ha (d.homologyπ hd z)
  simpa only [canonicalDualHomologyEvaluation_mk, LinearMap.zero_apply] using h

/-- Extending a functional from the cycle subspace proves surjectivity. -/
theorem canonicalDualHomologyEvaluation_surjective :
    Function.Surjective (canonicalDualHomologyEvaluation d hd) := by
  intro a
  let f := Subspace.dualLift (ker d) (a ∘ₗ d.homologyπ hd)
  have hf : d.dualMap f = 0 := by
    ext x
    have hx : d x ∈ ker d := LinearMap.mem_ker.mpr (LinearMap.congr_fun hd x)
    change f (d x) = 0
    rw [Subspace.dualLift_of_mem hx]
    change a (d.homologyπ hd ⟨d x, hx⟩) = 0
    rw [(d.homologyπ_eq_zero_iff hd _).mpr ⟨x, rfl⟩, map_zero]
  let fc : ker d.dualMap := ⟨f, LinearMap.mem_ker.mpr hf⟩
  refine ⟨d.dualMap.homologyπ (dualDifferential_sq d hd) fc, ?_⟩
  ext z
  change canonicalDualHomologyEvaluation d hd
    (d.dualMap.homologyπ (dualDifferential_sq d hd) fc) (d.homologyπ hd z) =
      a (d.homologyπ hd z)
  rw [canonicalDualHomologyEvaluation_mk]
  exact Subspace.dualLift_of_subtype z

/-- Homology commutes with the full algebraic dual over a field, canonically. -/
def canonicalDualHomologyEquiv :
    d.dualMap.homology (dualDifferential_sq d hd) ≃ₗ[k] Module.Dual k (d.homology hd) :=
  LinearEquiv.ofBijective (canonicalDualHomologyEvaluation d hd)
    ⟨canonicalDualHomologyEvaluation_injective d hd,
      canonicalDualHomologyEvaluation_surjective d hd⟩

end JainFirst.PaperFaithful.CO2
