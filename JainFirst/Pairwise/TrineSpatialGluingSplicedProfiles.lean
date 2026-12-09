module

public import JainFirst.Pairwise.TrineSpatialGluingSplicedProjection
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Analysis.Normed.MulAction
import all Mathlib.Topology.ContinuousMap.Bounded.Normed
import all Mathlib.Analysis.Normed.Group.Continuity

/-!
# Uniform first jets of the full spliced projections

The fixed partition and retraction act continuously on bounded profiles.
Consequently compact central first jets and translated exterior first
jets determine a continuous full-line first jet, in the original norm.
-/

public noncomputable section

open Function Set Filter Metric
open scoped BoundedContinuousFunction ContDiff Topology

namespace JainFirst.Pairwise.TrineAmbient.GluingSplicedProjection

open TauCeti.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000

@[expose] def cutoffValue : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup pregluingCutoff
    (contDiff_pregluingCutoff (n := (⊤ : ℕ∞))).continuous 1 (fun s ↦ by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (pregluingCutoff_nonneg s)]
        using pregluingCutoff_le_one s)

@[expose] def cutoffDeriv : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (deriv pregluingCutoff)
    ((contDiff_pregluingCutoff (n := (⊤ : ℕ∞))).continuous_deriv (by simp))
    exists_abs_deriv_pregluingCutoff_le.choose
    (fun s ↦ by simpa only [Real.norm_eq_abs] using
      exists_abs_deriv_pregluingCutoff_le.choose_spec s)

@[expose] def leftProfile : ℝ →ᵇ ℝ :=
  cutoffValue.compContinuous ⟨fun s ↦ 2*s+3,by fun_prop⟩

@[expose] def rightProfile : ℝ →ᵇ ℝ :=
  cutoffValue.compContinuous ⟨fun s ↦ -2*s+3,by fun_prop⟩

@[expose] def middleProfile : ℝ →ᵇ ℝ := 1-leftProfile-rightProfile

@[expose] def leftDeriv : ℝ →ᵇ ℝ :=
  (2 : ℝ) • cutoffDeriv.compContinuous ⟨fun s ↦ 2*s+3,by fun_prop⟩

@[expose] def rightDeriv : ℝ →ᵇ ℝ :=
  (-2 : ℝ) • cutoffDeriv.compContinuous ⟨fun s ↦ -2*s+3,by fun_prop⟩

@[expose] def middleDeriv : ℝ →ᵇ ℝ := -leftDeriv-rightDeriv

theorem hasDerivAt_leftProfile (s : ℝ) : HasDerivAt leftProfile (leftDeriv s) s := by
  change HasDerivAt (fun r : ℝ ↦ pregluingCutoff (2*r+3))
    (2 * deriv pregluingCutoff (2*s+3)) s
  have h := ((contDiff_pregluingCutoff (n := (⊤ : ℕ∞))).differentiable (by simp)
    (2*s+3)).hasDerivAt.comp s (((hasDerivAt_id s).const_mul 2).add_const 3)
  simpa only [id_eq,mul_one,one_mul,mul_comm,Function.comp_def] using h

theorem hasDerivAt_rightProfile (s : ℝ) : HasDerivAt rightProfile (rightDeriv s) s := by
  change HasDerivAt (fun r : ℝ ↦ pregluingCutoff (-2*r+3))
    (-2 * deriv pregluingCutoff (-2*s+3)) s
  have h := ((contDiff_pregluingCutoff (n := (⊤ : ℕ∞))).differentiable (by simp)
    (-2*s+3)).hasDerivAt.comp s (((hasDerivAt_id s).const_mul (-2)).add_const 3)
  simpa only [id_eq,mul_one,one_mul,mul_comm,Function.comp_def] using h

theorem hasDerivAt_middleProfile (s : ℝ) : HasDerivAt middleProfile (middleDeriv s) s := by
  change HasDerivAt (fun r : ℝ ↦ 1-leftProfile r-rightProfile r)
    (-leftDeriv s-rightDeriv s) s
  simpa only [Pi.sub_def,zero_sub] using
    ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_leftProfile s)).sub
      (hasDerivAt_rightProfile s)

/-- The derivative of the fixed retraction is bounded because it has
compact support. -/
@[expose] def retractDeriv : ℝ →ᵇ ℝ :=
  ⟨⟨deriv retract,contDiff_retract.continuous_deriv (by simp)⟩,
    isBounded_range_iff.mp
      (hasCompactSupport_retract.deriv.isCompact_range
        (contDiff_retract.continuous_deriv (by simp))).isBounded⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Endo" => V →L[ℝ] V

local instance : ContinuousAdd (ℝ →ᵇ Endo) :=
  (@SeminormedAddCommGroup.toIsTopologicalAddGroup (ℝ →ᵇ Endo)
    BoundedContinuousFunction.instSeminormedAddCommGroup).toContinuousAdd

/-- The full projection assembled from its exterior and compact central
profiles. The formula is independent of the neck parameter. -/
@[expose] def splice (l r : ℝ →ᵇ Endo) (c : C(Window,Endo)) : ℝ →ᵇ Endo :=
  leftProfile • l + middleProfile • extend c + rightProfile • r

/-- The full longitudinal derivative, including derivatives of all
partition functions and of the central retraction. -/
@[expose] def spliceDeriv (l dl r dr : ℝ →ᵇ Endo)
    (c dc : C(Window,Endo)) : ℝ →ᵇ Endo :=
  (leftProfile • dl + leftDeriv • l) +
    (middleProfile • (retractDeriv • extend dc) + middleDeriv • extend c) +
    (rightProfile • dr + rightDeriv • r)

theorem continuous_splice {α : Type*} [TopologicalSpace α]
    (l r : α → ℝ →ᵇ Endo) (c : α → C(Window,Endo))
    (hl : Continuous l) (hr : Continuous r) (hc : Continuous c) :
    Continuous (fun a ↦ splice (l a) (r a) (c a)) := by
  have h₀ : Continuous (fun a ↦ leftProfile • l a) := (continuous_const (y := leftProfile)).smul hl
  have h₁ : Continuous (fun a ↦ middleProfile • extend (c a)) :=
    (continuous_const (y := middleProfile)).smul ((continuous_extend (V := V)).comp hc)
  have h₂ : Continuous (fun a ↦ rightProfile • r a) := (continuous_const (y := rightProfile)).smul hr
  exact (h₀.add h₁).add h₂

theorem continuous_spliceDeriv {α : Type*} [TopologicalSpace α]
    (l dl r dr : α → ℝ →ᵇ Endo) (c dc : α → C(Window,Endo))
    (hl : Continuous l) (hdl : Continuous dl) (hr : Continuous r) (hdr : Continuous dr)
    (hc : Continuous c) (hdc : Continuous dc) :
    Continuous (fun a ↦ spliceDeriv (l a) (dl a) (r a) (dr a) (c a) (dc a)) := by
  have h₀ : Continuous (fun a ↦ leftProfile • dl a + leftDeriv • l a) :=
    ((continuous_const (y := leftProfile)).smul hdl).add
      ((continuous_const (y := leftDeriv)).smul hl)
  have h₁ : Continuous (fun a ↦ middleProfile • (retractDeriv • extend (dc a)) +
      middleDeriv • extend (c a)) :=
    ((continuous_const (y := middleProfile)).smul
      ((continuous_const (y := retractDeriv)).smul ((continuous_extend (V := V)).comp hdc))).add
      ((continuous_const (y := middleDeriv)).smul ((continuous_extend (V := V)).comp hc))
  have h₂ : Continuous (fun a ↦ rightProfile • dr a + rightDeriv • r a) :=
    ((continuous_const (y := rightProfile)).smul hdr).add
      ((continuous_const (y := rightDeriv)).smul hr)
  exact (h₀.add h₁).add h₂

theorem contDiff_splice (l r : ℝ →ᵇ Endo) (c : C(Window,Endo))
    (hl : ContDiff ℝ ∞ l) (hr : ContDiff ℝ ∞ r)
    (hc : ContDiff ℝ ∞ (extend c)) : ContDiff ℝ ∞ (splice l r c) :=
  ((contDiff_leftWeight.smul hl).add (contDiff_middleWeight.smul hc)).add
    (contDiff_rightWeight.smul hr)

theorem hasDerivAt_splice (l dl r dr : ℝ →ᵇ Endo) (c dc : C(Window,Endo))
    (hl : ∀ s, HasDerivAt l (dl s) s) (hr : ∀ s, HasDerivAt r (dr s) s)
    (hc : ∀ s, HasDerivAt (extend c) (retractDeriv s • extend dc s) s) (s : ℝ) :
    HasDerivAt (splice l r c) (spliceDeriv l dl r dr c dc s) s := by
  exact (((hasDerivAt_leftProfile s).smul (hl s)).add
    ((hasDerivAt_middleProfile s).smul (hc s))).add
      ((hasDerivAt_rightProfile s).smul (hr s))

/-- Exact plane membership is preserved across both overlaps and through
the entire central neck. -/
theorem splice_projection (l r : ℝ →ᵇ Endo) (c : C(Window,Endo))
    (P : ℝ → Submodule ℝ V)
    (hl : ∀ s, s ≤ -1 → (∀ v, l s v ∈ P s) ∧ (∀ v ∈ P s, l s v = v))
    (hr : ∀ s, 1 ≤ s → (∀ v, r s v ∈ P s) ∧ (∀ v ∈ P s, r s v = v))
    (hc : ∀ s : Window, |(s : ℝ)| ≤ 2 →
      (∀ v, c s v ∈ P s) ∧ (∀ v ∈ P s, c s v = v)) (s : ℝ) :
    (∀ v, splice l r c s v = v ↔ v ∈ P s) ∧
      splice l r c s * splice l r c s = splice l r c s := by
  let w : Fin 3 → ℝ := ![leftWeight s,middleWeight s,rightWeight s]
  let p : Fin 3 → Endo := ![l s,extend c s,r s]
  have hw : ∑ i, w i = 1 := by
    simp only [w,Fin.sum_univ_succ,Matrix.cons_val_zero,
      Matrix.cons_val_succ,Fin.sum_univ_zero,add_zero]
    unfold middleWeight
    ring
  have hLocal (i : Fin 3) (hi : w i ≠ 0) :
      (∀ v, p i v ∈ P s) ∧ (∀ v ∈ P s, p i v = v) := by
    fin_cases i
    · apply hl s
      by_contra h
      exact hi (leftWeight_eq_zero (le_of_not_ge h))
    · have hsmall : |s| ≤ 2 := by
        by_contra h
        exact hi (middleWeight_eq_zero (le_of_not_ge h))
      have he : retract s = s := retract_eq hsmall
      have hh := hc ⟨retract s,retract_mem s⟩ (by simpa only [he] using hsmall)
      change (∀ v, (extend c) s v ∈ P s) ∧ (∀ v ∈ P s, (extend c) s v = v)
      change (∀ v, c ⟨retract s,retract_mem s⟩ v ∈ P s) ∧
        (∀ v ∈ P s, c ⟨retract s,retract_mem s⟩ v = v)
      simpa only [he] using hh
    · apply hr s
      by_contra h
      exact hi (rightWeight_eq_zero (le_of_not_ge h))
  have h := weighted_projection (P s) w p hw (fun i hi ↦ (hLocal i hi).2)
    (fun i hi ↦ (hLocal i hi).1)
  have he : (∑ i, w i • p i) = splice l r c s := by
    simp only [w,p,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Fin.sum_univ_zero,add_zero]
    change _ = (leftWeight s • l s + middleWeight s • extend c s) + rightWeight s • r s
    exact (add_assoc _ _ _).symm
  exact he ▸ h

end JainFirst.Pairwise.TrineAmbient.GluingSplicedProjection
