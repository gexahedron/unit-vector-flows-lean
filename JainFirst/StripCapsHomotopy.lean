module

public import JainFirst.StripRelativeClass
import all JainFirst.StripRelativeClass
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Labelled homotopies for strip caps

Endpoint-preserving changes of either square coordinate preserve the labelled square class.
In particular the endpoint flattening used for smooth cap boundary curves does not change
the compactified class.
-/

public noncomputable section

open Set TauCeti
open scoped Topology

namespace JainFirst

variable {M : Type} [TopologicalSpace M] {L : Fin 2 → Set M} {xm xp : M}

/-- The smooth transition as a continuous self-map of the unit interval. -/
def stripCapInterval : C(unitInterval, unitInterval) :=
  ⟨fun t ↦ ⟨Real.smoothTransition t,
      Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    (Real.smoothTransition.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- Endpoint flattening fixes the left endpoint of the interval. -/
@[simp] theorem stripCapInterval_zero : stripCapInterval 0 = 0 := by
  ext
  exact Real.smoothTransition.zero

/-- Endpoint flattening fixes the right endpoint of the interval. -/
@[simp] theorem stripCapInterval_one : stripCapInterval 1 = 1 := by
  ext
  exact Real.smoothTransition.one

namespace LabelledSquare

/-- Reparametrizing both coordinates by endpoint-preserving maps preserves all four labelled
boundary conditions. -/
def reparam (w : LabelledSquare L xm xp)
    (r q : C(unitInterval, unitInterval)) (hr₀ : r 0 = 0) (hr₁ : r 1 = 1)
    (hq₀ : q 0 = 0) (hq₁ : q 1 = 1) : LabelledSquare L xm xp where
  toContinuousMap := w.toContinuousMap.comp (r.prodMap q)
  mem_bottom s := by simpa only
    [ContinuousMap.comp_apply, ContinuousMap.prodMap_apply, Prod.map_apply, hq₀]
    using w.mem_bottom (r s)
  mem_top s := by simpa only
    [ContinuousMap.comp_apply, ContinuousMap.prodMap_apply, Prod.map_apply, hq₁]
    using w.mem_top (r s)
  apply_left t := by simpa only
    [ContinuousMap.comp_apply, ContinuousMap.prodMap_apply, Prod.map_apply, hr₀]
    using w.apply_left (q t)
  apply_right t := by simpa only
    [ContinuousMap.comp_apply, ContinuousMap.prodMap_apply, Prod.map_apply, hr₁]
    using w.apply_right (q t)

/-- The explicit labelled homotopy for endpoint-preserving changes of both square coordinates.
It interpolates the two interval maps by convex combinations. -/
theorem labelledHomotopic_reparam (w : LabelledSquare L xm xp)
    (r q : C(unitInterval, unitInterval)) (hr₀ : r 0 = 0) (hr₁ : r 1 = 1)
    (hq₀ : q 0 = 0) (hq₁ : q 1 = 1) :
    w.LabelledHomotopic (w.reparam r q hr₀ hr₁ hq₀ hq₁) := by
  let H : w.toContinuousMap.Homotopy
      (w.reparam r q hr₀ hr₁ hq₀ hq₁).toContinuousMap :=
    { toFun p := w.toContinuousMap
        (Icc.convexComb p.2.1 (r p.2.1) p.1, Icc.convexComb p.2.2 (q p.2.2) p.1)
      continuous_toFun := by
        apply w.toContinuousMap.continuous.comp
        exact (Icc.continuous_convexComb_prod.comp
          (continuous_snd.fst.prodMk
            ((r.continuous.comp continuous_snd.fst).prodMk continuous_fst))).prodMk
          (Icc.continuous_convexComb_prod.comp
            (continuous_snd.snd.prodMk
              ((q.continuous.comp continuous_snd.snd).prodMk continuous_fst)))
      map_zero_left := by intro p; simp
      map_one_left := by intro p; simp [reparam]; rfl }
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · intro τ s
    change w.toContinuousMap
      (Icc.convexComb s (r s) τ, Icc.convexComb 0 (q 0) τ) ∈ L 0
    simpa only [hq₀, Icc.convexComb_eq] using w.mem_bottom (Icc.convexComb s (r s) τ)
  · intro τ s
    change w.toContinuousMap
      (Icc.convexComb s (r s) τ, Icc.convexComb 1 (q 1) τ) ∈ L 1
    simpa only [hq₁, Icc.convexComb_eq] using w.mem_top (Icc.convexComb s (r s) τ)
  · intro τ t
    change w.toContinuousMap
      (Icc.convexComb 0 (r 0) τ, Icc.convexComb t (q t) τ) = xm
    simpa only [hr₀, Icc.convexComb_eq] using w.apply_left (Icc.convexComb t (q t) τ)
  · intro τ t
    change w.toContinuousMap
      (Icc.convexComb 1 (r 1) τ, Icc.convexComb t (q t) τ) = xp
    simpa only [hr₁, Icc.convexComb_eq] using w.apply_right (Icc.convexComb t (q t) τ)

/-- Flattening the transverse coordinate preserves the labelled square class. -/
theorem polygonClass_reparam_stripCapInterval (w : LabelledSquare L xm xp) :
    (w.reparam (ContinuousMap.id _) stripCapInterval rfl rfl
      stripCapInterval_zero stripCapInterval_one).polygonClass = w.polygonClass :=
  (w.labelledHomotopic_reparam (ContinuousMap.id _) stripCapInterval rfl rfl
    stripCapInterval_zero stripCapInterval_one).polygonClass_eq.symm

end LabelledSquare

end JainFirst
