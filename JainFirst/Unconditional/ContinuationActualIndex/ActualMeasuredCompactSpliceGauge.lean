module
public import JainFirst.Unconditional.ContinuationActualIndex.SplicedShearDomain
public import JainFirst.Unconditional.ContinuationActualIndex.MeasuredRealCoordinateGauge

/-! The real homotopy of the actual held compact splice in the two
original measured fibre coordinates. It introduces no new atlas or
deformation of the source. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped unitInterval ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 GraphTrace
open JainFirst.Unconditional.ContinuationActualIndex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 850000

variable {D V : Type} [Fintype D] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "H" => V
local notation "endFace" b:max => ite (b = true) chordFinish chordStart
local notation "Square" => ChordInterval × ChordInterval

/-- The same actual scalar splice, scaled by the homotopy parameter, in
the given measured model of the original real state. -/
def actualMeasuredCompactSpliceGauge (e : Fibre ≃L[ℝ] H)
    (k : C(Square,ℝ)) (b : Bool) (x : Square) : H ≃L[ℝ] H :=
  measuredRealGauge e (continuationIndexFibreShearEquiv ((x.1 : ℝ)*k (x.2,endFace b)))

theorem actualMeasuredCompactSpliceGauge_apply (e : Fibre ≃L[ℝ] H)
    (k : C(Square,ℝ)) (b : Bool) (x : Square) (y : H) :
    actualMeasuredCompactSpliceGauge e k b x y =
      e (continuationIndexFibreShear ((x.1 : ℝ)*k (x.2,endFace b)) (e.symm y)) := rfl

theorem actualMeasuredCompactSpliceGauge_continuous (e : Fibre ≃L[ℝ] H)
    (k : C(Square,ℝ)) (b : Bool) :
    Continuous (fun x ↦ (actualMeasuredCompactSpliceGauge e k b x : H →L[ℝ] H)) := by
  have h : Continuous fun x : Square ↦ (x.1 : ℝ)*k (x.2,endFace b) :=
    (continuous_subtype_val.comp continuous_fst).mul
      (k.continuous.comp (continuous_snd.prodMk continuous_const))
  let S (x : Square) : Fibre ≃L[ℝ] Fibre :=
    continuationIndexFibreShearEquiv ((x.1 : ℝ)*k (x.2,endFace b))
  have hS : Continuous fun x ↦ (S x).toContinuousLinearMap := by
    simp only [S, continuationIndexFibreShearEquiv_toContinuousLinearMap]
    exact (contDiff_continuationIndexFibreShear (D := D)).continuous.comp h
  exact continuous_measuredRealGauge e S hS

theorem actualMeasuredCompactSpliceGauge_zero (e : Fibre ≃L[ℝ] H)
    (k : C(Square,ℝ)) (b : Bool) (t : ChordInterval) :
    actualMeasuredCompactSpliceGauge e k b (0,t) = ContinuousLinearEquiv.refl ℝ H := by
  have h₀ : continuationIndexFibreShearEquiv (D := D) 0 = ContinuousLinearEquiv.refl ℝ Fibre := by
    apply ContinuousLinearEquiv.ext
    funext x
    change continuationIndexFibreShear 0 x = x
    apply Prod.ext
    · apply Prod.ext
      · change x.1.1 + (0 : ℝ) • continuationIndexPlanarNilpotent x.1.1 = x.1.1
        rw [zero_smul,add_zero]
      · rfl
    · rfl
  change measuredRealGauge e (continuationIndexFibreShearEquiv ((0 : ℝ)*k (t,endFace b))) = _
  rw [zero_mul,h₀]
  exact measuredRealGauge_refl e

/-- A single actual relative end frame which commutes with every real
planar scalar carries the full homotopy at that end on both labels. -/
theorem actualMeasuredCompactSpliceGauge_common_end
    (e f : Fibre ≃L[ℝ] H) (k : C(Square,ℝ)) (U : H ≃L[ℝ] H)
    (C : Fibre ≃L[ℝ] Fibre) (hU : ∀ w, U (e w) = f (C w))
    (hC : ∀ a w, C (continuationIndexFibreShear a w) = continuationIndexFibreShear a (C w))
    (b : Bool) (z : Square) (x : H) :
    U (actualMeasuredCompactSpliceGauge e k b z x) =
      actualMeasuredCompactSpliceGauge f k b z (U x) := by
  exact measuredRealGauge_common_comparison e f U C
    (continuationIndexFibreShearEquiv ((z.1 : ℝ)*k (z.2,endFace b))) hU
    (hC ((z.1 : ℝ)*k (z.2,endFace b))) x

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualMeasuredCompactSpliceGauge_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actualMeasuredCompactSpliceGauge_continuous

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualMeasuredCompactSpliceGauge_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actualMeasuredCompactSpliceGauge_zero

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualMeasuredCompactSpliceGauge_common_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms actualMeasuredCompactSpliceGauge_common_end

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

