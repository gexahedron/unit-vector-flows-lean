module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactMeasuredLoop
public import JainFirst.Pairwise.NativeSelectedStageChainFredholmGauge
public import JainFirst.Pairwise.TrineSpatialMaslovRoundPrincipal
public import JainFirst.Native.StripAnalysis.StripCanonicalCompatibleFrame

/-! A common axial unitary aligns the two ordered end planes without changing the boundary phase. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge

open Floer Floer.V4 Floer.V4.StripProductTransport NativeInterface.V2 Analysis Native.StripAnalysis
open JainFirst.Pairwise JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => (D → R²)
local notation "Target" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "ωD" => sphereProductForm D
local notation "hωD" => sphereProductForm_isSymplectic D
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "face" d:max => (ite (d = true) chordFinish chordStart)
local notation "Endo" => (Fibre →L[ℝ] Fibre)


local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "Gauges" => Bool → ℝ → Fibre ≃L[ℝ] Fibre
local notation "Ends" => Bool → Bool → Submodule ℝ Fibre
local notation "Planes" => Bool → ℝ → Submodule ℝ Fibre
local notation "edge" b:max => (ite (b = true) (1 : ℝ) 0)

variable {u v : C(ChordInterval × ChordInterval,D → UnitSphere)}
  (T : StripProductTransport u) (S : StripProductTransport v)

open Native.Slice.Block (stripConstantPrincipal)
open Pairwise.NativeCylindricalSelectedComparison
open scoped unitInterval
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "Model" n:max => EuclideanSpace ℂ (Fin (n+1))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct


open Pairwise.TrineAmbient Pairwise.NativeSelectedStageChainFredholm
open Matrix Matrix.UnitaryGroup
variable {n : ℕ}


theorem axial_plane (A : Bool → ChordInterval → H n ≃L[ℂ] H n)
    (C : C(ChordInterval,U n)) (b : Bool) (t : ChordInterval) :
    trineMaslovFramePlane (axialBoundaryFrames A C b t) =
      (trineMaslovFramePlane (A b t)).map (stripUnitaryRealEquiv (C t)).toLinearMap :=
  axialBoundaryFrames_plane A C b t

theorem unitary_area (Ω : SymplecticForm (H n)) (hΩ : ∀ x y, (inner ℂ x y).im = Ω x y)
    (W : U n) (x y : H n) : Ω (stripUnitaryRealEquiv W x) (stripUnitaryRealEquiv W y) = Ω x y := by
  rw [← hΩ,← hΩ]
  exact congrArg Complex.im ((toLinearIsometryEquiv W).inner_map_map x y)

theorem axial_isotropic (Ω : SymplecticForm (H n)) (hΩ : ∀ x y, (inner ℂ x y).im = Ω x y)
    (A : Bool → ChordInterval → H n ≃L[ℂ] H n) (C : C(ChordInterval,U n))
    (hA : ∀ b t, Ω.IsLagrangian (trineMaslovFramePlane (A b t))) (b : Bool) (t : ChordInterval) :
    ∀ x ∈ trineMaslovFramePlane (axialBoundaryFrames A C b t),
      ∀ y ∈ trineMaslovFramePlane (axialBoundaryFrames A C b t), Ω x y = 0 := by
  rw [axial_plane]
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact (unitary_area Ω hΩ (C t) x y).trans (SymplecticForm.isIsotropic_iff.mp (hA b t).isIsotropic x hx y hy)

def fromCoordinates (Z : Square → Fibre ≃L[ℝ] Fibre)
    (e : Fibre ≃L[ℝ] H n) (C : C(ChordInterval,U n)) (q : Square) : H n ≃L[ℝ] Fibre :=
  ((stripUnitaryRealEquiv (C q.1)).symm.trans e.symm).trans (Z q)

theorem fromCoordinates_continuous (Z : Square → Fibre ≃L[ℝ] Fibre)
    (hZ : Continuous (fun q ↦ (Z q).toContinuousLinearMap))
    (e : Fibre ≃L[ℝ] H n) (C : C(ChordInterval,U n)) :
    Continuous (fun q ↦ (fromCoordinates Z e C q).toContinuousLinearMap) := by
  have hc := continuous_trineMaslov_equiv_symm (fun t ↦ stripUnitaryRealEquiv (C t))
    (continuous_stripUnitaryRealEquiv C)
  exact hZ.clm_comp ((continuous_const (y := e.symm.toContinuousLinearMap)).clm_comp
    (hc.comp continuous_fst))

theorem fromCoordinates_area (Z : Square → Fibre ≃L[ℝ] Fibre)
    (hZ : ∀ q x y, modelSymplecticForm u (Z q x) (Z q y) = modelSymplecticForm u x y)
    (e : Fibre ≃L[ℝ] H n) (he : Hermitian u e) (C : C(ChordInterval,U n))
    (Ω : SymplecticForm (H n)) (hΩ : ∀ x y, (inner ℂ x y).im = Ω x y)
    (q : Square) (x y : H n) :
    modelSymplecticForm u (fromCoordinates Z e C q x) (fromCoordinates Z e C q y) = Ω x y := by
  let W := stripUnitaryRealEquiv (C q.1)
  change modelSymplecticForm u (Z q (e.symm (W.symm x))) (Z q (e.symm (W.symm y))) = _
  rw [hZ,← he.2,e.apply_symm_apply,e.apply_symm_apply,hΩ]
  exact (unitary_area Ω hΩ (C q.1) (W.symm x) (W.symm y)).symm.trans
    (congrArg₂ (fun a b ↦ Ω a b) (W.apply_symm_apply x) (W.apply_symm_apply y))


end JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
