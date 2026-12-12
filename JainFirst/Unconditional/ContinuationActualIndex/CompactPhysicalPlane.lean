module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactPhysicalFrame
public import JainFirst.Native.StripAnalysis.StripComplexModelChange

/-! Evaluate the transported boundary frame on the actual tangent plane of the retained brane. -/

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


open Bundle Pairwise.TrineAmbient
open scoped TauCeti.ComplexManifold
local notation "FC" => (D → ℂ)
local notation "Core" => sphereProductComplexTangentCore D
variable {n : ℕ}


def Geometric (P : Planes) (b : Bool) (B : BraneData Iₛ Target)
    (hu : ∀ t, u (t,face b) ∈ B.support) : Prop :=
  ∀ s, (P b s).map (T.tangentFromModel (stripParameter s,face b)).toLinearMap =
    B.tangent (hu (stripParameter s)).choose

theorem physical_plane (a : H n ≃L[ℂ] FC)
    {X : Square → H n ≃L[ℝ] Fibre} {P : Planes} {E : Bool → ChordInterval → H n ≃L[ℂ] H n}
    (hX : Reads u X P E) (b : Bool) (B : BraneData Iₛ Target)
    (hB : B.Valid (hωD).isNondegenerate)
    (hu : ∀ t, u (t,face b) ∈ B.support) (hP : Geometric T P b B hu) (s : ℝ) :
    (((trineMaslovFramePlane (E b (stripParameter s))).map
      (a.toLinearMap.restrictScalars ℝ)).map
        ((physical T a hX (stripParameter s,face b)).toLinearMap.restrictScalars ℝ)) =
    sphereProductBraneComplexTangentPlane B ⟨u (stripParameter s,face b),hu (stripParameter s)⟩ := by
  let q := (stripParameter s,face b)
  rw [sphereProductBraneComplexTangentPlane_eq_coordinate_map B hB]
  change _ = (B.tangent (hu (stripParameter s)).choose).map
    (sphereProductComplexCoordinateFrame D (u q)).toLinearMap
  rw [← hP,← hX.2.2]
  simp only [← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro x
  let y := E b (stripParameter s) x
  change physical T a hX q (a y) = sphereProductComplexCoordinateFrame D (u q)
    (T.tangentFromModel q (X q y))
  rw [physical_apply,a.symm_apply_apply]

theorem reference_plane (a : H n ≃L[ℂ] FC)
    {X : Square → H n ≃L[ℝ] Fibre} {P : Planes} {E : Bool → ChordInterval → H n ≃L[ℂ] H n}
    (hX : Reads u X P E) (b : Bool) (B : BraneData Iₛ Target)
    (hB : B.Valid (hωD).isNondegenerate)
    (hu : ∀ t, u (t,face b) ∈ B.support) (hP : Geometric T P b B hu)
    (E' : Bool → ChordInterval → FC ≃L[ℂ] FC)
    (he : ∀ b t, (sphereProductComplexRealReference D).map ((E' b t).toLinearMap.restrictScalars ℝ) =
      ((realSubspace (Fin n)).map (a.toLinearMap.restrictScalars ℝ)).map
        ((complexFrameConjugate a (E b t)).toLinearMap.restrictScalars ℝ)) (s : ℝ) :
    (((sphereProductComplexRealReference D).map
      ((E' b (stripParameter s)).toLinearMap.restrictScalars ℝ)).map
        ((physical T a hX (stripParameter s,face b)).toLinearMap.restrictScalars ℝ)) =
    sphereProductBraneComplexTangentPlane B ⟨u (stripParameter s,face b),hu (stripParameter s)⟩ := by
  rw [he,complexFrameConjugate_plane]
  exact physical_plane T a hX b B hB hu hP s


end JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
