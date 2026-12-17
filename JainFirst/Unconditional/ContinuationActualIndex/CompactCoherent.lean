module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactAxial

/-! The aligned real models recover the exact trace planes and agree along both full chord paths. -/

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


def SquareExtension (u : C(Square,Target)) (g : Gauges) (Z : Square → Fibre ≃L[ℝ] Fibre) : Prop :=
  Continuous (fun q ↦ (Z q).toContinuousLinearMap) ∧
  (∀ q x y, modelSymplecticForm u (Z q x) (Z q y) = modelSymplecticForm u x y) ∧
  (∀ z ∈ Floer.closedStrip, Z (stripParameter z.1,chordParameter z.2) = gauge g z) ∧
  ∀ d (t : ChordInterval), Z (face d,t) = g d t

theorem read_planes (P : Planes) (g : Gauges) (Z : Square → Fibre ≃L[ℝ] Fibre)
    (hZ : SquareExtension u g Z) (e : Fibre ≃L[ℝ] H n)
    (A : Bool → ChordInterval → H n ≃L[ℂ] H n) (C : C(ChordInterval,U n))
    (hA : ∀ b s, trineMaslovFramePlane (A b (stripParameter s)) = (traces g P b s).map e.toLinearMap)
    (b : Bool) (s : ℝ) :
    (trineMaslovFramePlane (axialBoundaryFrames A C b (stripParameter s))).map
      (fromCoordinates Z e C (stripParameter s,face b)).toLinearMap = P b s := by
  let q := (stripParameter s,face b)
  let W := stripUnitaryRealEquiv (C (stripParameter s))
  have hz : (s,edge b) ∈ Floer.closedStrip := by
    cases b
    · exact ⟨le_rfl,zero_le_one⟩
    exact ⟨zero_le_one,le_rfl⟩
  have ht : chordParameter (edge b) = face b := by
    have hh : edge b = (face b : ChordInterval).val := by cases b <;> rfl
    rw [hh]
    exact projIcc_of_mem zero_le_one (face b : ChordInterval).property
  have he : Z q = gauge g (s,edge b) := by
    have h := hZ.2.2.1 (s,edge b) hz
    change Z (stripParameter s,chordParameter (edge b)) = _ at h
    rwa [ht] at h
  have hr (x : Fibre) : fromCoordinates Z e C q (W (e x)) = gauge g (s,edge b) x := by
    change Z q (e.symm (W.symm (W (e x)))) = _
    rw [W.symm_apply_apply,e.symm_apply_apply,he]
  rw [axial_plane,hA]
  ext x
  constructor
  · rintro ⟨_,⟨_,⟨y,hy,rfl⟩,rfl⟩,rfl⟩
    change fromCoordinates Z e C q (W (e y)) ∈ P b s
    rw [hr]
    exact hy
  intro hx
  obtain ⟨y,rfl⟩ := (gauge g (s,edge b)).surjective x
  exact ⟨W (e y),⟨e y,⟨y,hx,rfl⟩,rfl⟩,hr y⟩

theorem agree_ends (g h : Gauges) (F : Bool → ℝ → Fibre → Fibre)
    (hu : Flows T g F) (hv : Flows S h F)
    (Z Y : Square → Fibre ≃L[ℝ] Fibre)
    (hZ : SquareExtension u g Z) (hY : SquareExtension v h Y)
    (e f : Fibre ≃L[ℝ] H n) (C : C(ChordInterval,U n))
    (hC : ∀ d x, toLinearIsometryEquiv (C (face d)) (e x) = f (compareAt T S d x))
    (d : Bool) (t : ChordInterval) (x : H n) :
    (T.tangentFromModel (face d,t) (fromCoordinates Z e C (face d,t) x) : Fibre) =
      (S.tangentFromModel (face d,t) (fromCoordinates Y f 1 (face d,t) x) : Fibre) := by
  let W := stripUnitaryRealEquiv (C (face d))
  obtain ⟨y,rfl⟩ := (e.trans W).surjective x
  have hw : W (e y) = f (compareAt T S d y) := hC d y
  have hl : fromCoordinates Z e C (face d,t) (W (e y)) = g d t y := by
    change Z (face d,t) (e.symm (W.symm (W (e y)))) = _
    rw [W.symm_apply_apply,e.symm_apply_apply,hZ.2.2.2]
  have hr : fromCoordinates Y f 1 (face d,t) (W (e y)) = h d t (compareAt T S d y) := by
    have hone (a : H n) : (stripUnitaryRealEquiv (1 : U n)).symm a = a := by
      apply (stripUnitaryRealEquiv (1 : U n)).injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
      change a = toLinearIsometryEquiv (1 : U n) a
      simp
    change Y (face d,t) (f.symm ((stripUnitaryRealEquiv (1 : U n)).symm (W (e y)))) = _
    rw [hone,hw,f.symm_apply_apply,hY.2.2.2]
  rw [ContinuousLinearEquiv.trans_apply,hl,hr]
  exact (flow_comparison T S g h F hu hv d t y).symm


end JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
