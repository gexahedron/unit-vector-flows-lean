module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactChartIndex
public import JainFirst.Floer.V4.PairExistence.StripProductTransportComparison

/-! Compare normalized end planes using the same physical chord flow on both strips. The comparison is constant across the full width. -/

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

def Flows (g : Gauges) (F : Bool → ℝ → Fibre → Fibre) : Prop :=
  ∀ d t, t ∈ Width → ∀ w : Fibre,
    (T.tangentFromModel (face d,chordParameter t) (g d t w) : Fibre) =
      F d t (T.tangentFromModel (face d,chordStart) w)

def Tangents (Q : Ends) (L : Bool → Bool → Fibre → Prop) : Prop :=
  ∀ d b w, w ∈ Q d b ↔ L d b (T.tangentFromModel (face d,face b) w)

def compareAt (d : Bool) : Fibre ≃L[ℝ] Fibre :=
  modelComparison T S (face d,chordStart) (face d,chordStart)

theorem flow_comparison (g h : Gauges) (F : Bool → ℝ → Fibre → Fibre)
    (hu : Flows T g F) (hv : Flows S h F)
    (d : Bool) (t : ChordInterval) (w : Fibre) :
    (S.tangentFromModel (face d,t) (h d t (compareAt T S d w)) : Fibre) =
      (T.tangentFromModel (face d,t) (g d t w) : Fibre) := by
  have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
  have h₀ := hu d t t.property w
  have h₁ := hv d t t.property (compareAt T S d w)
  rw [ht] at h₀ h₁
  rw [h₁,h₀,compareAt,tangentFromModel_modelComparison]

theorem normalized_end_mem (g h : Gauges) (F : Bool → ℝ → Fibre → Fibre)
    (hu : Flows T g F) (hv : Flows S h F)
    (Q R : Ends) (L : Bool → Bool → Fibre → Prop)
    (hQ : Tangents T Q L) (hR : Tangents S R L)
    (d b : Bool) (w : Fibre) :
    compareAt T S d w ∈ ends h R d b ↔ w ∈ ends g Q d b := by
  change h d (edge b) (compareAt T S d w) ∈ R d b ↔ g d (edge b) w ∈ Q d b
  have ht : edge b = (face b : ChordInterval).val := by cases b <;> rfl
  rw [ht,hR d b,hQ d b,flow_comparison T S g h F hu hv]

theorem normalized_unitary_comparison {n : ℕ}
    (g h : Gauges) (F : Bool → ℝ → Fibre → Fibre)
    (hu : Flows T g F) (hv : Flows S h F)
    (Q R : Ends) (L : Bool → Bool → Fibre → Prop)
    (hQ : Tangents T Q L) (hR : Tangents S R L)
    (hface : ∀ (d : Bool) (t : ChordInterval), u (face d,t) = v (face d,t))
    (e f : Fibre ≃L[ℝ] H n)
    (he : ∀ x, e (modelStructure (u := u) x) = Complex.I • e x)
    (hf : ∀ x, f (modelStructure (u := v) x) = Complex.I • f x)
    (heω : ∀ x y, (inner ℂ (e x) (e y)).im = modelSymplecticForm u x y)
    (hfω : ∀ x y, (inner ℂ (f x) (f y)).im = modelSymplecticForm v x y) :
    ∃ V : Bool → U n,
      (∀ d x, Matrix.UnitaryGroup.toLinearIsometryEquiv (V d) (e x) = f (compareAt T S d x)) ∧
      ∀ d b, ((ends g Q d b).map e.toLinearMap).map
        ((Matrix.UnitaryGroup.toLinearIsometryEquiv (V d)).toLinearEquiv.restrictScalars ℝ).toLinearMap =
        (ends h R d b).map f.toLinearMap := by
  choose V hV using fun d ↦ exists_unitary_modelComparison T S e f he hf heω hfω (hface d chordStart)
  refine ⟨V,hV,?_⟩
  intro d b
  ext x
  have hmem := normalized_end_mem T S g h F hu hv Q R L hQ hR d b
  constructor
  · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
    exact ⟨compareAt T S d w,(hmem w).2 hw,(hV d w).symm⟩
  rintro ⟨y,hy,rfl⟩
  obtain ⟨w,rfl⟩ := (compareAt T S d).surjective y
  exact ⟨e w,⟨w,(hmem w).1 hy,rfl⟩,hV d w⟩


end JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
