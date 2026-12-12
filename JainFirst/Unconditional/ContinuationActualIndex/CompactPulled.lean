module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactAxial
public import JainFirst.Pairwise.TrineSpatialMaslovCompatibleGauge
public import JainFirst.Pairwise.TrineSpatialMaslovFrameHomotopy

/-! Transport the round structure to aligned coordinates. Common physical frames give identical compatible structures along each chord. -/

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


def pulled (u : C(Square,Target)) (A : Square → H n ≃L[ℝ] Fibre)
    (q : Square) : AlmostComplexStructure (H n) :=
  (round u).transport (A q).symm.toLinearEquiv

theorem pulled_apply (u : C(Square,Target)) (A : Square → H n ≃L[ℝ] Fibre)
    (q : Square) (x : H n) :
    A q (pulled u A q x) = modelStructure (u := u) (A q x) := by
  rw [← round_matrix u,pulled,AlmostComplexStructure.transport_apply]
  exact (A q).apply_symm_apply _

theorem pulled_continuous (u : C(Square,Target)) (A : Square → H n ≃L[ℝ] Fibre)
    (hA : Continuous (fun q ↦ (A q).toContinuousLinearMap)) : Continuous (pulled u A) := by
  have ha := continuous_trineMaslov_equiv_symm A hA
  have hc := ha.clm_comp ((continuous_const (y := (round u).toLinearMap.toContinuousLinearMap)).clm_comp hA)
  refine AlmostComplexStructure.continuous_iff.mpr (hc.congr fun q ↦ ?_)
  apply ContinuousLinearMap.ext
  intro x
  exact (AlmostComplexStructure.transport_apply (round u) (A q).symm.toLinearEquiv x).symm

theorem pulled_compatible (Ω : SymplecticForm (H n)) (A : Square → H n ≃L[ℝ] Fibre)
    (hA : ∀ q x y, modelSymplecticForm u (A q x) (A q y) = Ω x y)
    (q : Square) : Ω.Compatible (pulled u A q) := by
  have he : (modelSymplecticForm u).transport (A q).symm.toLinearEquiv = Ω := by
    apply SymplecticForm.toBilinForm_injective
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change ((modelSymplecticForm u).transport (A q).symm.toLinearEquiv) x y = Ω x y
    rw [SymplecticForm.transport_apply]
    exact hA q x y
  have h := (round_compatible u).transport (A q).symm.toLinearEquiv
  rw [he] at h
  exact h

theorem pulled_eq (A B : Square → H n ≃L[ℝ] Fibre)
    (q : Square) (hp : u q = v q)
    (h : ∀ x, (T.tangentFromModel q (A q x) : Fibre) = (S.tangentFromModel q (B q x) : Fibre)) :
    pulled u A q = pulled v B q := by
  have hc (x) : modelComparison T S q q (A q x) = B q x := by
    apply (S.tangentFromModel q).injective
    rw [tangentFromModel_modelComparison]
    exact h x
  apply AlmostComplexStructure.isEmbedding_toContinuousLinearMap.injective
  apply ContinuousLinearMap.ext
  intro x
  change pulled u A q x = pulled v B q x
  apply (B q).injective
  rw [← hc,pulled_apply,pulled_apply,modelComparison_intertwines T S hp,hc]


end JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
