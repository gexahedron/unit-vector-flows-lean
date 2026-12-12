module

public import JainFirst.Unconditional.FixedContinuationChain.CompactSweep
public import JainFirst.Pairwise.TrineSpatialMaslovFrameHomotopy

/-! Calculate the angle on the original boundary by the four sides of a homotopy of frames. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationChain.Compact

open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
open scoped Matrix.Norms.Elementwise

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

open Native.Slice.Block (stripConstantPrincipal)
open Pairwise.NativeCylindricalSelectedComparison
open scoped unitInterval
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "Model" n:max => EuclideanSpace ℂ (Fin (n+1))
local instance compactRestoreAngleFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct


open Pairwise.TrineAmbient Pairwise.NativeSelectedStageChainFredholm
open Matrix Matrix.UnitaryGroup
variable {n : ℕ}



open Bundle CategoryTheory
open scoped TauCeti.ComplexManifold

local notation "FC" => (D → ℂ)
local notation "Core" => sphereProductComplexTangentCore D
local notation "Det" => squaredDeterminantCore (sphereProductComplexTangentCore D)
local notation "V" => H (n+1)
local notation "RealV" => realSubspace (Fin (n+1))
local notation "CF" => V ≃L[ℂ] V
local notation "O" n:max => Matrix.unitaryGroup (Fin n) ℝ
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "Key" => (I → Target) × (ℝ → Fibre → Fibre)
local notation "Brane" => BraneData (sphereProductModel D) (D → UnitSphere)


open JainFirst.Unconditional.ContinuationActualIndex JainFirst.Unconditional.CrossBlock GraphTrace

namespace Measured

theorem restore_angle (m : Measured D n) (C : C(I,U (n+1)))
    (q : Bool → Fin (n+1) → ℝ) (hq : ∀ d, m.HasAngles d (q d)) :
    ∃ (B : Bool → I → CF) (hB : ∀ b, Continuous fun t ↦ (B b t : V →L[ℂ] V))
        (α : Bool → ℝ),
      Reads m.map (m.corrected C) m.P B ∧ (∀ d, m.Sweeps C d (α d)) ∧
      (m.index : ℝ) * (2 * Real.pi) = complexBoundaryAngle B hB +
        (modal (q false) + α false) - (modal (q true) + α true) := by
  obtain ⟨A,hA,hAP,hAE,hAL,hIdx⟩ := m.measure q hq
  let E := axialBoundaryFrames A C
  have hE := continuous_axialBoundaryFrames A hA C
  have hRead := read_planes m.P m.g m.gauge m.coherent m.e A C hAP
  have hIso := axial_isotropic m.form m.form_eq A C hAL
  let G := m.correction C
  have hG := continuous_trineMaslovCompatibleGauge m.form m.form_eq
    (m.principal C) (m.principal_compatible C)
  have hArea := trineMaslovCompatibleGauge_area m.form m.form_eq
    (m.principal C) (m.principal_compatible C)
  have h0 := trineMaslovCompatibleGauge_zero m.form m.form_eq
    (m.principal C) (m.principal_compatible C)
  have h1 := trineMaslovCompatibleGauge_one_intertwines m.form m.form_eq
    (m.principal C) (m.principal_compatible C)
  let p (b : Bool) (z : I × I) : I × Square := (z.1,(z.2,face b))
  have hp (b : Bool) : Continuous (p b) :=
    continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
  let F (b : Bool) (z : I × I) := trineMaslovTransportFrame (G (p b z)) (E b z.2)
    (trineMaslovTransportMatrix_det_ne_zero m.form m.form_eq _ _ (hArea _) (hIso b z.2))
  have hF (b : Bool) : Continuous fun z ↦ (F b z : V →L[ℂ] V) :=
    continuous_trineMaslovTransportFrame _ _ (hG.comp (hp b)) ((hE b).comp continuous_snd) _
  have hFP (b : Bool) (z : I × I) : trineMaslovFramePlane (F b z) =
      (trineMaslovFramePlane (E b z.2)).map (G (p b z)).toLinearMap :=
    trineMaslovTransportFrame_plane _ _ _
  let M (τ : I) (b : Bool) (t : I) := F b (τ,t)
  have hc (τ : I) (b : Bool) : Continuous fun t ↦ (M τ b t : V →L[ℂ] V) :=
    (hF b).comp (continuous_const.prodMk continuous_id)
  let Y (d b : Bool) (t : I) := F b (t,face d)
  have he (d b : Bool) : Continuous fun t ↦ (Y d b t : V →L[ℂ] V) :=
    (hF b).comp (continuous_id.prodMk continuous_const)
  let α (d : Bool) := complexBoundaryAngle (Y d) (he d)
  refine ⟨M 1,hc 1,α,?_,?_,?_⟩
  · exact restore (m.chart C) (m.chart_continuous C) G hG h1 m.P E (M 1) hRead
      (fun b t ↦ hFP b (1,t))
  · intro d
    refine ⟨Y d,he d,?_,rfl⟩
    intro b t
    have hh : trineMaslovFramePlane (E b (face d)) = m.correctedPlanes C d b := by
      unfold E
      rw [axial_plane,hAE]
      rfl
    unfold Y
    rw [hFP]
    exact congrArg (fun L : Submodule ℝ V ↦ L.map (G (t,(face d,face b))).toLinearMap) hh
  · have hInit : complexBoundaryAngle (M 0) (hc 0) = complexBoundaryAngle A hA := by
      rw [← complexBoundaryAngle_axial A hA C]
      apply angle_of_same_planes
      intro b t
      change trineMaslovFramePlane (F b (0,t)) = trineMaslovFramePlane (E b t)
      rw [hFP,show G (p b (0,t)) = _ from h0 (t,face b)]
      exact Submodule.map_id _
    have hb : complexBoundaryAngle (M 1) (hc 1) - complexBoundaryAngle (M 0) (hc 0) =
        α true - α false := angle_balance F hF
    rw [hInit] at hb
    linarith only [hb,hIdx]

end Measured

end JainFirst.Unconditional.FixedContinuationChain.Compact
