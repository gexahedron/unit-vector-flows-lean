module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactActualStates
public import JainFirst.Unconditional.FixedContinuationChain.MeasuredAngle

/-! A single attached state index. The endpoint key records both the full chord and the differential of its Hamiltonian flow. -/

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
local instance compactMeasureFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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


variable (D n) in
structure Measured where
  map : C(Square,Target)
  T : StripProductTransport map
  g : Gauges
  F : Bool → ℝ → Fibre → Fibre
  flow : Flows T g F
  gauge : Square → Fibre ≃L[ℝ] Fibre
  coherent : SquareExtension map g gauge
  P : Planes
  Q : Ends
  e : Fibre ≃L[ℝ] V
  hermitian : Hermitian map e
  form : SymplecticForm V
  form_eq : ∀ x y, (inner ℂ x y).im = form x y
  compatible : form.Compatible (AlmostComplexStructure.ofComplexModule V)
  lagrangian : ∀ d b, form.IsLagrangian ((ends g Q d b).map e.toLinearMap)
  transverse : ∀ d, Disjoint ((ends g Q d false).map e.toLinearMap)
    ((ends g Q d true).map e.toLinearMap)
  analytic : StripEuclideanEndModel form 0
    (fun b s ↦ (traces g P b s).map e.toLinearMap) (fun d b ↦ (ends g Q d b).map e.toLinearMap)

namespace Measured

variable (m : Measured D n)

def plane (d b : Bool) : Submodule ℝ V := (ends m.g m.Q d b).map m.e.toLinearMap

def key (d : Bool) : Key := (fun t ↦ m.map (face d,t), m.F d)

def index : ℤ := (stripConstantPrincipal (stripEuclideanPrincipal (n+1)) 0
  (fun b s ↦ (traces m.g m.P b s).map m.e.toLinearMap) 4).index

def SameTraces (B : Bool → Brane) : Prop :=
  Tangents m.T m.Q (fun d j w ↦ (B j).TangentAt (m.map (face d,face j)) w)

def Supports (low high : Brane) : Prop :=
  ∃ (hl : ∀ t, m.map (t,chordStart) ∈ low.support)
    (hu : ∀ t, m.map (t,chordFinish) ∈ high.support),
    Boundaries m.T (stripLabels low.support high.support) (sides low high)
      (sides_support low high) m.P false true hl hu ∧ SameTraces m (sides low high)

theorem of_attached (hn : Module.finrank ℝ Fibre = 2 * (n+1))
    (low high : Brane) (p q : StripData ωD) (i o : C(I,Target)) (u : C(Square,Target))
    {k : ℤ} (h : HasIndex low high p q i o u k) :
    ∃ m : Measured D n, m.map = u ∧ m.F = flowFields p q i o ∧
      m.index = k ∧ m.Supports low high := by
  obtain ⟨T,P,g,Q,hl,hu,hb,hg,hf,ht,ha⟩ := h
  obtain ⟨e,Ω,he,hΩ,hC,hLag,hD,⟨M⟩,hk⟩ := measure_chart hn _ _ _ ha
  obtain ⟨Z,hZ⟩ := hg.extend
  refine ⟨⟨u,T,g,_,hf,Z,hZ,P,Q,e,he,Ω,hΩ,hC,hLag,hD,M⟩,rfl,rfl,hk.symm,hl,hu,hb,?_⟩
  intro d b w
  cases b
  · exact ht d false w
  · exact ht d true w

end Measured

end JainFirst.Unconditional.FixedContinuationChain.Compact
