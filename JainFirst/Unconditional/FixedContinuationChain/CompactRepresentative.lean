module

public import JainFirst.Unconditional.FixedContinuationChain.CompactIndex
public import JainFirst.Pairwise.SignedSquareEndpointGauge

/-! The class and index of a genuine compact strip can be read at a chart centre with the same full Hamiltonian ends. -/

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
local instance compactRepresentativeFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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

open Pairwise.TrineThomChain

variable (low high : BraneData (sphereProductModel D) (D → UnitSphere))
  (h₀ : low.Valid (sphereProductForm_isSymplectic D).isNondegenerate)
  (h₁ : high.Valid (sphereProductForm_isSymplectic D).isNondegenerate)
local notation "labels" => stripLabels low.support high.support
local notation "pair" => sides low high
local notation "edges" => sides_support low high
local notation "Cl" => PolygonClass (TopCat.of Target) labels



def endKey (p : StripData ωD) (x : C(I,Target)) : Key :=
  (x,fun t w ↦ mfderiv Iₛ Iₛ (chordFlow p 0 t) (x chordStart) w)

def Represents (o i : Key) (A : Cl) (k : ℤ) : Prop :=
  ∃ (m : Measured D (Fintype.card D - 1)) (hL : ∀ t, m.map (t,chordStart) ∈ low.support)
      (hU : ∀ t, m.map (t,chordFinish) ∈ high.support),
    m.Supports low high ∧ m.key false = o ∧ m.key true = i ∧
    signedSquareClass labels false true m.map hL hU = A ∧ m.index = k

theorem of_index [Nonempty D]
    (p q : StripData ωD) (i o : C(I,Target)) (u : C(Square,Target))
    (hL : ∀ t, u (t,chordStart) ∈ low.support) (hU : ∀ t, u (t,chordFinish) ∈ high.support)
    (ho : ∀ t, u (chordStart,t) = o t) (hi : ∀ t, u (chordFinish,t) = i t)
    {k : ℤ} (h : HasIndex low high p q i o u k) :
    Represents low high (endKey p o) (endKey q i)
      (signedSquareClass labels false true u hL hU) k := by
  let n := Fintype.card D - 1
  have hn : Module.finrank ℝ Fibre = 2 * (n+1) := by
    have hc : n + 1 = Fintype.card D := Nat.sub_add_cancel Fintype.card_pos
    rw [hc]
    simp [Module.finrank_pi_fintype,mul_comm]
  obtain ⟨m,rfl,hF,hk,hs⟩ := Measured.of_attached hn low high p q i o u h
  refine ⟨m,hL,hU,hs,Prod.ext (funext ho) ?_,Prod.ext (funext hi) ?_,rfl,hk⟩
  · exact congrFun hF false
  · exact congrFun hF true

namespace Measured

def chainEnd (m : Measured D n)
    (hL : ∀ t, m.map (t,chordStart) ∈ low.support) (hU : ∀ t, m.map (t,chordFinish) ∈ high.support)
    (d : Bool) : (polygonComplex (TopCat.of Target) labels).X 1 :=
  signedChordEndChain labels false true (signedSquareEnd m.map (face d))
    (hL (face d)) (hU (face d))

theorem chainEnd_eq {m l : Measured D n} {d j : Bool}
    (hL : ∀ t, m.map (t,chordStart) ∈ low.support) (hU : ∀ t, m.map (t,chordFinish) ∈ high.support)
    (gL : ∀ t, l.map (t,chordStart) ∈ low.support) (gU : ∀ t, l.map (t,chordFinish) ∈ high.support)
    (he : m.key d = l.key j) :
    chainEnd low high m hL hU d = chainEnd low high l gL gU j := by
  have hp : signedSquareEnd m.map (face d) = signedSquareEnd l.map (face j) :=
    ContinuousMap.ext fun t ↦ congrFun (congrArg Prod.fst he) t
  unfold chainEnd
  simp only [hp]

end Measured

end JainFirst.Unconditional.FixedContinuationChain.Compact
