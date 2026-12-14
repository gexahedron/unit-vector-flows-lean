module

public import JainFirst.Unconditional.SelectedTorusError.Crossing
public import JainFirst.Pairwise.OrdinarySplitSquare
public import JainFirst.Pairwise.TorusChordBound
public import JainFirst.Unconditional.FirstTorusOrder.Gauge
public import JainFirst.Unconditional.FirstTorusOrder.Transport
public import JainFirst.Unconditional.FirstTorusOrder.Common
import all JainFirst.Pairwise.FiniteStageCountEndpoint
import all JainFirst.Pairwise.GraphNativeCount
import all JainFirst.Pairwise.NativeGraphStrips

/-! Read the transported scalar on the common end without choosing an ordering of its chords. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators Manifold

namespace JainFirst.Unconditional.FirstTorusOrder

open JainFirst.Floer JainFirst.Floer.SplitProduct JainFirst.Floer.V4
  JainFirst.Pairwise JainFirst.Pairwise.GraphCoefficients
  JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.NativeTorusWeights
  JainFirst.Pairwise.TrineAmbient JainFirst.Analysis JainFirst.NativeInterface.V2
  JainFirst.Unconditional.OrdinaryStage

set_option quotPrecheck false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4096

variable {V E k : Type} [Fintype V] [Fintype E] [DecidableEq E] [Field k]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
    {a : HilbertParameters} (P : OrdinaryStageFamily G φ axes F a)
    {rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}

local notation "Ch" => HamiltonianChord (P.data ∅) G.vertexConstraint (edgeStage (∅ : Finset E))

open JainFirst.Pairwise.TrineReindex JainFirst.Unconditional.PSS
  JainFirst.Unconditional.MovingTotalHomotopy

local notation "Loc" => HamiltonianChord (F.data a) (nativeLabels false) (nativeLabels true)
local notation "ord" => (fun x y : Ch ↦ IsolatedStrip x y)
local notation "valAt" f:max v:max => (fun i ↦ f (φ v i).val.1)
local notation "terms" f:max => (fun q ↦ (stageModuliWeight G φ f q.val : k))

open JainFirst.Unconditional.CompactChainMaps
  JainFirst.Unconditional.AutonomousContinuationWeights.Compact
  JainFirst.Unconditional.ContinuationBoundaryWeights
  JainFirst.Pairwise.GraphTrace

variable {r : ℝ} (hR : 0 < r) (small : r < 1 / 8) (edge : E) (f : E → kˣ)
local notation "Data" => StripData (sphereProductForm (Dart E))
local notation "baseCh" A:max s:max => HamiltonianChord A G.vertexConstraint (edgeStage s)
local notation "gauge" A:max s:max x:max =>
  stripWeight f (nativeTraceEndFalseNormalizationGauge G φ hR small edge A s x)
local notation "weight" s:max => compactPhysicalClassWeight G φ hR small edge (s,false) f
  (U := edgeStage s) rfl

variable [CharP k 2]

local notation "endOrbits" B:max =>
  (fun x y : baseCh B (∅ : Finset E) ↦ IsolatedStrip x y)
local notation "ω" κ:max => (fun q ↦
  (compactPhysicalClassWeight G κ hR small edge (∅,false) f rfl (rep q).val.polygonClass : k))

def Received (B : Data) (z : k) : Prop :=
  ScalarCount (endOrbits B) (ω φ) z

theorem same_scalar (ψ : ∀ v, Fin 3 ≃ G.Incident v) (B : Data) {z z' : k}
    (h : Received G φ hR small edge f B z) (h' : Received G ψ hR small edge f B z') :
    z = z' := by
  unfold Received at h h'
  rw [same_character G φ ψ hR small edge (∅,false) f] at h
  exact scalar_count_unique h h'

end JainFirst.Unconditional.FirstTorusOrder
