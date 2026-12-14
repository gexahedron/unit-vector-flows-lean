module

public import JainFirst.Unconditional.SelectedTorusError.Crossing
public import JainFirst.Pairwise.OrdinarySplitSquare
public import JainFirst.Pairwise.TorusChordBound
public import JainFirst.Unconditional.FirstTorusOrder.Split
public import JainFirst.Unconditional.SelectedTorusError.Gauge
import all JainFirst.Pairwise.FiniteStageCountEndpoint
import all JainFirst.Pairwise.GraphNativeCount
import all JainFirst.Pairwise.NativeGraphStrips

/-! The normalization at the ordinary source preserves the scalar square. -/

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

open JainFirst.Unconditional.CylindricalEndBlocks
  JainFirst.Unconditional.SelectedTorusError

theorem scalar_scale [CharP k 2] {X : Type} [Fintype X] (g : X → kˣ)
    (A B : Matrix X X k) (c : k) (h : Scalar A c)
    (he : ∀ i o, B o i = (g o : k) * A o i * (((g i)⁻¹ : kˣ) : k)) :
    Scalar B c := by
  refine scalar_equiv (d := A.mulVecLin) (u := B.mulVecLin) (unitScaleEquiv g) ?_ c h
  intro x
  funext o
  simp only [unitScaleEquiv_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hx : (((g i)⁻¹ : kˣ) : k) * (g i : k) = 1 := by exact_mod_cast Units.inv_mul (g i)
  rw [he,← mul_assoc,← mul_assoc,mul_assoc _ (((g i)⁻¹ : kˣ) : k),hx,mul_one]

local notation "ω" => (fun q ↦ ((weight (∅ : Finset E)) (rep q).val.polygonClass : k))

variable [rigid : ∀ i o : HamiltonianChord (F.data a) (nativeLabels false) (nativeLabels true),
    Fintype (IsolatedStrip i o)]

theorem normalized_square [CharP k 2] (hp : OriginalLocalPacket ε hε hπ rate δ F a)
    [Fintype Ch] [∀ x y, Fintype (ord x y)] :
    Scalar (count ord ω) (vertexSum G φ F a f) :=
  scalar_scale (fun x : Ch ↦ gauge (P.data ∅) ∅ x)
    (count ord (terms f)) (count ord ω) _ (split_square G φ P hp f)
    (fun x y ↦ gauge_entry G φ hR small edge f (P.data ∅) ∅ x y)

end JainFirst.Unconditional.FirstTorusOrder
