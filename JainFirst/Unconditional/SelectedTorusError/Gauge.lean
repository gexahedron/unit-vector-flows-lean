module

public import JainFirst.Pairwise.CrossingEnergy
public import JainFirst.Pairwise.NativeBaseStageOriginalPacket
public import JainFirst.Unconditional.OrdinaryStage.BaseStage
public import JainFirst.Unconditional.SelectedTorusError.Crossing
public import JainFirst.Unconditional.CompactChainMaps.Shape
public import JainFirst.Unconditional.AutonomousContinuationWeights.CompactPhysical

import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.StripClassCore
import all JainFirst.Pairwise.NativeGraphStrips
import all JainFirst.Pairwise.NativeCylindricalEndGraphNormalization

/-! Keep the two chord normalizations when passing to an ordinary stage count. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators Manifold

namespace JainFirst.Unconditional.SelectedTorusError

open JainFirst.Floer JainFirst.Floer.SplitProduct JainFirst.Floer.V4
  JainFirst.Pairwise JainFirst.Pairwise.GraphCoefficients
  JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.NativeTorusWeights
  JainFirst.Pairwise.TrineAmbient JainFirst.Analysis JainFirst.NativeInterface.V2
  JainFirst.Unconditional.OrdinaryStage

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

theorem gauge_entry (A : Data) (s : Finset E) (x y : baseCh A s)
    [Fintype (IsolatedStrip x y)] :
    (∑ q : IsolatedStrip x y, ((weight s) (rep q).val.polygonClass : k)) =
      (gauge A s y : k) * (∑ q : IsolatedStrip x y, (stageModuliWeight G φ f q.val : k)) *
        (((gauge A s x)⁻¹ : kˣ) : k) := by
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro q _
  have hx : stageModuliWeight G φ f q.val = stageStripWeight G φ f (rep q).val :=
    (congrArg (fun w : Floer.StripModuli x y ↦ stageModuliWeight G φ f w) (rep_eq q).symm).trans
      (stageModuliWeight_mk G φ f (rep q))
  rw [hx,← Strip.toContinuation_polygonClass]
  exact congrArg (fun u : kˣ ↦ (u : k))
    (ordinary_incoming G φ hR small edge f s A (rep q).val)

theorem normalized_energy [CharP k 2] (hp : OriginalLocalPacket ε hε hπ rate δ F a)
    (x y : Ch) [Fintype (IsolatedStrip x y)]
    (hne : (∑ q : IsolatedStrip x y, ((weight (∅ : Finset E)) (rep q).val.polygonClass : k)) ≠ 0) :
    ∃ q : IsolatedStrip x y, q.val.energy = Real.pi := by
  refine split_energy G φ P hp f x y ?_
  intro he
  exact hne (by
    rw [gauge_entry G φ hR small edge f (P.data ∅) ∅ x y,he,mul_zero,zero_mul])


end JainFirst.Unconditional.SelectedTorusError
