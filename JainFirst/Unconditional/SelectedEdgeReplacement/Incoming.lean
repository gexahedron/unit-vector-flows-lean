module

public import JainFirst.Unconditional.SelectedEdgeReplacement.Basis
public import JainFirst.Unconditional.CompactChainMaps.Shape
public import JainFirst.Unconditional.AutonomousContinuationWeights.CompactPhysical
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.StripClassCore
import all JainFirst.Pairwise.NativeGraphStrips
import all JainFirst.Pairwise.NativeCylindricalEndGraphNormalization

/-! Use a single ordinary stage differential on both sides of each change of coordinates. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators Manifold

namespace JainFirst.Unconditional.SelectedEdgeReplacement

open JainFirst.Floer JainFirst.Floer.SplitProduct JainFirst.Floer.V4
  JainFirst.Pairwise JainFirst.Pairwise.GraphCoefficients
  JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Unconditional.CompactChainMaps
  JainFirst.Unconditional.AutonomousContinuationWeights.Compact
  JainFirst.Unconditional.ContinuationBoundaryWeights
  JainFirst.Pairwise.GraphTrace

set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6800000
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 4096

variable {V E k : Type} [Fintype V] [Fintype E] [DecidableEq E] [Field k]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {r : ℝ} (hR : 0 < r) (small : r < 1 / 8) (edge : E) (f : E → kˣ)

local notation "Data" => StripData (sphereProductForm (Dart E))
local notation "baseCh" A:max s:max => HamiltonianChord A G.vertexConstraint (edgeStage s)
local notation "endCh" A:max i:max => HamiltonianChord A G.vertexConstraint
  (nativeTraceEndUpperSupport hR small edge i)
local notation "ordinary" A:max s:max => (fun x y : baseCh A s ↦ IsolatedStrip x y)
local notation "native" A:max i:max => (fun x y : endCh A i ↦ IsolatedStrip x y)
local notation "gauge" A:max s:max x:max =>
  stripWeight f (nativeTraceEndFalseNormalizationGauge G φ hR small edge A s x)
local notation "physical" i:max => compactPhysicalClassWeight G φ hR small edge i f rfl
local notation "wt" i:max => (fun q ↦ ((physical i) (rep q).val.polygonClass : k))
local notation "ordinaryWt" => (fun q ↦ (stageModuliWeight G φ f q.val : k))

def StageExact (s : Finset E) (A : Data) : Prop :=
  ExactCount (ordinary A s) ordinaryWt

def EndExact (i : Finset E × Bool) (A : Data) : Prop :=
  ExactCount (native A i) (wt i)

theorem incoming_iff (s : Finset E) (A : Data) :
    StageExact G φ f s A ↔ EndExact G φ hR small edge f (s,false) A := by
  refine change_basis (Equiv.refl (baseCh A s)) (fun x ↦ gauge A s x)
    (ordinary A s) ordinaryWt (native A (s,false)) (wt (s,false))
    (fun _ _ ↦ Equiv.refl _) ?_
  intro x y q
  have hx : stageModuliWeight G φ f q.val = stageStripWeight G φ f (rep q).val :=
    (congrArg (fun w : Floer.StripModuli x y ↦ stageModuliWeight G φ f w) (rep_eq q).symm).trans
      (stageModuliWeight_mk G φ f (rep q))
  change ((physical (s,false)) (rep q).val.polygonClass : k) = _
  rw [hx,← Strip.toContinuation_polygonClass]
  exact congrArg (fun u : kˣ ↦ (u : k))
    (ordinary_incoming G φ hR small edge f s A (rep q).val)

end JainFirst.Unconditional.SelectedEdgeReplacement
