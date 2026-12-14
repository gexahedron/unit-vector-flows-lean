module

public import JainFirst.Unconditional.SelectedEdgeReplacement.Basis
public import JainFirst.Unconditional.CompactChainMaps.Shape
public import JainFirst.Unconditional.AutonomousContinuationWeights.CompactPhysical
public import JainFirst.Unconditional.SelectedEdgeReplacement.Row
public import JainFirst.Unconditional.SelectedEdgeReplacement.Incoming
public import JainFirst.Unconditional.CompactChainMaps.Labels
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.StripClassCore
import all JainFirst.Pairwise.NativeGraphStrips
import all JainFirst.Pairwise.NativeCylindricalEndGraphNormalization

/-! Rewrite the two support equalities before using the compact retract. -/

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

open JainFirst.Unconditional.CompactCompositionError

theorem labelled_iff (i : Finset E × Bool) (A : Data)
    {L U : Set (Dart E → UnitSphere)} (hl : L = G.vertexConstraint)
    (hu : U = nativeTraceEndUpperSupport hR small edge i) :
    ExactCount (fun x y : HamiltonianChord A L U ↦ IsolatedStrip x y)
      (fun q ↦ coefficient G φ edge hR small i f hl hu (rep q).val.polygonClass) ↔
      EndExact G φ hR small edge f i A := by
  subst L U
  rfl

theorem labelled_drop [CharP k 2] (i : Finset E × Bool) (R : RoundTrip E)
    (hl : R.lower = G.vertexConstraint)
    (hu : R.upper = nativeTraceEndUpperSupport hR small edge i)
    (h : Drop R (coefficient G φ edge hR small i f hl hu)) :
    EndExact G φ hR small edge f i R.middle → EndExact G φ hR small edge f i R.base :=
  fun hm ↦ (labelled_iff G φ hR small edge f i R.base hl hu).mp
    (h ((labelled_iff G φ hR small edge f i R.middle hl hu).mpr hm))

end JainFirst.Unconditional.SelectedEdgeReplacement
