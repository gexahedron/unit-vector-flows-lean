module

public import JainFirst.Unconditional.SelectedEdgeReplacement.Basis
public import JainFirst.Unconditional.CompactChainMaps.Shape
public import JainFirst.Unconditional.AutonomousContinuationWeights.CompactPhysical
public import JainFirst.Unconditional.SelectedEdgeReplacement.Incoming
public import JainFirst.Unconditional.CylindricalEndBlocks.IsolatedBridge
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.StripClassCore
import all JainFirst.Pairwise.NativeGraphStrips
import all JainFirst.Pairwise.NativeCylindricalEndGraphNormalization

/-! Compare the normalized physical orbit count with the index-one count on a cylinder end. -/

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

open JainFirst.Unconditional.CylindricalEndBlocks
  JainFirst.Pairwise.TwoBlockAcyclicity

theorem end_iff (i : Finset E × Bool) (A : Data)
    (P : ∀ {x y : endCh A i}, Floer.StripModuli x y → Prop)
    (w : ∀ {x y : endCh A i}, Floer.StripModuli x y → kˣ)
    (g : (endCh A i) → kˣ)
    (hp : ∀ {x y : endCh A i} (q : Floer.StripModuli x y),
      IsOpen ({q} : Set (Floer.StripModuli x y)) ↔ P q)
    (hw : ∀ {x y : endCh A i} (q : Floer.StripModuli x y),
      w q = g y * stripWeight f (-nativeTraceEndModuliEvaluation G φ hR small edge A i q) *
        (g x)⁻¹) :
    EndExact G φ hR small edge f i A ↔
      ExactCount (fun x y : endCh A i ↦ {q : Floer.StripModuli x y // P q})
        (fun q ↦ (w q.val : k)) := by
  refine change_basis (Equiv.refl (endCh A i)) g (native A i) (wt i)
    (fun x y : endCh A i ↦ {q : Floer.StripModuli x y // P q}) (fun q ↦ (w q.val : k))
    (fun x y ↦ (Equiv.refl (Floer.StripModuli x y)).subtypeEquiv (fun q ↦ hp q)) ?_
  intro x y q
  have hn : (Quotient.mk (stripTranslation x y) (rep q) : Floer.StripModuli x y) = q.val :=
    rep_eq q
  have hr := physical_orbit G φ hR small edge f i A (rep q).val (rep q).property
  rw [hn,Strip.toContinuation_polygonClass] at hr
  have h := hw q.val
  rw [← hr] at h
  exact congrArg (fun z : kˣ ↦ (z : k)) h

end JainFirst.Unconditional.SelectedEdgeReplacement
