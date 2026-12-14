module

public import JainFirst.Unconditional.SelectedEdgeReplacement.Basis
public import JainFirst.Unconditional.CompactChainMaps.Shape
public import JainFirst.Unconditional.AutonomousContinuationWeights.CompactPhysical
public import JainFirst.Unconditional.SelectedEdgeReplacement.Incoming
public import JainFirst.Unconditional.CompactCompositionFrames.Outgoing
import all JainFirst.Unconditional.CompactCompositionFrames.Outgoing
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.StripClassCore
import all JainFirst.Pairwise.NativeGraphStrips
import all JainFirst.Pairwise.NativeCylindricalEndGraphNormalization

/-! Transport the isolated orbits of the ordinary sphere by the prescribed upper isotopy. -/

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

open JainFirst.Unconditional.CompactCompositionFrames
  JainFirst.Unconditional.OrdinaryStage
  JainFirst.Floer.V4.UpperTransport

theorem isolated_transport {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) :
    IsOpen ({x} : Set X) ↔ IsOpen ({e x} : Set Y) := by
  have h : IsOpen (e '' ({x} : Set X)) ↔ IsOpen ({x} : Set X) := e.isOpen_image
  simpa only [Set.image_singleton] using h.symm

variable [Fact (r < 1 / 8)]
local notation "smallR" => Fact.out (p := r < 1 / 8)

theorem outgoing_iff {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {a : HilbertParameters} (P : OrdinaryStageFamily G φ axes F a) (s : Finset E) :
    StageExact G φ f (insert edge s) (P.data (insert edge s)) ↔
      EndExact G φ hR smallR edge f (insert edge s,true) (imageDatum G φ edge hR P s) := by
  obtain ⟨e,g,_,ht⟩ := ordinary_outgoing G φ hR smallR edge f s (P.data (insert edge s))
  choose m _hmap hm using ht
  let A := P.data (insert edge s)
  let B := imageDatum G φ edge hR P s
  let i := (insert edge s,true)
  let r (x y : baseCh A (insert edge s)) : IsolatedStrip x y ≃ IsolatedStrip (e x) (e y) :=
    (m x y).toEquiv.subtypeEquiv (fun z ↦ isolated_transport (m x y) z)
  refine change_basis e (fun x ↦ stripWeight f (-g x))
    (ordinary A (insert edge s)) ordinaryWt
    (fun x y : HamiltonianChord B G.vertexConstraint (nativeTraceEndUpperSupport hR smallR edge i)
      ↦ IsolatedStrip x y)
    (fun q ↦ (compactPhysicalClassWeight G φ hR smallR edge i f rfl (rep q).val.polygonClass : k)) r ?_
  intro x y q
  let v := rep (r x y q)
  have he : (Quotient.mk (stripTranslation (e x) (e y)) v : Floer.StripModuli (e x) (e y)) =
      (m x y) q.val := rep_eq (r x y q)
  have hv := hm x y v.val v.property
  rw [he,Homeomorph.symm_apply_apply,Strip.toContinuation_polygonClass] at hv
  exact congrArg (fun z : kˣ ↦ (z : k)) hv

end JainFirst.Unconditional.SelectedEdgeReplacement
