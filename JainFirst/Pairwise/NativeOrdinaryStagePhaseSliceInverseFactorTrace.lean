module

public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseTraceCore
public import JainFirst.Pairwise.NativeBaseStageInitialProductModel
public import JainFirst.Pairwise.TrineSpatialGluingTraceProjectionJets
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart

/-! Compact trace tests in the actual original base product. A moving
factor uses its real spatial boundary projector rather than a fixed
or reselected plane. In a stationary factor the actual model has
constant trace planes. Both kinds are jointly realized in the
normalized original graph completion. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

open Floer Floer.V4 NativeInterface.V2
open OrdinaryStageBase NativeBaseStage TrineAmbient
open JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block


set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict openStrip : Measure Point)
local notation "Z" => TrineArcFibre
local notation "W" E:max => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "edge" side:max => (if side then (1 : ℝ) else 0)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Smoothly extend one allowed vector at a finite point of a boundary
line over that entire real line without leaving the literal trace. -/
def HasSmoothTraceSpans {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P : Bool → ℝ → Submodule ℝ H) : Prop :=
  ∀ side s (w : H), w ∈ P side s →
    ∃ g : ℝ → H, ContDiff ℝ ∞ g ∧ (∀ t, g t ∈ P side t) ∧ g s = w

/-- The selected moving factor's actual native projector supplies such
an extension at every point of each of the two trace lines. -/
theorem trineSpatialPlanes_hasSmoothTraceSpans
    {D : StripData trineProductForm} {i o : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D i o) (T : StripProductTransport (trineSpatialIndexedMap u.map)) :
    HasSmoothTraceSpans (trineSpatialPlanes u.map T (trineSpatialStripEdges u)) := by
  intro side s w hw
  let L (t : ℝ) := trineSpatialGluingTraceProjection u T side (stripParameter t)
  have he (t : ℝ) : (L t).range = trineSpatialPlanes u.map T (trineSpatialStripEdges u) side t :=
    trineSpatialGluingTraceProjection_range u T side t
  refine ⟨fun t ↦ L t w, (contDiff_trineSpatialGluingTraceProjection u T side).clm_apply
    contDiff_const, fun t ↦ ?_, ?_⟩
  · rw [← he t]
    exact ⟨w,rfl⟩
  · obtain ⟨y,hy⟩ : w ∈ (L s).range := (he s).symm ▸ hw
    change L s y = w at hy
    rw [← hy]
    exact DFunLike.congr_fun
      (trineSpatialGluingTraceProjection_idempotent u T side (stripParameter s)) y

/-- The trace fields of the actual moving spatial section are unchanged
when that section is viewed on the original local factor interface. -/
theorem canonicalSection_hasSmoothTraceSpans
    {D : StripData trineProductForm} {i o : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D i o) {δ : ℝ} (c : StripSectionChart D i o 4 δ)
    (b : StripW1p δ c.planes 4) (h : LocalSectionCanonicalAt u c b) :
    HasSmoothTraceSpans c.planes := by
  obtain ⟨T,_,_,_,_,_,_,_,_,_,_,_,hc,_⟩ := h
  rw [hc]
  exact trineSpatialPlanes_hasSmoothTraceSpans u T

/-- For the genuine stationary chart, a constant function supplies a
vector at the chosen point on its unchanged boundary plane. -/
theorem constantPlanes_hasSmoothTraceSpans (Q : Bool → Submodule ℝ Z) :
    HasSmoothTraceSpans (fun side _ ↦ Q side) :=
  fun _ _ w hw ↦ ⟨fun _ ↦ w,contDiff_const,fun _ ↦ hw,rfl⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (r : V → ℝ) (hr : ∀ v, 0 < r v) (P : V → Bool → ℝ → Submodule ℝ Z)

include r hr


/-- Build a graph trace field by normalizing the original local fields.
This uses the full set of actual allowed values in each graph plane. -/
theorem baseNormalizedPlanes_hasSmoothTraceSpans (h : ∀ v, HasSmoothTraceSpans (P v)) :
    HasSmoothTraceSpans (baseStripPlanes G φ P) := by
  classical
  intro side s w hw
  let A := baseStripNormalizedFibre G φ r hr
  have hw' : ∀ v, A w v ∈ P v side s := by
    have hm := (baseStripNormalizedFibre_mem G φ r hr P side s w).2 hw
    rw [stripPiPlanes,Submodule.mem_pi] at hm
    exact fun v ↦ hm v (mem_univ v)
  choose g hSmooth hTrace hVal using fun v ↦ h v side s (A w v) (hw' v)
  let value := fun t : ℝ ↦ A.symm (fun v ↦ g v t)
  refine ⟨value,A.symm.toContinuousLinearMap.contDiff.comp (contDiff_pi.2 hSmooth),
    fun t ↦ ?_,?_⟩
  · apply (baseStripNormalizedFibre_mem G φ r hr P side t (value t)).1
    change A (A.symm (fun v ↦ g v t)) ∈ _
    rw [ContinuousLinearEquiv.apply_symm_apply,stripPiPlanes,Submodule.mem_pi]
    exact fun v _ ↦ hTrace v t
  · change A.symm (fun v ↦ g v s) = w
    rw [show (fun v ↦ g v s) = A w from funext hVal, ContinuousLinearEquiv.symm_apply_apply]

/-- Every actual normalized graph trace vector is the value of a compact
smooth core vector at the selected point, in the original weighted
source and without restricting the trace subspace. -/
theorem exists_normalizedBaseCoreBoundaryValue
    (δ : ℝ) (h : ∀ v, HasSmoothTraceSpans (P v))
    (side : Bool) (s : ℝ) (w : W E) (hw : w ∈ baseStripPlanes G φ P side s) :
    ∃ (ξ : Point → W E) (v : StripW1p δ (baseStripPlanes G φ P) 4),
      ContDiffOn ℝ ∞ ξ Floer.closedStrip ∧ HasCompactSupport ξ ∧
      (∀ t, ξ (t,0) ∈ baseStripPlanes G φ P false t ∧
        ξ (t,1) ∈ baseStripPlanes G φ P true t) ∧
      (v.val : Point → W E × W E × W E) =ᵐ[μ] stripJet δ ξ ∧
      ξ (s,edge side) = w := by
  obtain ⟨g,hg,hPlane,hValue⟩ := baseNormalizedPlanes_hasSmoothTraceSpans G φ r hr P h side s w hw
  exact exists_stripWeightedCoreBoundaryValue δ (baseStripPlanes G φ P) s w g hg hPlane hValue

end JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.trineSpatialPlanes_hasSmoothTraceSpans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.trineSpatialPlanes_hasSmoothTraceSpans

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.canonicalSection_hasSmoothTraceSpans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.canonicalSection_hasSmoothTraceSpans

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.exists_normalizedBaseCoreBoundaryValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.exists_normalizedBaseCoreBoundaryValue
