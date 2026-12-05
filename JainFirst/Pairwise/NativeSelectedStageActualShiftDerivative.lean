module

public import JainFirst.Pairwise.NativeSelectedStageActualShiftLift
public import JainFirst.Pairwise.NativeSelectedStageRawShiftDerivative
public import JainFirst.Unconditional.SelectedTranslation.Main
public import JainFirst.Unconditional.StageRegularity.Frame.SpatialRecovery
import all JainFirst.Unconditional.SelectedSection.Interfaces
import all JainFirst.Unconditional.SelectedEndJets.Interfaces
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import Mathlib.Topology.ContinuousMap.Compact

/-! The derivative of the one retained selected lift is the one retained
represented physical translation orbit in the same weighted section. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedStageShift

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.SelectedTranslation
open JainFirst.Unconditional.SelectedEndJets JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Maps" => C(Square,Pt)
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "ι" => sphereProductInclusion D
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

local instance nativeSelectedStageActualShiftDerivativeExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance nativeSelectedStageActualShiftDerivativeManifoldInst : IsManifold (sphereProductModel D) ∞ Pt :=
  TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

/-- The actual tube recovery and the original chord-end jets supply all
finite-coordinate and weighted differentiation inputs. -/
private theorem retained_shift_hasDerivAt
    {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} (u : Strip A i o) {δ rate : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) (hδ : 0 ≤ δ) (hRate : δ < rate)
    (hEnd : ∀ (out : Bool) (k : ℕ), ∃ K R : ℝ, 0 ≤ K ∧ 0 ≤ R ∧
      ∀ s t, t ∈ Icc (0 : ℝ) 1 → (if out then s ≤ -R else R ≤ s) →
        ‖iteratedFDerivWithin ℝ k (fun z : Point ↦ ι (stripMap u.map z) -
          ι ((if out then o else i).val (chordParameter z.2))) Floer.closedStrip (s,t)‖ ≤
          K * Real.exp (-rate * |s|))
    (f : ℝ → StripW1p δ C.planes 4) (hf0 : f 0 = 0)
    (hf : ∀ᶠ r in 𝓝 (0 : ℝ), f r ∈ C.chart.region ∧ C.chart.map (f r) = compactStripShift r u.map) :
    ∃ orbit : StripW1p δ C.planes 4, HasDerivAt f orbit 0 ∧
      (orbit.val : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
        stripJet δ (fun z ↦ (C.tube.frame 0 z : Fibre ≃L[ℝ] Fibre)
          (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (1,0))) := by
  let m := MixedStageCompatibleCoreMap.ofStrip G u
  obtain ⟨ρ,U,Q,hρ,hU,hFeat,hQ,_,hRecover⟩ :=
    exists_mixedStageCompatibleCoreSpatialRecovery G φ axes m C.frame C.tube.radius_pos
  let inclusion : C(Pt,Ambient) := ⟨ι,(sphereProductInclusion_contMDiff D).continuous⟩
  have hCont : Continuous (fun r : ℝ ↦ inclusion.comp (compactStripShift r u.map)) :=
    (ContinuousMap.continuous_postcomp inclusion).comp (continuous_nativeShiftMaps G u)
  have hNear : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ z ∈ Floer.closedStrip,
      ‖ι (stripMap u.map (z + (r,0))) - ι (stripMap u.map z)‖ ≤ ρ / 2 := by
    have h0 : inclusion.comp (compactStripShift 0 u.map) = inclusion.comp u.map :=
      congrArg inclusion.comp (compactStripShift_zero u.map)
    have he := hCont.continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds (show inclusion.comp (compactStripShift 0 u.map) ∈
        ball (inclusion.comp u.map) (ρ / 2) by rw [h0]; exact mem_ball_self (half_pos hρ)))
    filter_upwards [he] with r hr
    intro z _
    let q : Square := (stripParameter z.1,chordParameter z.2)
    have hh := (ContinuousMap.dist_apply_le_dist
      (f := inclusion.comp (compactStripShift r u.map)) (g := inclusion.comp u.map) q).trans_lt
      (mem_ball.mp hr)
    have hShift : stripMap (compactStripShift r u.map) z = stripMap u.map (z + (r,0)) := by
      rw [stripMap_compactStripShift]
      exact congrArg (stripMap u.map) (Prod.ext rfl (by simp only [Prod.snd_add, add_zero]))
    change dist (ι (stripMap (compactStripShift r u.map) z)) (ι (stripMap u.map z)) < ρ / 2 at hh
    rw [hShift,dist_eq_norm] at hh
    exact hh.le
  have hFamily : ∀ᶠ r in 𝓝 (0 : ℝ), f r ∈ C.tube.region ∧
      C.tube.map (f r) = compactStripShift r u.map ∧
      ∀ z ∈ Floer.closedStrip,
        ‖ι (stripMap u.map (z + (r,0))) - ι (stripMap u.map z)‖ ≤ ρ / 2 := by
    filter_upwards [hf,hNear] with r hr hn
    exact ⟨hr.1,hr.2,hn⟩
  obtain ⟨orbit,hDeriv,hRaw⟩ := exists_mixedStagePhysicalShiftDerivative G φ axes A u u C.frame
    hδ hRate (fun _ hw out k ↦ by rcases hw with rfl | rfl <;> exact hEnd out k)
    C.tube C.compactTube_eq C.background C.background_eq hρ U hU hFeat Q hQ hRecover f hFamily
  refine ⟨orbit,hDeriv,?_⟩
  rw [hf0] at hRaw
  exact hRaw

/-- The same globally named weighted lift of the same original strip has
at zero exactly the previously retained represented translation orbit.
The weight, moving planes, frame, tube, full end paths and selected radius
are unchanged; no differentiability or orbit representation is assumed. -/
theorem selectedShiftLift_hasDerivAt
    {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o) :
    HasDerivAt (selectedShiftLift G φ P hw hs u) (selectedOrbit G φ P hw hs u) 0 := by
  obtain ⟨rate,_,hRate,_,hEnd,_⟩ := memberEndJets_of_stageWeight G φ P hw s hs i o
  have hSpec := selectedShiftLift_spec G φ P hw hs u
  have hEvent := selectedShiftLift_eventually G φ P hw hs u
  obtain ⟨orbit,hDeriv,hRaw⟩ := retained_shift_hasDerivAt G φ u
    (selectedSection G φ P hw hs u) hw.1.le hRate (hEnd u)
    (selectedShiftLift G φ P hw hs u) hSpec.1 (hEvent.mono (fun _ h ↦ ⟨h.1,h.2.1⟩))
  have hSame := selectedOrbit_unique G φ P hw hs u orbit hRaw
  exact hSame ▸ hDeriv

end JainFirst.Pairwise.NativeSelectedStageShift
