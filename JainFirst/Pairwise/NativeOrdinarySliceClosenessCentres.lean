module

public import JainFirst.Pairwise.NativeOrdinarySliceClosenessPhaseReturns
public import JainFirst.Unconditional.Gluing.StripBrokenConvergence
public import JainFirst.Floer.StripLongitudinalShift

/-!
The actual retained ordinary phases select the midpoint and neck length
from the two original physical profile windows. This normalization
uses only compact-open breaking. The physical tail estimate and the
weighted membership of the re-centred map are separate.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2
open JainFirst.Unconditional.Gluing NativeOrdinaryPhasePosition
open TrineAmbient.PhysicalPhaseSlices (shiftedPhysicalMap)
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 180000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

section Generic
variable {M : Type} [MetricSpace M]

/-- The physical translate of a native map is continuous in the
compact-open topology on the unbounded strip coordinates. -/
private theorem tendsto_physicalProfile_window
    (w : ℕ → C(Square,M)) (u : C(Square,M)) (a : ℕ → ℝ)
    (h : ∀ K : Set Point, IsCompact K → K ⊆ Floer.closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n) (z + (a n,0))) (stripMap u) atTop K) :
    Tendsto (fun n ↦ shiftedPhysicalMap (-a n) (w n)) atTop (𝓝 (shiftedPhysicalMap 0 u)) := by
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2
  intro K hK
  let g (z : Point) : Point := (z.1, (chordParameter z.2 : ℝ))
  have hg : Continuous g := continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd)
  have hc : g '' K ⊆ Floer.closedStrip := by
    rintro _ ⟨z,_,rfl⟩
    exact (chordParameter z.2).property
  have hh := h (g '' K) (hK.image hg) hc
  rw [Metric.tendstoUniformlyOn_iff] at hh ⊢
  intro ε hε
  filter_upwards [hh ε hε] with n hn z hz
  have hpar : chordParameter (chordParameter z.2 : ℝ) = chordParameter z.2 :=
    projIcc_of_mem zero_le_one (chordParameter z.2).property
  have hp := hn (g z) (mem_image_of_mem g hz)
  simpa only [g,shiftedPhysicalMap,ContinuousMap.coe_mk,stripMap,Prod.fst_sub,Prod.snd_sub,
    Prod.fst_add,Prod.snd_add,sub_neg_eq_add,add_zero,sub_zero,hpar] using hp

private theorem physicalShift_shiftedPhysicalMap_add (a b : ℝ) (u : C(Square,M)) :
    physicalShift a (shiftedPhysicalMap b u) = shiftedPhysicalMap (a+b) u := by
  apply ContinuousMap.ext
  intro z
  simp only [physicalShift_apply,shiftedPhysicalMap,ContinuousMap.coe_mk]
  apply congrArg (stripMap u)
  ext <;> simp only [Prod.fst_sub,Prod.snd_sub,sub_zero]
  ring

private theorem eventually_phase_return
    {U dom : Set C(Point,M)} {m₀ : C(Point,M)} {phase : C(Point,M) → ℝ}
    (hU : IsOpen U) (hmU : m₀ ∈ U) (s : C(Point,M) → ℝ)
    (hs : ContinuousOn s U) (hZero : s m₀ = 0)
    (hReturn : ∀ m ∈ U, physicalShift (s m) m ∈ dom ∧ phase (physicalShift (s m) m) = 0)
    {m : ℕ → C(Point,M)} (hm : Tendsto m atTop (𝓝 m₀)) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, physicalShift (a n) (m n) ∈ dom ∧ phase (physicalShift (a n) (m n)) = 0 := by
  have hn := hU.mem_nhds hmU
  refine ⟨s ∘ m,?_,(hm.eventually hn).mono (fun n h ↦ hReturn (m n) h)⟩
  simpa only [hZero] using (hs.continuousAt hn).tendsto.comp hm

end Generic

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {stage : Finset E}
  {input middle output : mixedStageChord G (P.data stage) stage}
  {u : Strip (P.data stage) middle output} {v : Strip (P.data stage) input middle}
  {W : RetainedFrames G φ hw u v}

/-- The two original fixed component tests vanish exactly at the
adjusted translation and neck length of every sufficiently late strip.
The two individual adjustments tend to zero; the same given separation is used. -/
theorem exists_ordinary_broken_original_phase_centres
    (C : OriginalPairPhysicalPhaseSlices W)
    (w : ℕ → Strip (P.data stage) input output) (c σ : ℕ → ℝ)
    (hWin : ∀ K : Set Point, IsCompact K → K ⊆ Floer.closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z + (c n - σ n, 0)))
        (stripMap u.map) atTop K ∧
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z + (c n + σ n, 0)))
        (stripMap v.map) atTop K) :
    ∃ (a b : ℕ → ℝ), Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        let c' := c n - (a n + b n) / 2
        let σ' := σ n + (a n - b n) / 2
        let m := ((w n).longitudinalShift c').map
        shiftedPhysicalMap σ' m ∈ C.left_domain ∧ C.left_phase (shiftedPhysicalMap σ' m) = 0 ∧
        shiftedPhysicalMap (-σ') m ∈ C.right_domain ∧ C.right_phase (shiftedPhysicalMap (-σ') m) = 0 := by
  have hL := tendsto_physicalProfile_window (fun n ↦ (w n).map) u.map
    (fun n ↦ c n - σ n) (fun K hK hKS ↦ (hWin K hK hKS).1)
  have hR := tendsto_physicalProfile_window (fun n ↦ (w n).map) v.map
    (fun n ↦ c n + σ n) (fun K hK hKS ↦ (hWin K hK hKS).2)
  obtain ⟨_,hUL,hUL₀,sL,hsL,hsL₀,hReturnL⟩ := C.exists_left_continuous_physical_return
  obtain ⟨_,hUR,hUR₀,sR,hsR,hsR₀,hReturnR⟩ := C.exists_right_continuous_physical_return
  obtain ⟨a,ha,hRoot₀⟩ := eventually_phase_return hUL hUL₀ sL hsL hsL₀ hReturnL hL
  obtain ⟨b,hb,hRoot₁⟩ := eventually_phase_return hUR hUR₀ sR hsR hsR₀ hReturnR hR
  refine ⟨a,b,ha,hb,?_⟩
  filter_upwards [hRoot₀,hRoot₁] with n h₀ h₁
  dsimp only
  rw [physicalShift_shiftedPhysicalMap_add] at h₀ h₁
  let c' := c n - (a n + b n) / 2
  let σ' := σ n + (a n - b n) / 2
  have hShift (s : ℝ) :
      shiftedPhysicalMap s ((w n).longitudinalShift c').map = shiftedPhysicalMap (s-c') (w n).map := by
    apply ContinuousMap.ext
    intro z
    simp only [shiftedPhysicalMap,ContinuousMap.coe_mk,Strip.longitudinalShift_map,
      stripMap_compactStripShift,Prod.fst_sub,Prod.snd_sub,sub_zero]
    apply congrArg (stripMap (w n).map)
    ext <;> simp only [Prod.fst_sub,Prod.snd_sub,sub_zero]
    ring
  change shiftedPhysicalMap σ' ((w n).longitudinalShift c').map ∈ C.left_domain ∧
    C.left_phase (shiftedPhysicalMap σ' ((w n).longitudinalShift c').map) = 0 ∧
    shiftedPhysicalMap (-σ') ((w n).longitudinalShift c').map ∈ C.right_domain ∧
    C.right_phase (shiftedPhysicalMap (-σ') ((w n).longitudinalShift c').map) = 0
  simp only [hShift]
  have eL : σ'-c' = a n + -(c n-σ n) := by dsimp [c',σ']; ring
  have eR : -σ'-c' = b n + -(c n+σ n) := by dsimp [c',σ']; ring
  simpa only [eL,eR, and_assoc] using And.intro h₀ h₁

end JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

/-- info: 'JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.exists_ordinary_broken_original_phase_centres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.exists_ordinary_broken_original_phase_centres
