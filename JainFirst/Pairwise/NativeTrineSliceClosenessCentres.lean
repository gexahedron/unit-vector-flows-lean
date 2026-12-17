module

public import JainFirst.Pairwise.NativeTrineSliceClosenessPhysicalReturns
public import JainFirst.Unconditional.Gluing.StripBrokenConvergence
public import JainFirst.Floer.StripLongitudinalShift

/-!
The actual retained trine phases select the midpoint and neck length
from the two original physical profile windows. This normalization
uses only compact-open breaking. The physical tail estimate and the
weighted membership of the re-centred map are separate.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2
open JainFirst.Unconditional.Gluing

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 180000

local notation "P" => TrineProduct
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

/-- The physical translate of a native map is continuous in the
compact-open topology on the unbounded strip coordinates. -/
private theorem tendsto_physicalProfile_window
    (w : ℕ → C(Square,P)) (u : C(Square,P)) (a : ℕ → ℝ)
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

private theorem physicalShift_shiftedPhysicalMap_add (a b : ℝ) (u : C(Square,P)) :
    physicalShift a (shiftedPhysicalMap b u) = shiftedPhysicalMap (a+b) u := by
  apply ContinuousMap.ext
  intro z
  simp only [physicalShift_apply,shiftedPhysicalMap,ContinuousMap.coe_mk]
  apply congrArg (stripMap u)
  ext <;> simp only [Prod.fst_sub,Prod.snd_sub,sub_zero]
  ring

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle}
  {δ r : ℝ} {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}

/-- The two original fixed component tests vanish exactly at the
adjusted translation and neck length of every sufficiently late strip.
The two individual adjustments tend to zero; the same given separation is used. -/
theorem exists_trine_broken_original_phase_centres
    (K₀ : OriginalComponentPhase L r) (K₁ : OriginalComponentPhase R r) (hr : 0 < r)
    (w : ℕ → Strip D input output) (c σ : ℕ → ℝ)
    (hWin : ∀ K : Set Point, IsCompact K → K ⊆ Floer.closedStrip →
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z + (c n - σ n, 0)))
        (stripMap L.representative.map) atTop K ∧
      TendstoUniformlyOn (fun n z ↦ stripMap (w n).map (z + (c n + σ n, 0)))
        (stripMap R.representative.map) atTop K) :
    ∃ (a b : ℕ → ℝ), Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        let c' := c n - (a n + b n) / 2
        let σ' := σ n + (a n - b n) / 2
        let m := ((w n).longitudinalShift c').map
        shiftedPhysicalMap σ' m ∈ K₀.domain ∧ K₀.phase (shiftedPhysicalMap σ' m) = 0 ∧
        shiftedPhysicalMap (-σ') m ∈ K₁.domain ∧ K₁.phase (shiftedPhysicalMap (-σ') m) = 0 := by
  have hL := tendsto_physicalProfile_window (fun n ↦ (w n).map) L.representative.map
    (fun n ↦ c n - σ n) (fun K hK hKS ↦ (hWin K hK hKS).1)
  have hR := tendsto_physicalProfile_window (fun n ↦ (w n).map) R.representative.map
    (fun n ↦ c n + σ n) (fun K hK hKS ↦ (hWin K hK hKS).2)
  obtain ⟨a,ha,hRoot₀⟩ := K₀.eventually_original_phase_return hr hL
  obtain ⟨b,hb,hRoot₁⟩ := K₁.eventually_original_phase_return hr hR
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
  change shiftedPhysicalMap σ' ((w n).longitudinalShift c').map ∈ K₀.domain ∧
    K₀.phase (shiftedPhysicalMap σ' ((w n).longitudinalShift c').map) = 0 ∧
    shiftedPhysicalMap (-σ') ((w n).longitudinalShift c').map ∈ K₁.domain ∧
    K₁.phase (shiftedPhysicalMap (-σ') ((w n).longitudinalShift c').map) = 0
  simp only [hShift]
  have eL : σ'-c' = a n + -(c n-σ n) := by dsimp [c',σ']; ring
  have eR : -σ'-c' = b n + -(c n+σ n) := by dsimp [c',σ']; ring
  simpa only [eL,eR, and_assoc] using And.intro h₀ h₁

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

/-- info: 'JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.exists_trine_broken_original_phase_centres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.exists_trine_broken_original_phase_centres
