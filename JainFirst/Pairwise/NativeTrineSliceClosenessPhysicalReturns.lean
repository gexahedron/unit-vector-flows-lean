module

public import JainFirst.Pairwise.NativeTrinePhasePosition

/-!
The reverse local-S collar uses the two original physical phase observables.
This file obtains actual returns for those observables on each original
component, in the physical compact-open topology. No weighted convergence
or change of phase is needed.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Point" => (ℝ × ℝ)
local notation "ι" => trineSpatialInclusion
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  {q : Floer.SplitProduct.IsolatedStrip input output} {δ r : ℝ}
  {A : TrineHeightIsolatedGluingData q δ}

namespace OriginalComponentPhase

/-- A continuous return to the exact original inverse-chart phase,
on a compact-open neighbourhood of its own representative. -/
theorem exists_continuous_original_phase_return (K : OriginalComponentPhase A r) (hr : 0 < r) :
    ∃ U : Set C(Point, P), IsOpen U ∧ shiftedPhysicalMap 0 A.representative.map ∈ U ∧
      ∃ s : C(Point, P) → ℝ, ContinuousOn s U ∧ s (shiftedPhysicalMap 0 A.representative.map) = 0 ∧
        ∀ m ∈ U, physicalShift (s m) m ∈ K.domain ∧ K.phase (physicalShift (s m) m) = 0 := by
  obtain ⟨H,V,hV,hmV,hAgree,hF₀,hD₀,hFC,hDC⟩ := K.exists_retained_phase_kernel hr
  let F (a : ℝ) (m : C(Point, P)) := stripShiftIntegral H (1, 0) (ι ∘ m) a
  let m₀ := shiftedPhysicalMap 0 A.representative.map
  obtain ⟨_,_,U₀,hU₀,hmU₀,root,hCont,hZero,hRoot⟩ :=
    exists_continuous_unique_small_shift F hFC hDC hF₀ (by rw [hD₀.deriv]; norm_num)
  let s (m : C(Point, P)) := -root m
  have hs : ContinuousOn s U₀ := hCont.neg
  have hsz : s m₀ = 0 := (congrArg (fun x : ℝ ↦ -x) hZero).trans neg_zero
  have hAct : ContinuousAt (fun m ↦ physicalShift (s m) m) m₀ :=
    continuous_physicalShift.continuousAt.comp
      ((hs.continuousAt (hU₀.mem_nhds hmU₀)).prodMk continuousAt_id)
  have hmThat : physicalShift (s m₀) m₀ ∈ V := by simpa [hsz] using hmV
  have hPre : {m | physicalShift (s m) m ∈ V} ∈ 𝓝 m₀ := hAct (hV.mem_nhds hmThat)
  obtain ⟨U,hSub,hU,hmU⟩ := mem_nhds_iff.1 (inter_mem (hU₀.mem_nhds hmU₀) hPre)
  refine ⟨U,hU,hmU,s,hs.mono (hSub.trans inter_subset_left),hsz,?_⟩
  intro m hm
  obtain ⟨hm0,hm1⟩ := hSub hm
  obtain ⟨hDom,hPhase⟩ := hAgree _ hm1
  refine ⟨hDom,hPhase.trans ?_⟩
  have hI : stripShiftIntegral H (1, 0) (ι ∘ physicalShift (s m) m) 0 = F (root m) m := by
    simp only [stripShiftIntegral, zero_smul, add_zero, Function.comp_apply, physicalShift_apply, F]
    apply integral_congr_ae
    filter_upwards with z
    have he : z - (s m, 0) = z + root m • ((1, 0) : Point) := by
      ext <;> simp [s,sub_eq_add_neg]
    exact congrArg (fun w : Point ↦ H (z, ι (m w))) he
  exact hI.trans (hRoot m hm0).2.1

/-- In particular, even convergence of the two translated profiles on
compact sets alone is enough to place their original phases at zero. -/
theorem eventually_original_phase_return (K : OriginalComponentPhase A r) (hr : 0 < r)
    {α : Type} {l : Filter α} {m : α → C(Point, P)}
    (hm : Tendsto m l (𝓝 (shiftedPhysicalMap 0 A.representative.map))) :
    ∃ s : α → ℝ, Tendsto s l (𝓝 0) ∧ ∀ᶠ n in l,
      physicalShift (s n) (m n) ∈ K.domain ∧ K.phase (physicalShift (s n) (m n)) = 0 := by
  obtain ⟨U,hU,hmU,s,hs,hs0,hReturn⟩ := K.exists_continuous_original_phase_return hr
  have hAt := hs.continuousAt (hU.mem_nhds hmU)
  refine ⟨s ∘ m,?_,(hm.eventually (hU.mem_nhds hmU)).mono (fun n hn ↦ hReturn (m n) hn)⟩
  simpa only [hs0] using hAt.tendsto.comp hm

end OriginalComponentPhase

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

/-- info: 'JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.OriginalComponentPhase.exists_continuous_original_phase_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.OriginalComponentPhase.exists_continuous_original_phase_return

/-- info: 'JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.OriginalComponentPhase.eventually_original_phase_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices.OriginalComponentPhase.eventually_original_phase_return
