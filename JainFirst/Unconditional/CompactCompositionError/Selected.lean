module

public import JainFirst.Unconditional.CompactCompositionError.Exterior
public import JainFirst.Unconditional.CompactCompositionError.Traces
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore

/-! The selected compact forward and reverse comparison members agree with the relative coefficients on the two exterior half-strips. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactCompositionError

open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width


open JainFirst.Analysis JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeRelativeContinuation
local notation "Λ" => HilbertParameters
variable {E V : Type} [Fintype E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A B : StripData (sphereProductForm (Dart E))}
  (Qf : CompactContinuationFamily (E := E) A B) (Qr : CompactContinuationFamily (E := E) B A)
  (bf br c : HilbertParameters)
  {L₀ L₁ : Set (Dart E → UnitSphere)}
  {i o γ : C(ChordInterval, Dart E → UnitSphere)}
  (C : ChordFlowCoordinates B L₀ L₁ γ V)
  (u : ContinuationStrip (Qf.family.data bf) (fun _ ↦ L₀) (fun _ ↦ L₁) γ o)
  (v : ContinuationStrip (Qr.family.data br) (fun _ ↦ L₀) (fun _ ↦ L₁) i γ)
local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Xₛ" => (Dart E → EuclideanSpace ℝ (Fin 2))

theorem selected_off_window {T : ℝ} (hT : 2 ≤ T) (h : Good C u.map v.map T)
    {z : Point} (hz : z ∈ openStrip) (hw : 1 < |z.1|) :
    (continuationNativeResidual (selectedCompactRelativeData Qf Qr bf br T c)
      (splice C u.map v.map T) z : Xₛ) = 0 := by
  have hag := relativeData_agreesAt_base Qf.family
    (selectedCompactRoundTrip Qf Qr bf br).data T c z (by
      rw [real_closure_sourceCore_eq]
      intro hm
      rcases lt_abs.mp hw with hh | hh <;> linarith [hm.1.1, hm.1.2])
  have ht : 1 ≤ T := by linarith
  refine exterior_zero C u v h hz hw ?_ ?_
  · intro hs
    exact hag.trans (selectedCompactRoundTrip_forward Qf Qr bf br ht
      (s := z.1) (by linarith) z.2)
  · intro hs
    exact hag.trans (selectedCompactRoundTrip_reverse Qf Qr bf br ht
      (s := z.1) (by linarith) z.2)

theorem selected_middle {T : ℝ} (hT : 2 ≤ T)
    {z : Point} (hw : |z.1| ≤ 1) :
    ((selectedCompactRoundTrip Qf Qr bf br).data T).ExactOnStripData B {z.1} := by
  refine exactOnStripData_mono (selectedCompactRoundTrip_middle Qf Qr bf br
    (show 1 ≤ T by linarith)) (singleton_subset_iff.mpr ?_)
  exact ⟨by linarith [(abs_le.mp hw).1], by linarith [(abs_le.mp hw).2]⟩

end JainFirst.Unconditional.CompactCompositionError
