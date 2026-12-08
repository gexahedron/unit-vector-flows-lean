module

public import JainFirst.Pairwise.NativeTrineRegionalZeroRecovery
public import JainFirst.Floer.V4.PairExistence.SpatialStripCompletedTrace
public import JainFirst.Pairwise.TrineArcLabels
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube

/-! The derivative of the original nonlinear spliced tube on the completed
correction carries the original source trace planes to the literal brane
tangents. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.TrineCollarSobolev

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct JainFirst.NativeInterface.V2
  JainFirst.Pairwise.TrineAmbient

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => ℝ × ℝ
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ, Fibre) TrineProduct Fibre ∞
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local notation "time" j => (if j then (1 : ℝ) else 0)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm} {δ : ℝ}
  {i m o : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip m o} {q₁ : IsolatedStrip i m}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  {I : TrineHeightGluingInverseFamily L R ψ B}

local notation "Planes" => chordSplicedPlanes D hσ ψ L.component.tube R.component.tube
  I.left_alignment I.right_alignment B

/-- At the actual corrected map, the inverse chart derivative of the
retained packet identifies the native tangent condition with the unchanged
three-dimensional spliced plane. The rank hypothesis here is geometric; it
will be proved from the original splice, not inferred from mere inclusion. -/
theorem trine_original_packet_frame_trace_of_rank
    {ℓ : ℝ} (C : TrineRegionalZeroData L R ψ B I ℓ) (hδ : 0 ≤ δ)
    (j : Bool) (s : ℝ) (hRank : Module.finrank ℝ (Planes ℓ j s) = 3)
    (v : TangentSpace I₃ (stripMap C.physicalMap (s,time j))) :
    C.tube_data.tube.frame C.correction (s,time j) v ∈ Planes ℓ j s ↔
      (trineArcBrane j).TangentAt (stripMap C.physicalMap (s,time j)) v := by
  let T := C.tube_data.tube
  let z : Point := (s,time j)
  have hz : z ∈ Floer.closedStrip := by cases j <;> norm_num [z,Floer.closedStrip]
  let a := T.value C.correction ⟨z,hz⟩
  have ha : a ∈ ball (0 : Fibre) T.radius := T.value_ball C.correction_region ⟨z,hz⟩
  have hPlane : a ∈ Planes ℓ j s :=
    T.value_mem_movingPlane_of_region hδ C.correction_region j s hz
  let f (x : Fibre) := T.tube (z,x)
  let e : Fibre ≃L[ℝ] TangentSpace I₃ (f a) := (T.tube_frame z a ha).symm
  have hE : e.toContinuousLinearMap = mfderiv 𝓘(ℝ,Fibre) I₃ f a := by
    apply ContinuousLinearMap.ext
    intro x
    exact T.tube_frame_symm z a ha x
  have hf : ContMDiffOn 𝓘(ℝ,Fibre) I₃ ∞ f (ball 0 T.radius) :=
    T.tube_smooth.comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      (fun _ hx ↦ ⟨hz,hx⟩)
  have hSupport : ∀ x ∈ (Planes ℓ j s : Set Fibre) ∩ ball 0 T.radius,
      f x ∈ stripLabels globalTrine globalEquators j := by
    intro x hx
    apply C.tube_data.traces j s x _ hx.1
    rw [← C.tube_data.radius_eq]
    exact hx.2
  have hT := trineArcSpatialFiber_tangentAt j f (Planes ℓ j s) T.radius
    hf hSupport hRank hPlane ha e hE (show Fibre from v)
  have hFrame : (T.frame C.correction z : Fibre ≃L[ℝ] Fibre) = e.symm :=
    T.frame_eq_tubeFrame C.correction_region hz
  have hVal : stripMap C.physicalMap z = f a := T.stripMap_eq_tube C.correction_region hz
  exact
    (congrArg (fun E : Fibre ≃L[ℝ] Fibre ↦ E (show Fibre from v) ∈ Planes ℓ j s) hFrame).to_iff.trans
      (hT.trans (congrArg (fun p : TrineProduct ↦ (trineArcBrane j).TangentAt p
        (show Fibre from v)) hVal.symm).to_iff)

end JainFirst.Unconditional.TrineCollarSobolev

/-- info: 'JainFirst.Unconditional.TrineCollarSobolev.trine_original_packet_frame_trace_of_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.TrineCollarSobolev.trine_original_packet_frame_trace_of_rank
