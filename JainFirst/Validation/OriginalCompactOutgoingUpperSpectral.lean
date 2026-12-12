module

public import JainFirst.Pairwise.UpperHamiltonianMap
public import JainFirst.Unconditional.ContinuationWeight.FinalFrameSpectral
import all JainFirst.Pairwise.UpperHamiltonianMap
import all JainFirst.Pairwise.UpperHamiltonianData
import all JainFirst.Pairwise.UpperHamiltonianChord
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Unconditional.ContinuationWeight.FinalFrameSpectral
import all JainFirst.NativeInterface.V2.Data
import all JainFirst.NativeInterface.V2.Strips
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all TauCeti.Geometry.Manifold.Flow.TimeDependent

/-! The derivative of the upper isotopy identifies the two *same-gap* end problems. -/

@[expose] public noncomputable section

open Bundle Filter Function MeasureTheory Metric Module Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Validation.OriginalCompactOutgoingUpper

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.V4.UpperTransport
open JainFirst.NativeInterface JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 180000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  (A P : StripData form) (hω : form.IsSymplectic)

local notation "nd" => hω.isNondegenerate
local notation "B" => upperFrameData A P hω

omit [I.Boundaryless] in
private theorem tangentAt_upper (upper : BraneData I M)
    (hUpMd : MDifferentiable upper.model I upper.embedding) (x : M) (v : E) :
    upper.TangentAt x (upperInverseTangent A nd (chordFlow A 0 1 x) 1 v) ↔
      (chordFinalLowerBrane A upper).TangentAt (chordFlow A 0 1 x) v := by
  have hi : Injective (chordFlow A 0 1) := by
    apply LeftInverse.injective (g := chordFlow A 1 0)
    intro y
    rw [chordFlow_trans A nd, chordFlow_self]
  have hmd : MDifferentiable I I (chordFlow A 0 1) :=
    ((chordFlow_contMDiff A nd).comp
      ((contMDiff_const (c := ((0 : ℝ), (1 : ℝ)))).prodMk contMDiff_id)).mdifferentiable
        (by simp)
  have he (b : upper.carrier) (hb : upper.embedding b = x) :
      (upperInverseTangent A nd (chordFlow A 0 1 x) 1 v : E) ∈ (upper.tangent b : Submodule ℝ E) ↔
        v ∈ ((chordFinalLowerBrane A upper).tangent b : Submodule ℝ E) := by
    subst x
    change (upperInverseTangent A nd (chordFlow A 0 1 (upper.embedding b)) 1 v : E) ∈
        (mfderiv upper.model I upper.embedding b).range ↔
      v ∈ (mfderiv upper.model I (chordFlow A 0 1 ∘ upper.embedding) b).range
    rw [mfderiv_comp b (hmd _) (hUpMd b)]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨w, ?_⟩
      apply (upperInverseTangent A nd (chordFlow A 0 1 (upper.embedding b)) 1).injective
      exact (reverse_forward_tangent A nd 1 (upper.embedding b)
        (mfderiv upper.model I upper.embedding b w)).trans hw
    · rintro ⟨w, hw⟩
      refine ⟨w, ?_⟩
      have hw' : (mfderiv I I (chordFlow A 0 1) (upper.embedding b)
          (mfderiv upper.model I upper.embedding b w) : E) = v := hw
      rw [← hw']
      exact (reverse_forward_tangent A nd 1 (upper.embedding b) _).symm
  constructor
  · rintro ⟨b, hb, hv⟩
    refine ⟨b, congrArg (chordFlow A 0 1) hb, ?_⟩
    change _ ∈ (upper.tangent b : Submodule ℝ E).map (LinearMap.id : E →ₗ[ℝ] E) at hv
    change v ∈ ((chordFinalLowerBrane A upper).tangent b : Submodule ℝ E).map
      (LinearMap.id : E →ₗ[ℝ] E)
    rw [Submodule.map_id] at hv ⊢
    exact (he b hb).mp hv
  · rintro ⟨b, hb, hv⟩
    have hb' : upper.embedding b = x := hi hb
    refine ⟨b, hb', ?_⟩
    change v ∈ ((chordFinalLowerBrane A upper).tangent b : Submodule ℝ E).map
      (LinearMap.id : E →ₗ[ℝ] E) at hv
    change _ ∈ (upper.tangent b : Submodule ℝ E).map (LinearMap.id : E →ₗ[ℝ] E)
    rw [Submodule.map_id] at hv ⊢
    exact (he b hb').mpr hv

/-- Compose the old normalizing frame with the inverse differential of the
actual isotopy. The two fixed planes, normalized complex path and gap are unchanged. -/
theorem endSpectralRealization_upperFrameData (lower upper : BraneData I M)
    {L₀ L₁ U : Set M} (hUpMd : MDifferentiable upper.model I upper.embedding)
    (g : HamiltonianChord P L₀ L₁) (g' : HamiltonianChord B L₀ U)
    (hpath : ∀ t : ChordInterval, g'.val t = chordFlow A 0 t.val (g.val t))
    {gap : ℝ} (h : EndSpectralRealization P lower upper (chordFlow P 0) g gap) :
    EndSpectralRealization B lower (chordFinalLowerBrane A upper) (chordFlow B 0) g' gap := by
  obtain ⟨hc, frame, J₀, F₀, F₁, hf, hJ, hl, hu, hg⟩ := h
  let T (t : ℝ) : E ≃L[ℝ] E := upperInverseTangent A nd (g'.val (chordParameter t)) t
  let F (t : ℝ) : TangentSpace I (g'.val (chordParameter t)) ≃L[ℝ] E :=
    (T t).trans (show E ≃L[ℝ] E from frame t)
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (chordParameter t).val = t :=
    congrArg Subtype.val (show chordParameter t = ⟨t, ht⟩ from projIcc_of_mem zero_le_one ht)
  have hpath' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      g'.val (chordParameter t) = chordFlow A 0 t (g.val (chordParameter t)) := by
    rw [hpath, hp t ht]
  have hstart : g'.val chordStart = g.val chordStart :=
    (hpath chordStart).trans (chordFlow_self A 0 _)
  have h0 (v : E) : T 0 v = v := by
    change (upperInverseTangent A nd (g'.val (chordParameter 0)) 0 v : E) = v
    rw [upperInverseTangent_apply, show chordFlow A 0 0 = id from funext (chordFlow_self A 0),
      mfderiv_id]
    rfl
  refine ⟨?_, F, J₀, F₀, F₁, ?_, ?_, ?_, ?_, hg⟩
  · intro t ht
    have H := chord_eq_flow B nd g' (chordParameter t)
    rw [hp t ht] at H
    exact H.symm
  · intro t ht v
    have hcomp : chordFlow B 0 t = chordFlow A 0 t ∘ chordFlow P 0 t :=
      funext fun x ↦ upper_flow A P hω x t
    have hmd (D : StripData form) : MDifferentiable I I (chordFlow D 0 t) :=
      ((chordFlow_contMDiff D nd).comp
        ((contMDiff_const (c := ((0 : ℝ), t))).prodMk contMDiff_id)).mdifferentiable (by simp)
    have hcol : T t (mfderiv I I (chordFlow B 0 t) (g'.val chordStart) v) =
        (mfderiv I I (chordFlow P 0 t) (g.val chordStart) v : E) := by
      rw [hstart, hcomp, mfderiv_comp _ (hmd A _) (hmd P _)]
      change (upperInverseTangent A nd (g'.val (chordParameter t)) t
        (mfderiv I I (chordFlow A 0 t) (chordFlow P 0 t (g.val chordStart))
          (mfderiv I I (chordFlow P 0 t) (g.val chordStart) v)) : E) = _
      rw [hpath' t ht, hc t ht]
      exact reverse_forward_tangent A nd t _ _
    change frame t (T t (mfderiv I I (chordFlow B 0 t) (g'.val chordStart) v)) =
      frame 0 (T 0 v)
    rw [hcol, h0]
    exact hf t ht v
  · intro t ht v
    have hy : chordFlow A t 0 (g'.val (chordParameter t)) = g.val (chordParameter t) := by
      rw [hpath' t ht, chordFlow_trans A nd, chordFlow_self]
    have hJ' : T t ((B).complexStructure.tangentEndomorphism (t, g'.val (chordParameter t)) v) =
        P.complexStructure.tangentEndomorphism (t, chordFlow A t 0 (g'.val (chordParameter t)))
          (T t v) := upper_complex A P hω _ t v
    rw [hy] at hJ'
    change J₀ t (frame t (T t v)) = frame t (T t
      ((B).complexStructure.tangentEndomorphism (t, g'.val (chordParameter t)) v))
    rw [hJ']
    exact hJ t ht _
  · intro v
    change frame 0 (T 0 v) ∈ F₀ ↔ lower.TangentAt (g'.val (chordParameter 0)) v
    rw [h0, hl, hpath' 0 ⟨le_rfl, zero_le_one⟩, chordFlow_self]
  · intro v
    change frame 1 (T 1 v) ∈ F₁ ↔ (chordFinalLowerBrane A upper).TangentAt
      (g'.val (chordParameter 1)) v
    rw [hu]
    unfold T
    rw [hpath' 1 ⟨zero_le_one, le_rfl⟩]
    exact tangentAt_upper A hω upper hUpMd _ v

/-- info: 'JainFirst.Validation.OriginalCompactOutgoingUpper.endSpectralRealization_upperFrameData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms endSpectralRealization_upperFrameData

end JainFirst.Validation.OriginalCompactOutgoingUpper
